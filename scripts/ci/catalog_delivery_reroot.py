#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Remet la branche de livraison du catalogue a jour de `main`.

Le probleme
-----------
`catalog-cron.yml` regenere le catalogue chaque jour et le pousse sur la
branche longue `chore/catalog-refresh-pending`. La branche est re-rootee sur
`origin/main` **au debut** du job ; la regeneration dure 47 min (run
51313007709 : regeneration 11:06:37Z -> 11:54:00Z, push a 11:54:42Z). Entre
les deux, `main` avance : la tete poussee est un **frere** de `main`, et la
PR de livraison (#32823) est evaluee par une fusion a trois branches sur une
base perimee. Les fichiers que **deux acteurs** ecrivent (`_quarto.yml`,
`docs/curriculum/*.md` -- le cron d'un cote, les PR de renommage de l'autre)
conflitent alors sur les memes lignes, et la livraison ne descend plus sur
`main` : l'organe de la promesse quotidienne (`catalog_delivery_age.py`)
echoue depuis le 2026-12-20.

Ce que fait cet organe
----------------------
Il **re-root la branche de livraison sur le `main` le plus frais**, au moment
ou la livraison va etre poussee :

1. l'arbre de travail doit etre **propre** : une regeneration non commitee
   fait echouer la fusion (`local changes would be overwritten`) et l'organe
   doit le dire, pas rendre un succes ;
2. `git fetch origin main` ;
3. si la tete de la branche **contient deja** ce `main` : rien a faire ;
4. sinon `git merge --no-commit --no-ff origin/main` ; les conflits sont
   resolus **par bloc** (`git merge-file --ours`) et seulement pour les
   fichiers **generes** ; un conflit sur un fichier hors de ce perimetre
   annule la fusion et nomme l'echec ;
5. les generateurs **rapides** (ceux qui lisent l'arbre, pas l'historique
   git) sont re-executes sur l'arbre fusionne, pour que les fichiers
   generes decrivent l'arbre courant ;
6. la fusion est **laissee en attente** (`MERGE_HEAD`) : c'est l'appelant qui
   conclut (`--commit` le fait lui-meme).

La garantie, dite honnetement
-----------------------------
La branche contient alors `main` comme ancetre : **la PR de livraison est une
avancee rapide (fast-forward) sur `main`, et n'est donc pas `CONFLICTING`**.
Cette garantie tient **jusqu'au prochain commit de `main` qui touche le
perimetre genere** (`_quarto.yml`, `docs/curriculum/**`) : apres ce commit,
la livraison est de nouveau un frere de `main`, et c'est a ce moment-la --
et non au moment du push -- que l'organe doit etre rejoue.

Mesure qui a fixe ce perimetre : sur PR #32823, la tete poussee a 11:54Z
etait propre ; les renommages de `main` sont arrives a 15:39Z et 15:41Z, et
c'est eux qui ont produit le conflit. Aucune racination au moment du push
n'aurait evite ce conflit-la ; c'est ce qui justifie le travail separe
`catalog-delivery-reroot.yml`, declenche par une poussee sur `main` qui
touche le perimetre genere.

Codes de sortie
---------------
    0  la branche contient le `main` courant (racinee, ou deja a jour)
    1  echec nomme (arbre sale, conflit hors perimetre genere, erreur git)
    2  instrument incomplet (git absent, ...)
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# Les fichiers que l'automatisation possede : eux seuls peuvent etre
# resolus par notre version lors d'un conflit de fusion. Un conflit sur un
# fichier du reste du depot n'est pas une derive de l'automatisation : il
# annule la fusion plutot que de reverter le travail d'autrui.
GENERATED_PATTERNS = (
    "COURSE_CATALOG.generated.json",
    "COURSE_CATALOG.generated.md",
    "CURRICULUM.generated.ttl",
    "_quarto.yml",
    "docs/archive/reference/HEALTH_DASHBOARD.md",
    "translations/translation_golden_set.json",
    "docs/curriculum/*",
)

# Les generateurs **rapides** : ils lisent l'arbre (ou le catalogue deja
# ecrit) et ne relisent pas l'historique git. Le catalogue lui-meme
# (`generate_catalog.py`) scanne tout l'historique -- c'est lui qui fait les
# 47 min -- et n'est donc pas re-execute ici : sa derive est bornee a la
# fenetre de regeneration, et le passage suivant la corrige.
DEFAULT_GENERATORS = (
    "python scripts/ci/regen_quarto_render.py",
    "python scripts/notebook_tools/generate_parcours.py",
    "python scripts/notebook_tools/expand_catalog_markers.py",
    "python scripts/notebook_tools/generate_health_dashboard.py",
    "python scripts/translation/build_golden_set.py",
)

DEFAULT_COMMIT_MESSAGE = (
    "chore(catalog): la livraison est re-enracinee sur le main courant"
)


class RerootError(RuntimeError):
    """Echec nomme de la racination."""


def _git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess:
    """Execute une commande git dans `repo` et rend le resultat brut."""
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", *args],
        cwd=str(repo),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if check and proc.returncode != 0:
        raise RerootError(
            f"git {' '.join(args)} -> rc={proc.returncode} : "
            f"{(proc.stderr or proc.stdout).strip()[:400]}"
        )
    return proc


def _is_ancestor(repo: Path, ancestor: str, descendant: str) -> bool:
    """`ancestor` est-il un ancetre de `descendant` ?"""
    proc = _git(repo, "merge-base", "--is-ancestor", ancestor, descendant, check=False)
    return proc.returncode == 0


def _is_generated(path: str) -> bool:
    """Le chemin appartient-il au perimetre des fichiers generes ?"""
    normalised = path.replace("\\", "/")
    return any(
        fnmatch.fnmatch(normalised, pattern) for pattern in GENERATED_PATTERNS
    )


def _conflicted_paths(repo: Path) -> list[str]:
    out = _git(repo, "diff", "--name-only", "--diff-filter=U").stdout
    return [line.strip() for line in out.splitlines() if line.strip()]


def _dirty_paths(repo: Path) -> list[str]:
    """Les chemins modifies non commits (arbre de travail sale)."""
    out = _git(repo, "status", "--porcelain").stdout
    return [line.strip() for line in out.splitlines() if line.strip()]


def _require_clean_tree(repo: Path) -> None:
    """Refuse de raciner un arbre de travail sale.

    C'est le piege mesure le 23/12 (revue de la PR #34212) : appele avant
    l'etape de commit du workflow, l'organe voyait une regeneration non
    commitee, git refusait la fusion (« local changes would be
    overwritten »), aucun chemin n'etait en conflit -- et l'organe rendait
    `rerooted` avec le code 0. Un echec sans conflit est un echec.
    """
    dirty = _dirty_paths(repo)
    if dirty:
        raise RerootError(
            "l'arbre de travail porte des modifications non commitees : "
            + " | ".join(dirty[:5])
            + " -- la racination exige un arbre propre (comiter la "
            "regeneration avant de raciner)"
        )


def _merge_resolving_by_hunk(repo: Path, main_ref: str) -> list[str]:
    """Fusionne `main_ref` en resolvant les conflits **par bloc**.

    Une premiere fusion (sans option) etablit la **liste des chemins en
    conflit** ; c'est elle qui borne la resolution : un conflit hors du
    perimetre genere annule la fusion (l'appelant s'en charge).

    La fusion est ensuite rejouee avec `-X ours` : git ne retient *notre*
    texte que sur les blocs qui entrent en conflit et **conserve les blocs
    non conflictuels de `main`** -- contrairement a notre version du fichier
    entier (`git show :2:<chemin>`), qui perdait les lignes que `main` avait
    changees ailleurs dans le meme fichier (la barre de navigation de
    `_quarto.yml`, par exemple).

    Le meme couple (base, tete) donne la meme liste de conflits : le
    perimetre borne reste donc valable pour cette seconde fusion.
    """
    merge = _git(repo, "merge", "--no-commit", "--no-ff", "-X", "ours", main_ref, check=False)
    if merge.returncode != 0:
        remaining = _conflicted_paths(repo)
        _git(repo, "merge", "--abort", check=False)
        raise RerootError(
            "la resolution par bloc a echoue : "
            + (", ".join(remaining) if remaining else "fusion refusee")
            + f" (git merge -X ours rc={merge.returncode}) -- la fusion est "
            "annulee, la livraison n'est pas poussee"
        )
    return _conflicted_paths(repo)


def _run_generators(repo: Path, generators: list[str]) -> list[str]:
    """Execute les generateurs rapides et rend ceux qui ont echoue."""
    failures: list[str] = []
    for command in generators:
        proc = subprocess.run(
            command,
            cwd=str(repo),
            shell=True,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if proc.returncode != 0:
            failures.append(f"{command} (rc={proc.returncode})")
    return failures


def _fetch_main(repo: Path, remote: str, main_ref: str) -> None:
    """Recharge la reference de `main` sur le remote nomme.

    `git fetch <remote> <main_ref>` chercherait `origin/main` SUR le remote
    (la branche distante s'appelle `main`) : le refspec explicite est donc
    `refs/heads/main:refs/remotes/origin/main`, et la reference de suivi est
    mise a jour meme si la configuration du clone ne prevoit pas le refspec.
    """
    prefix = f"{remote}/"
    if main_ref.startswith(prefix):
        branch = main_ref[len(prefix) :]
        _git(
            repo,
            "fetch",
            remote,
            f"+refs/heads/{branch}:refs/remotes/{remote}/{branch}",
        )
    else:
        _git(repo, "fetch", remote, main_ref)


def reroot(
    repo: Path,
    remote: str,
    main_ref: str,
    generators: list[str],
    fetch: bool = True,
    branch: str | None = None,
    commit: bool = False,
    commit_message: str = DEFAULT_COMMIT_MESSAGE,
) -> dict:
    """Racine la branche de livraison sur `main_ref` et rend un rapport."""
    if not (repo / ".git").exists():
        raise RerootError(f"{repo} n'est pas un depot git")

    _require_clean_tree(repo)

    if fetch:
        _fetch_main(repo, remote, main_ref)

    if branch:
        current = _git(repo, "rev-parse", "--abbrev-ref", "HEAD").stdout.strip()
        if current != branch:
            _git(repo, "checkout", branch)

    main_sha = _git(repo, "rev-parse", main_ref).stdout.strip()
    head_sha = _git(repo, "rev-parse", "HEAD").stdout.strip()

    report: dict = {
        "main_sha": main_sha,
        "head_sha": head_sha,
        "action": "none",
        "conflicts": [],
        "generators_failed": [],
        "merge_committed": False,
    }

    if _is_ancestor(repo, main_sha, head_sha):
        # La branche contient deja le main courant : rien a raciner.
        report["action"] = "already-current"
        return report

    merge = _git(repo, "merge", "--no-commit", "--no-ff", main_ref, check=False)
    if merge.returncode != 0:
        conflicted = _conflicted_paths(repo)
        if not conflicted:
            # Un echec **sans** chemin en conflit n'est pas une fusion : c'est
            # un obstacle (arbre sale, hook, ...). Le dire, ne pas rendre
            # « rerooted » avec le code 0.
            message = (merge.stderr or merge.stdout).strip()[:400]
            _git(repo, "merge", "--abort", check=False)
            raise RerootError(
                "la fusion a echoue sans chemin en conflit : "
                f"{message} -- la livraison n'est pas poussee"
            )
        report["conflicts"] = conflicted
        outside = [path for path in conflicted if not _is_generated(path)]
        if outside:
            _git(repo, "merge", "--abort", check=False)
            raise RerootError(
                "conflit de fusion hors perimetre genere : "
                + ", ".join(outside)
                + " -- la fusion est annulee, la livraison n'est pas poussee"
            )
        # Rejouer la fusion en resolvant **par bloc** (les changements de
        # `main` hors conflit sont conserves).
        _git(repo, "merge", "--abort", check=False)
        _merge_resolving_by_hunk(repo, main_ref)

    report["action"] = "rerooted"

    failures = _run_generators(repo, generators)
    report["generators_failed"] = failures
    if failures:
        raise RerootError("generateur rapide en echec : " + ", ".join(failures))

    if commit:
        _git(repo, "add", "-A")
        _git(repo, "commit", "-m", commit_message)
        report["merge_committed"] = True
        report["head_sha"] = _git(repo, "rev-parse", "HEAD").stdout.strip()

    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Re-root la branche de livraison du catalogue sur le main le plus "
            "frais, pour que la PR de livraison soit une avancee rapide sur "
            "main (jusqu'au prochain commit qui touche le perimetre genere)."
        )
    )
    parser.add_argument("--repo", default=str(REPO_ROOT), help="racine du depot")
    parser.add_argument("--remote", default="origin")
    parser.add_argument("--main-ref", default="origin/main")
    parser.add_argument(
        "--branch",
        default=None,
        help=(
            "branche de livraison a raciner (par defaut : la branche courante)"
        ),
    )
    parser.add_argument(
        "--no-fetch",
        action="store_true",
        help="ne pas recharger les references (la fetch est deja faite)",
    )
    parser.add_argument(
        "--generator",
        action="append",
        default=None,
        help=(
            "generateur rapide a re-executer sur l'arbre fusionne "
            "(repetable ; par defaut : la liste canonique)"
        ),
    )
    parser.add_argument(
        "--no-generators",
        action="store_true",
        help="ne re-executer aucun generateur (diagnostic)",
    )
    parser.add_argument(
        "--commit",
        action="store_true",
        help="conclure la fusion (commit) au lieu de la laisser en attente",
    )
    parser.add_argument(
        "--commit-message",
        default=DEFAULT_COMMIT_MESSAGE,
        help="message du commit de fusion",
    )
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    args = parser.parse_args(argv)

    if shutil.which("git") is None:
        print("git est absent : instrument incomplet", file=sys.stderr)
        return 2

    repo = Path(args.repo).resolve()
    if args.no_generators:
        generators: list[str] = []
    elif args.generator is not None:
        generators = list(args.generator)
    else:
        generators = list(DEFAULT_GENERATORS)

    try:
        report = reroot(
            repo,
            remote=args.remote,
            main_ref=args.main_ref,
            generators=generators,
            fetch=not args.no_fetch,
            branch=args.branch,
            commit=args.commit,
            commit_message=args.commit_message,
        )
    except RerootError as error:
        if args.json:
            print(json.dumps({"status": "error", "error": str(error)}, ensure_ascii=False))
        else:
            print(f"echec : {error}", file=sys.stderr)
        return 1

    if args.json:
        report["status"] = "ok"
        print(json.dumps(report, ensure_ascii=False))
    else:
        print(
            f"racination : {report['action']} "
            f"(main {report['main_sha'][:12]}, tete {report['head_sha'][:12]})"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
