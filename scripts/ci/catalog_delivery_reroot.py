#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Racine la branche de livraison du catalogue sur le `main` le plus frais.

Le defaut
----------
`catalog-cron.yml` regenere le catalogue **chaque jour** et le pousse sur la
branche longue `chore/catalog-refresh-pending`. La branche est re-rootee sur
`origin/main` **au debut** du job ; la regeneration, elle, dure 47 min
(run 51313007709 : etape de regeneration 11:06:37Z -> 11:54:00Z, push a
11:54:42Z). Entre le debut et le push, `main` avance de plusieurs commits --
a la vitesse de la flotte (534 commits en 4 jours, median 4 min).

Consequence mesuree : la tete poussee est un **frere** de `main`, jamais son
descendant. La PR de livraison (#32823) est donc evaluee par une fusion a
trois branche sur une base perimee, et elle **conflite** sur les memes lignes
que `main` a modifiees depuis. Mesure (2026-12-23) :

    merge-base  origin/chore/catalog-refresh-pending  origin/main  = eb43b0b7
    ours   (la livraison)  vs merge-base : _quarto.yml      618 lignes
    theirs (main)          vs merge-base : _quarto.yml       56 lignes
    git merge-tree --write-tree <livraison> <main>  -> rc=1 (conflit)

Les trois fichiers en conflit sont exactement ceux que **deux acteurs**
ecrivent : le cron (la regeneration) et les PR de renommage (qui editent
`_quarto.yml` et `docs/curriculum/*.md` a la main). Depuis le 20/12, la
livraison ne descend donc plus sur `main` -- et l'organe de la promesse
quotidienne (`catalog_delivery_age.py`) echoue en consequence.

Ce que fait cet organe
----------------------
Il **re-root la branche de livraison sur le `main` le plus frais**, au moment
ou le job va pousser :

1. `git fetch origin main` ;
2. si la tete de la branche **contient deja** ce `main` : rien a faire ;
3. sinon `git merge --no-commit --no-ff origin/main` -- les conflits sont
   resolus **par notre version** (`git show :2:<chemin>`), et seulement pour
   les fichiers **generes** ; un conflit sur un fichier hors de ce perimetre
   annule la fusion et nomme l'echec ;
4. les generateurs **rapides** (ceux qui lisent l'arbre, pas l'historique
   git) sont re-executes sur l'arbre fusionne, pour que les fichiers
   generes decrivent l'arbre courant ;
5. la fusion est **laissee en attente** (`MERGE_HEAD`) : c'est l'etape de
   commit du workflow qui la conclut.

Le resultat est structurel : **la branche contient `main` comme ancetre**,
donc la PR de livraison est une avancee rapide (fast-forward) sur `main` et
ne peut plus etre `CONFLICTING`. La derive residuelle (le catalogue
regenere sur un arbre de quelques minutes plus ancien) est bornee et se
corrige au passage suivant -- c'est la derive que le cron declare deja depuis
l'amendement du 2026-12-09.

Codes de sortie
---------------
    0  la branche contient le `main` courant (racinee, ou deja a jour)
    1  echec nomme (conflit hors perimetre genere, ou erreur git)
    2  instrument incomplet (git absent, `--help` sans depot, ...)
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import shutil
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# Les fichiers que l'automatisation possede : eux seuls peuvent etre
# resolus par notre version lors d'un conflit de fusion. Un conflit sur un
# fichier du reste du depot n'est pas une derrive de l'automatisation : il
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


class RerootError(RuntimeError):
    """Echec nomme de la racination."""


def _git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess:
    """Execute une commande git dans `repo` et rend le resultat brut."""
    proc = subprocess.run(
        ["git", *args],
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


def _resolve_ours(repo: Path, path: str) -> None:
    """Ecrit notre version du fichier (`git show :2:<chemin>`) et l'indexe.

    `git checkout --ours` est equivaut, mais la forme `git show` est lue sans
    interpretation : elle ne peut pas ramafter un travail non commite, elle
    ecrit exactement l'etage 2 de l'index de fusion.
    """
    blob = subprocess.run(
        ["git", "show", f":2:{path}"],
        cwd=str(repo),
        capture_output=True,
    )
    if blob.returncode != 0:
        raise RerootError(
            f"stage 2 illisible pour {path} : "
            f"{blob.stderr.decode('utf-8', 'replace').strip()[:200]}"
        )
    target = repo / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(blob.stdout)
    _git(repo, "add", "--", path)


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
        branch = main_ref[len(prefix):]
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
) -> dict:
    """Racine la branche de livraison sur `main_ref` et rend un rapport."""
    if not (repo / ".git").exists():
        raise RerootError(f"{repo} n'est pas un depot git")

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
    }

    if _is_ancestor(repo, main_sha, head_sha):
        # La branche contient deja le main courant : rien a raciner.
        report["action"] = "already-current"
        return report

    merge = _git(
        repo, "merge", "--no-commit", "--no-ff", main_ref, check=False
    )
    if merge.returncode != 0:
        conflicted = _conflicted_paths(repo)
        report["conflicts"] = conflicted
        outside = [path for path in conflicted if not _is_generated(path)]
        if outside:
            _git(repo, "merge", "--abort", check=False)
            raise RerootError(
                "conflit de fusion hors perimetre genere : "
                + ", ".join(outside)
                + " -- la fusion est annulee, la livraison n'est pas poussee"
            )
        for path in conflicted:
            _resolve_ours(repo, path)

    report["action"] = "rerooted"

    failures = _run_generators(repo, generators)
    report["generators_failed"] = failures
    if failures:
        raise RerootError("generateur rapide en echec : " + ", ".join(failures))

    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Racine la branche de livraison du catalogue sur le main le plus "
            "frais, pour que la PR de livraison soit une avancee rapide et "
            "ne puisse plus etre CONFLICTING."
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
