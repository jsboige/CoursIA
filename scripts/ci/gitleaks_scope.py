#!/usr/bin/env python3
"""Perimetre de scan gitleaks d'une PR : les fichiers MODIFIES, pas l'arbre.

Contexte (#26383)
-----------------
La jambe `gitleaks` de `.github/workflows/secret-scan.yml` fait, sur une PR,
un checkout de l'arbre ENTIER (`fetch-depth: 1`). Ce checkout est un clone
complet de l'arbre de `main` : sur un runner self-hosted dont la bande
passante vers GitHub est degradee, il est coupe par le plafond de 30 min du
job -- c'est ce qui a coupe les tentatives 1 et 2 du job `Gitleaks secret
scanner` sur #29848 (mesure po-2028 : 0,25 a 0,55 Mo/s vers GitHub, contre
3,9 a 4,9 Mo/s via Cloudflare sur la meme machine ; pack d'un checkout
`depth=1` de `main` : plus de 427 Mo).

Le scan de l'arbre entier reste utile sur `push` (hberge, rapide, et il voit
l'etat de `main`). Sur une PR, il n'apporte rien de nouveau : ce qui
interesse est le contenu que la PR **introduit ou modifie**. Cette PR
remplace donc, sur `pull_request`, le checkout complet par :

1. un clone PARTIEL (`filter: blob:none`) en profondeur 2 sur la ref de
   fusion -- les arbres sont telecharges, les blobs ne le sont pas ;
2. le calcul de la liste des fichiers modifies (`git diff --name-only
   <base> HEAD`) ;
3. la materialisation de CEUX-LA dans l'arbre de travail (un blob a la fois,
   donc une requete de contenu par fichier modifie) ;
4. le scan gitleaks sur cet arbre clairseme (`--no-git`), avec `.gitleaks.toml`
   et `.pre-commit-config.yaml` toujours presents.

Ce que ce module fait, et rien de plus :

* il calcule la liste des fichiers modifies par la PR ;
* il les materialise dans l'arbre de travail ;
* il n'ecrit JAMAIS dans le depot, et ne modifie aucun index git.

Le temoin de ce module est `scripts/tests/test_gitleaks_scope.py` ; le
temoin NEGATIF du job (un faux secret plante dans un fichier modifie doit
faire echouer le job) est rejoue par
`scripts/tests/test_gitleaks_scope.py::test_un_faux_secret_dans_un_fichier
_modifie_est_scanne` (liste) et par le job lui-meme en CI.

Usage (dans le workflow) :

    python3 scripts/ci/gitleaks_scope.py --repo . --materialize

La liste des fichiers est ecrits sur stdout (un chemin par ligne) ; le
resume (base retenue, nombre de fichiers) part sur stderr.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path
from typing import Iterable, Sequence

# Fichiers que le scan doit toujours voir, meme s'ils ne sont pas modifies :
# ils portent la configuration du scan et le pin de version que le job
# compare au hook pre-commit (cf `scripts/check_hooks_parity.py`).
ALWAYS_PRESENT = (".gitleaks.toml", ".pre-commit-config.yaml")

# Modes git qui ne sont pas des fichiers ordinaires : un sous-module
# (160000) n'a pas de blob a scanner, un lien symbolique (120000) est
# reecrit comme un fichier ordinaire (son contenu est la cible du lien).
_MODE_GITLINK = "160000"
_MODE_SYMLINK = "120000"


class ScopeError(RuntimeError):
    """Le perimetre n'a pas pu etre calcule : le job doit echouer bruyamment."""


def _git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(repo), *args],
        check=False,
        capture_output=True,
    )
    if check and proc.returncode != 0:
        raise ScopeError(
            f"`git {' '.join(args)}` a echoue (rc={proc.returncode}) : "
            + proc.stderr.decode(errors="replace").strip()
        )
    return proc


def _git_bytes(repo: Path, *args: str) -> bytes:
    proc = _git(repo, *args)
    return proc.stdout


def head_parents(repo: Path) -> list[str]:
    """Parents de HEAD (liste vide si HEAD est un commit racine)."""
    out = _git_bytes(repo, "rev-list", "--parents", "-n", "1", "HEAD").decode().split()
    return out[1:]


def ensure_base_ref(repo: Path, ref: str = "origin/main") -> str:
    """Garantit que `ref` est resolvable, en lephetant au besoin.

    Le checkout d'une PR ne fetched que la ref de fusion : la branche de base
    peut etre absente. On la fetch en profondeur 2 et SANS blobs (le clone
    est partiel) : seuls les arbres sont necessaires pour un diff de noms.
    """
    probe = _git(repo, "rev-parse", "--verify", "--quiet", ref, check=False)
    if probe.returncode == 0:
        return ref
    # Un refspec SANS destination ne mettrait a jour que FETCH_HEAD : on
    # nomme la destination pour que la reference de suivi existe.
    _git(
        repo,
        "fetch",
        "--filter=blob:none",
        "--depth=2",
        "origin",
        "+refs/heads/main:refs/remotes/origin/main",
    )
    probe = _git(repo, "rev-parse", "--verify", "--quiet", ref, check=False)
    if probe.returncode != 0:
        raise ScopeError(
            f"base introuvable ({ref}) : la branche de base n'a pas pu etre "
            "fetchee ; le perimetre de scan ne peut pas etre calcule"
        )
    return ref


def resolve_base(repo: Path) -> tuple[str | None, str]:
    """Renvoie (base, raison) : le commit contre lequel la PR est diffee.

    Cas normal : HEAD est le commit de fusion (`refs/pull/N/merge`), son
    premier parent est la base -- le diff base..HEAD est exactement ce que
    la PR change.

    Cas de repli : la ref de fusion n'existe pas (PR en conflit) et le
    checkout a pris la tete de la branche. HEAD n'a alors qu'un parent, qui
    n'est PAS la base : on prend le MERGE-BASE de la branche de base et de
    HEAD, c'est-a-dire le commit que la PR a ete empilee sur.

    Cas non determinable (historique tronque, base absente) : on rend
    `None`, et l'appelant scanne l'ARBRE ENTIER -- la forme d'avant, plus
    lente mais correcte. Un perimetre inconnu ne doit jamais produire un
    scan vide : un secret passe pour un secret absent.
    """
    parents = head_parents(repo)
    if len(parents) >= 2:
        return parents[0], "merge-ref (HEAD^1)"
    ref = ensure_base_ref(repo)
    # `--fork-point` donne le point de DERIVEE de la branche (le commit que
    # la PR a ete empilee sur) : c'est la bonne base quand la branche de
    # base a deja recu un commit de fusion qui contient la branche.
    forked = _git(repo, "merge-base", "--fork-point", ref, "HEAD", check=False)
    if forked.returncode == 0:
        base = forked.stdout.decode().strip()
        if base:
            return base, f"repli (HEAD sans parent de fusion) : fork-point({ref}, HEAD)"
    merged = _git(repo, "merge-base", ref, "HEAD", check=False)
    if merged.returncode == 0:
        base = merged.stdout.decode().strip()
        if base:
            return base, f"repli (HEAD sans parent de fusion) : merge-base({ref}, HEAD)"
    return None, "repli : base non determinable (historique tronque)"


def changed_paths(repo: Path, base: str) -> list[str]:
    """Chemins modifies entre `base` et HEAD (noms, pas de contenu)."""
    proc = _git(repo, "diff", "--name-only", "-z", base, "HEAD", check=False)
    if proc.returncode != 0:
        raise ScopeError(
            "git diff --name-only a echoue : "
            + proc.stderr.decode(errors="replace").strip()
        )
    raw = proc.stdout.decode("utf-8", errors="surrogateescape")
    return [p for p in raw.split("\0") if p]


def _entry_modes(repo: Path, paths: Sequence[str]) -> dict[str, str]:
    """Mode git de chaque chemin dans HEAD (160000 = sous-module)."""
    if not paths:
        return {}
    out = _git_bytes(repo, "ls-tree", "-z", "HEAD", "--", *paths)
    modes: dict[str, str] = {}
    for record in out.split(b"\0"):
        if not record:
            continue
        meta, _, path = record.partition(b"\t")
        parts = meta.split()
        if len(parts) < 3:
            continue
        modes[path.decode("utf-8", errors="surrogateescape")] = parts[0].decode()
    return modes


def scope_paths(repo: Path, base: str) -> list[str]:
    """Chemins a scanner : les modifies, plus la configuration toujours presente."""
    paths = changed_paths(repo, base)
    modes = _entry_modes(repo, paths)
    kept: list[str] = []
    for path in paths:
        if path.startswith(".git/") or path == ".git":
            continue
        if modes.get(path) == _MODE_GITLINK:
            continue
        kept.append(path)
    for always in ALWAYS_PRESENT:
        if always not in kept and (repo / always).is_file():
            kept.append(always)
    return kept


def materialize(repo: Path, paths: Iterable[str]) -> list[str]:
    """Ecrit dans l'arbre de travail le contenu de HEAD pour chaque chemin.

    Dans un clone PARTIEL (`filter: blob:none`), le blob n'est pas present :
    `git cat-file blob` declenche le telechargement paresseux (promisor) de
    CE seul blob. C'est le point du dispositif : on ne paie que le contenu
    des fichiers modifies.
    """
    written: list[str] = []
    for path in paths:
        proc = _git(repo, "cat-file", "blob", f"HEAD:{path}", check=False)
        if proc.returncode != 0:
            # Fichier absent de HEAD (suppression) : rien a materialiser.
            continue
        target = repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(proc.stdout)
        written.append(path)
    return written


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=".", help="racine du depot")
    parser.add_argument(
        "--materialize",
        action="store_true",
        help="ecrit le contenu des fichiers du perimetre dans l'arbre de travail",
    )
    parser.add_argument(
        "--base",
        default=None,
        help="base du diff (par defaut : HEAD^1, ou origin/main si HEAD n'a pas de parent de fusion)",
    )
    args = parser.parse_args(argv)

    repo = Path(args.repo).resolve()
    try:
        if args.base:
            base, reason = args.base, "base imposee"
        else:
            base, reason = resolve_base(repo)
    except ScopeError as exc:
        print(f"::error title=Perimetre gitleaks introuvable::{exc}", file=sys.stderr)
        return 1

    if base is None:
        # Perimetre indetermine : on scanne l'ARBRE ENTIER (forme d'avant).
        # Un scan vide ferait passer une PR qui introduit un secret.
        print(
            "::warning title=Perimetre gitleaks indetermine::"
            f"{reason} -- scan de l'arbre entier (forme d'avant, plus lente mais "
            "correcte)",
            file=sys.stderr,
        )
        try:
            _git(repo, "sparse-checkout", "disable")
        except ScopeError as exc:
            print(
                f"::error title=Perimetre gitleaks indetermine::{exc}", file=sys.stderr
            )
            return 1
        print(
            "[gitleaks-scope] perimetre indetermine -- arbre entier materialise",
            file=sys.stderr,
        )
        return 0

    try:
        paths = scope_paths(repo, base)
    except ScopeError as exc:
        print(f"::error title=Perimetre gitleaks introuvable::{exc}", file=sys.stderr)
        return 1

    changed = [p for p in paths if p not in ALWAYS_PRESENT]
    if not changed and not reason.startswith("merge-ref"):
        # Perimetre vide alors que la PR a change des fichiers : la base est
        # mal choisie (ou l'historique est trop tronque). On degrade en
        # ARBRE ENTIER plutot que de scanner un ensemble vide -- un secret
        # passe pour un secret absent.
        print(
            "::warning title=Perimetre gitleaks vide::"
            f"base={base} ({reason}) alors que la PR modifie des fichiers -- "
            "scan de l'arbre entier (forme d'avant, plus lente mais correcte)",
            file=sys.stderr,
        )
        try:
            _git(repo, "sparse-checkout", "disable")
        except ScopeError as exc:
            print(
                f"::error title=Perimetre gitleaks indetermine::{exc}", file=sys.stderr
            )
            return 1
        print(
            "[gitleaks-scope] perimetre vide -- arbre entier materialise",
            file=sys.stderr,
        )
        return 0

    for path in paths:
        print(path)

    written: list[str] = []
    if args.materialize:
        try:
            written = materialize(repo, paths)
        except OSError as exc:
            print(
                f"::error title=Materialisation gitleaks impossible::{exc}",
                file=sys.stderr,
            )
            return 1

    print(
        f"[gitleaks-scope] base={base} ({reason}) ; "
        f"{len(paths)} fichier(s) au perimetre ; {len(written)} materialise(s)",
        file=sys.stderr,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
