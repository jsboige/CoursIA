#!/usr/bin/env python3
"""Diagnostic des candidats de renommage du catalogue.

``scripts/notebook_tools/generate_catalog.py`` est l'organe : il parle au
disque, a git et a la sortie. La fonctionnalite ajoutee pour signaler les
candidats de renommage melangeait deux choses : les MESURES (la passe
``git log``, la comparaison d'une paire) et les DECISIONS (le filtre des
couples de meme nom, les messages rendus par la CLI).

Ce module porte les deux : la passe ``git log`` en mode hors reseau
(``no_lazy_fetch``), le filtre des candidats, l'examen d'une paire explicite
et les handlers des options ``--candidats-renommages`` /
``--candidat-renommage``. Il ne decide rien sur le catalogue : les couples
rendus sont des hypotheses, pas des liens.

L'organe garde la surface argv et les EFFETS par defaut (``REPO_ROOT``,
``GIT_LOG_TIMEOUT_SECONDS``, ``GitMetadataUnavailable``, ``subprocess``,
``os.environ``) : il passe ses globaux courants a chaque appel, pour que les
tests qui les patchent sur l'organe gardent leur effet. Les valeurs par
defaut ci-dessous sont celles de l'organe, pour un import direct du module.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import time
from difflib import SequenceMatcher
from pathlib import Path
from typing import Callable

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
GIT_LOG_TIMEOUT_SECONDS = 180
GIT_LOG_RENAME_FLAG = "-M100%"
GIT_LOG_PATHSPEC = "MyIA.AI.Notebooks"


class GitMetadataUnavailable(RuntimeError):
    """Leve quand ``git log`` ou ``git diff`` ne peut pas produire de mesure."""


def run_git_log(
    *,
    no_lazy_fetch: bool = False,
    repo_root: Path = REPO_ROOT,
    pathspec: str = GIT_LOG_PATHSPEC,
    rename_flag: str = GIT_LOG_RENAME_FLAG,
    timeout: int = GIT_LOG_TIMEOUT_SECONDS,
    unavailable: type[Exception] = GitMetadataUnavailable,
    parse_name_status: Callable[[str], list[dict]],
    subprocess_module: object = subprocess,
    environ: object = os.environ,
) -> tuple[list[dict], float]:
    """`git log` du depot, decoupe en commits. Leve ``unavailable``.

    La passe rend `--name-status` : c'est ce qui rend le renommage EXACT
    visible (`R100`, compare par OID, sans lecture de blob). `--name-only` ne
    rendait que le nom nouveau, et l'historique anterieur etait perdu (#25865).
    """
    started = time.monotonic()
    try:
        result = subprocess_module.run(  # type: ignore[attr-defined]
            [
                "git", "-c", "core.quotePath=false", "log", rename_flag,
                "--name-status", "--format=COMMIT:%H|%ai|%ae|%s",
                "--", pathspec,
            ],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            cwd=str(repo_root), timeout=timeout,
            **({"env": {**environ, "GIT_NO_LAZY_FETCH": "1"}}  # type: ignore[arg-type]
               if no_lazy_fetch else {}),
        )
    except subprocess_module.TimeoutExpired as exc:  # type: ignore[attr-defined]
        raise unavailable(
            f"'git log' a depasse le delai de {timeout}s (cwd={repo_root})"
        ) from exc
    except FileNotFoundError as exc:
        raise unavailable(f"executable 'git' introuvable (cwd={repo_root})") from exc

    elapsed = time.monotonic() - started
    if result.returncode != 0:
        stderr = (result.stderr or "").strip().replace("\n", " | ")[:500]
        raise unavailable(
            f"'git log' a rendu rc={result.returncode} en {elapsed:.1f}s "
            f"(cwd={repo_root}) -- stderr: {stderr or '(vide)'}"
        )
    return parse_name_status(result.stdout), elapsed


def find_rename_candidates(
    commits: list[dict], *, pathspec: str = GIT_LOG_PATHSPEC,
) -> list[dict]:
    """Repère les suppressions et ajouts de même nom dans un même commit.

    Ce filtre bon marché ne voit ni les changements de nom ni les copies dont
    la source subsiste. Les couples rendus sont des hypothèses, pas des liens.
    """
    prefix = f"{pathspec}/"
    candidates: list[dict] = []
    for commit in commits:
        deleted: dict[str, list[str]] = {}
        added: dict[str, list[str]] = {}
        for path in commit["deleted"]:
            if path.startswith(prefix) and path.endswith(".ipynb"):
                deleted.setdefault(path.rsplit("/", 1)[-1], []).append(path)
        for path in commit["added"]:
            if path.startswith(prefix) and path.endswith(".ipynb"):
                added.setdefault(path.rsplit("/", 1)[-1], []).append(path)
        for name, new_paths in added.items():
            old_paths = deleted.get(name, [])
            for new in new_paths:
                for old in old_paths:
                    candidates.append({
                        "commit": commit["sha"], "ancien": old, "nouveau": new,
                        "ambigu": len(old_paths) > 1 or len(new_paths) > 1,
                    })
    return candidates


def find_changed_name_candidates(
    commits: list[dict], *, pathspec: str = GIT_LOG_PATHSPEC,
    min_ratio: float = 0.6, max_pairs: int = 400,
) -> dict:
    """Repère des noms proches dans un commit, sans comparer les contenus.

    La borne porte sur le produit des ajouts et suppressions du commit entier :
    au-delà il est omis et identifié dans le résultat, jamais tronqué en silence.
    Les résultats sont des hypothèses et non des raccords du catalogue.
    """
    if not 0 <= min_ratio <= 1 or max_pairs < 1:
        raise ValueError("Seuil ou borne de comparaison invalide.")
    prefix = f"{pathspec}/"
    candidates: list[dict] = []
    skipped: list[dict] = []
    for commit in commits:
        old_paths = sorted(p for p in commit["deleted"]
                           if p.startswith(prefix) and p.endswith(".ipynb"))
        new_paths = sorted(p for p in commit["added"]
                           if p.startswith(prefix) and p.endswith(".ipynb"))
        pairs = len(old_paths) * len(new_paths)
        if pairs > max_pairs:
            skipped.append({"commit": commit["sha"], "paires": pairs})
            continue
        matches: list[dict] = []
        for old in old_paths:
            old_name = old.rsplit("/", 1)[-1]
            for new in new_paths:
                new_name = new.rsplit("/", 1)[-1]
                ratio = SequenceMatcher(None, old_name.casefold(),
                                        new_name.casefold(), autojunk=False).ratio()
                if ratio >= min_ratio:
                    matches.append({"commit": commit["sha"], "ancien": old,
                                    "nouveau": new, "proximite_nom": ratio})
        for match in matches:
            match["ambigu"] = any(
                other is not match and (other["ancien"] == match["ancien"]
                                        or other["nouveau"] == match["nouveau"])
                for other in matches
            )
        # Les noms identiques sont déjà servis par l'autre diagnostic, mais
        # comptent comme alternatives lorsqu'on qualifie l'ambiguïté.
        candidates.extend(match for match in matches
                          if match["ancien"].rsplit("/", 1)[-1]
                          != match["nouveau"].rsplit("/", 1)[-1])
    return {"candidats": candidates, "commits_omis": skipped}


def inspect_rename_candidate(
    commit: str, old: str, new: str, *,
    repo_root: Path = REPO_ROOT,
    pathspec: str = GIT_LOG_PATHSPEC,
    timeout: int = GIT_LOG_TIMEOUT_SECONDS,
    unavailable: type[Exception] = GitMetadataUnavailable,
    subprocess_module: object = subprocess,
    environ: object = os.environ,
) -> str:
    """Examine une paire explicite, sans réseau ni modification du catalogue.

    La détection Git est un indice à relire, pas une preuve de continuité.
    Limiter la comparaison à deux chemins évite une détection globale coûteuse.
    """
    if not re.fullmatch(r"[0-9a-fA-F]{7,64}", commit):
        raise ValueError("Le commit doit être un identifiant hexadécimal.")
    prefix = f"{pathspec}/"
    if old == new or any(not p.startswith(prefix) or not p.endswith(".ipynb")
                         or ".." in Path(p).parts for p in (old, new)):
        raise ValueError("Indiquer deux chemins distincts de carnets dans le dépôt.")
    try:
        result = subprocess_module.run(  # type: ignore[attr-defined]
            ["git", "--literal-pathspecs", "-c", "core.quotePath=false", "diff",
             "--no-ext-diff", "--name-status", "-M50%", f"{commit}^", commit,
             "--", old, new],
            cwd=str(repo_root), capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=timeout,
            env={**environ, "GIT_NO_LAZY_FETCH": "1"},  # type: ignore[arg-type]
        )
    except (subprocess_module.TimeoutExpired, FileNotFoundError) as exc:  # type: ignore[attr-defined]
        raise unavailable(f"Comparaison impossible : {exc}") from exc
    if result.returncode:
        raise unavailable(
            f"Comparaison impossible (rc={result.returncode}) : "
            f"{result.stderr.strip()[:500]}"
        )
    return result.stdout


def run_candidats_renommages(
    run_git_log_fn: Callable[..., tuple[list[dict], float]],
    *,
    unavailable: type[Exception] = GitMetadataUnavailable,
    find_candidates: Callable[[list[dict]], list[dict]] = find_rename_candidates,
) -> None:
    """Rend les candidats de renommage en JSON ; ``SystemExit(1)`` si non mesuré."""
    try:
        commits, _ = run_git_log_fn(no_lazy_fetch=True)
    except unavailable as exc:
        print(f"Candidats non mesurés : {exc}", file=sys.stderr)
        raise SystemExit(1)
    print(json.dumps({
        "limites": (
            "Ajout et suppression de même nom, casse exacte, même commit ; "
            "renommages exacts déjà reconnus par Git, noms modifiés et copies "
            "exclus. Aucune similarité mesurée ; hypothèses à examiner. "
            "Historique et objets disponibles localement uniquement."
        ),
        "candidats": find_candidates(commits),
    }, ensure_ascii=False, indent=2))


def run_candidat_renommage(
    inspect_fn: Callable[[str, str, str], str],
    values: tuple[str, str, str],
    *,
    unavailable: type[Exception] = GitMetadataUnavailable,
) -> None:
    """Rend l'indice Git d'une paire ; ``SystemExit(1)`` si non mesurée."""
    try:
        resultat = inspect_fn(*values)
    except (ValueError, unavailable) as exc:
        print(f"Candidat non mesuré : {exc}", file=sys.stderr)
        raise SystemExit(1)
    print("Indice Git uniquement, à vérifier ; aucun raccord appliqué.")
    print(resultat or "Aucune modification détectée pour ces chemins.", end="")


def add_rename_audit_arguments(audit_group: argparse._ArgumentGroup) -> None:
    """Enregistre les trois options de diagnostic des renommages."""
    audit_group.add_argument(
        "--candidats-renommages", action="store_true",
        help="Lister les couples ajout/suppression de même nom à examiner (JSON).",
    )
    audit_group.add_argument(
        "--candidat-renommage", nargs=3, metavar=("COMMIT", "ANCIEN", "NOUVEAU"),
        help=("Comparer une paire au premier parent du commit, sans écrire ni "
              "télécharger ; résultat indicatif à vérifier."),
    )
    audit_group.add_argument(
        "--audit-renommages", action="store_true",
        help=(
            "Compte les carnets dont l'historique reste coupe par un "
            "renommage (avant / apres raccord), et les renommages que "
            "rien n'explique. N'ecrit aucun catalogue."
        ),
    )


def main() -> None:
    """Diagnostic autonome : pas de modification de la CLI du générateur."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-ratio", type=float, default=0.6,
                        help="Proximité minimale des noms, entre 0 et 1.")
    parser.add_argument("--max-pairs", type=int, default=400,
                        help="Nombre maximal de paires par commit.")
    args = parser.parse_args()
    if not 0 <= args.min_ratio <= 1 or args.max_pairs < 1:
        parser.error("--min-ratio doit être entre 0 et 1 et --max-pairs positif")
    # L'import tardif réutilise le parseur et le contrat du générateur sans
    # ajouter une dépendance circulaire lors de l'import normal de ce module.
    import generate_catalog

    try:
        commits, _ = generate_catalog._run_git_log(no_lazy_fetch=True)
    except generate_catalog.GitMetadataUnavailable as exc:
        print(f"Candidats non mesurés : {exc}", file=sys.stderr)
        raise SystemExit(1) from exc
    result = find_changed_name_candidates(
        commits, min_ratio=args.min_ratio, max_pairs=args.max_pairs)
    result["limites"] = (
        "Ajouts et suppressions de noms différents dans le même commit ; "
        "proximité des seuls noms, pas des contenus. Copies exclues ; "
        "commits au-delà de la borne omis et listés. Aucun raccord appliqué. "
        "Historique local uniquement, candidats à vérifier individuellement."
    )
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
