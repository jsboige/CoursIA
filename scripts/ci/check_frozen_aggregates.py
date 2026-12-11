#!/usr/bin/env python3
"""Temoign des agregats derives geles (#30822, voie 1, arbitrage c0274).

Trois agregats derives sont **geles** sur ``main`` : chaque PR depose ses
entrees dans le dossier de fragments ``<agregat>.d/``, et les organes qui
les consomment lisent l'union du fichier gele et des fragments (deja
merge, #30893 / #30894). Ce temoin rend ROUGE toute PR qui ecrit encore le
fichier gele lui-meme :

    scripts/notebook_tools/live_read_registry.json
        -> scripts/notebook_tools/live_read_registry.d/
    scripts/tests/baseline_nb_nav_coverage.json
        -> scripts/tests/baseline_nb_nav_coverage.d/
    scripts/notebook_tools/pedagogy_density_baseline.json
        -> scripts/notebook_tools/pedagogy_density_baseline.d/

Le verdict est BORNE AU DIFF (``base...head``, merge-base) : une PR n'est
chargee que de ce qu'elle change, et une PR qui ne touche aucun des trois
fichiers est verte par construction.

Controle positif -- ``--self-test`` : le temoin prouve qu'il tire (un diff
factice qui ecrit un fichier gele rend 1 ; un diff de fragments seuls,
vide ou etranger, rend 0). Un detecteur qui ne prouve pas qu'il tire est
indiscernable d'un detecteur debranche (lecons #11685 / #12817, pattern
TRANCHE54).

Usage
-----
    check_frozen_aggregates.py --base origin/main --head HEAD
    check_frozen_aggregates.py --self-test

Codes de sortie
---------------
    0  aucun agrégat gelé n'est modifié par le diff
    1  le diff modifie au moins un agrégat gelé (déposer les entrées dans
       le dossier ``.d/`` à la place)
    2  la mesure a échoué (git n'a pas rendu de diff) — jamais un vert sur
       un diff illisible
"""
from __future__ import annotations

import argparse
import subprocess
import sys
from collections.abc import Callable, Sequence
from pathlib import Path

EXIT_CLEAN = 0
EXIT_FROZEN_WRITE = 1
EXIT_UNREADABLE = 2

REPO_ROOT = Path(__file__).resolve().parents[2]

#: Les trois agregats geles de la voie 1 de #30822, vers le dossier de
#: fragments ou la PR doit deposer ses entrees a la place.
FROZEN_AGGREGATES: dict[str, str] = {
    "scripts/notebook_tools/live_read_registry.json":
        "scripts/notebook_tools/live_read_registry.d/",
    "scripts/tests/baseline_nb_nav_coverage.json":
        "scripts/tests/baseline_nb_nav_coverage.d/",
    "scripts/notebook_tools/pedagogy_density_baseline.json":
        "scripts/notebook_tools/pedagogy_density_baseline.d/",
}

#: Point de couture des tests : runner(cmd, timeout) -> (code, stdout, stderr).
Runner = Callable[..., tuple[int, str, str]]


def run_subprocess(cmd: Sequence[str], timeout: float | None = None) -> tuple[int, str, str]:
    """Execute ``cmd`` sans shell et rend ``(code, stdout, stderr)`` : le runner par defaut."""
    try:
        proc = subprocess.run(
            list(cmd), capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return 128, "", f"{type(exc).__name__}: {exc}"
    return proc.returncode, proc.stdout, proc.stderr


def changed_files(base: str, head: str, repo: Path,
                  runner: Runner = run_subprocess) -> list[str] | None:
    """Chemins modifies par le diff ``base...head`` (merge-base).

    Rend ``None`` quand git n'a pas pu calculer le diff -- jamais une liste
    vide sur une sortie inattendue.
    """
    rc, out, _ = runner(
        ["git", "-c", "core.quotePath=false", "-C", str(repo),
         "diff", "--name-only", f"{base}...{head}"],
        timeout=120.0,
    )
    if rc != 0:
        return None
    return [line for line in out.splitlines() if line.strip()]


def offending(changed: Sequence[str]) -> list[str]:
    """Agregats geles modifies par le diff, par ordre stable."""
    hit = set(changed)
    return sorted(path for path in FROZEN_AGGREGATES if path in hit)


def report(changed: Sequence[str]) -> tuple[str, int]:
    """ ``(texte, code de sortie)`` : le texte dit le geste a faire a la place."""
    hits = offending(changed)
    if not hits:
        return (f"VERDICT : CLEAN -- {len(changed)} fichier(s) dans le diff, "
                "aucun agrégat gelé touché.", EXIT_CLEAN)
    lines = ["VERDICT : FROZEN WRITE -- le diff écrit dans un agrégat gelé :"]
    for path in hits:
        lines.append(f"  {path}")
        lines.append(f"    -> deposer les entrees dans {FROZEN_AGGREGATES[path]} "
                     "a la place (les organes lisent l'union gele + fragments)")
    lines.append("Les agrégats sont gelés sur main (#30822, voie 1, arbitrage c0274).")
    return "\n".join(lines), EXIT_FROZEN_WRITE


def self_test() -> int:
    """Controles positif + negatif : le temoin prouve qu'il tire."""
    failures: list[str] = []
    # Controle positif : chaque fichier gele, seul dans le diff, rend rouge.
    for path in FROZEN_AGGREGATES:
        got = offending([path])
        if got != [path]:
            failures.append(f"positif : {path} -> {got} (attendu [{path}])")
    # Controles negatifs : fragments seuls (le chemin sanctionne), vide,
    # etranger -- tous verts.
    fragments = [f"{d}2026-12-11-branche.json" for d in FROZEN_AGGREGATES.values()]
    for label, sample in (
        ("fragments seuls", fragments),
        ("diff vide", []),
        ("sans rapport", ["README.md", "MyIA.AI.Notebooks/Foo.ipynb"]),
    ):
        if offending(sample) != []:
            failures.append(f"negatif : {label} -> {offending(sample)} (attendu [])")
    # Le rapport d'un hit nomme le dossier de fragments de remplacement.
    text, rc = report(["scripts/tests/baseline_nb_nav_coverage.json", "x.md"])
    if rc != EXIT_FROZEN_WRITE:
        failures.append(f"rapport : rc {rc} (attendu {EXIT_FROZEN_WRITE})")
    elif "baseline_nb_nav_coverage.d/" not in text:
        failures.append("rapport : le dossier de fragments n'est pas nomme")
    if failures:
        print("self-test: ECHEC")
        for line in failures:
            print(f"  {line}")
        return EXIT_FROZEN_WRITE
    print("self-test: OK -- controle positif (3 geles -> rouge) et negatifs "
          "(fragments/vide/etranger -> vert) verifies.")
    return EXIT_CLEAN


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", help="rev de base du diff (ex: origin/main)")
    parser.add_argument("--head", default="HEAD", help="rev de tete (defaut: HEAD)")
    parser.add_argument("--self-test", action="store_true",
                        help="controles positif + negatif, sans depot")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if not args.base:
        parser.error("--base requis (hors --self-test)")
    changed = changed_files(args.base, args.head, REPO_ROOT)
    if changed is None:
        print(f"VERDICT : UNREADABLE -- git n'a pas rendu de diff "
              f"({args.base}...{args.head}).", file=sys.stderr)
        return EXIT_UNREADABLE
    text, rc = report(changed)
    print(text)
    return rc


if __name__ == "__main__":
    sys.exit(main())
