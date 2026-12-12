#!/usr/bin/env python3
"""Mesure la couverture des carnets par les pivots CSV déclarés (#30933).

Exemple depuis la racine du dépôt :

    python scripts/translation/check_pivot_coverage.py --series MyIA.AI.Notebooks/Search \\
        --pivot translations/search-part1/search-part1.csv \\
        --pivot translations/search-part3/search-part3.csv

Répéter --series et --pivot pour déclarer tout le périmètre à examiner.
L'inventaire des carnets provient de HEAD (y compris en checkout sparse).
Les CSV sont lus dans l'arbre de travail : répéter la commande après le
rattachement des chemins par remap_renamed_notebooks.py --repair-main --apply.
Cette mesure ne modifie aucun fichier et ne choisit aucun pivot de référence.

Codes de sortie : 0 = couvert, 1 = anomalie de couverture, 2 = mesure impossible.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import subprocess
import sys
from pathlib import Path


def relative_path(value: str) -> str:
    path = Path(value)
    if not value or path.anchor or ".." in path.parts:
        raise argparse.ArgumentTypeError(f"chemin relatif au dépôt attendu : {value!r}")
    return path.as_posix()


def tracked_notebooks(repo: Path) -> set[str]:
    """Préserve espaces, accents et sauts de ligne dans les noms suivis."""
    cmd = ["git", "-c", "core.quotePath=false", "ls-tree", "--full-tree",
           "-r", "-z", "--name-only", "HEAD"]
    result = subprocess.run(cmd, cwd=repo, capture_output=True, check=True)
    return {os.fsdecode(p) for p in result.stdout.split(b"\0")
            if p.lower().endswith(b".ipynb")}


def read_pivot(path: Path) -> set[str]:
    """Une référence par carnet, quel que soit le nombre de cellules ou de langues."""
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        try:
            header = next(reader, [])
            if header.count("notebook") != 1:
                raise ValueError("une colonne 'notebook' unique est requise")
            index = header.index("notebook")
            references = set()
            for row in reader:
                if not row:
                    continue
                if len(row) != len(header) or not row[index].strip():
                    raise ValueError("ligne incomplète, mal dimensionnée ou carnet vide")
                references.add(row[index])
        except (ValueError, csv.Error) as exc:
            raise ValueError(f"{path}, ligne {reader.line_num} : {exc}") from exc
    return references


def coverage(repo: Path, series: list[str], pivots: list[str]) -> dict:
    top = subprocess.run(["git", "rev-parse", "--show-toplevel"], cwd=repo,
                         capture_output=True, check=True)
    if not repo.samefile(os.fsdecode(top.stdout.removesuffix(b"\n"))):
        raise ValueError(f"--repo doit désigner la racine du dépôt : {repo}")
    tracked = tracked_notebooks(repo)
    scope = set()
    for directory in series:
        prefix = "" if directory == "." else directory + "/"
        members = {path for path in tracked if path.startswith(prefix)}
        if not members:
            raise ValueError(f"aucun carnet suivi dans la série déclarée {directory!r}")
        scope.update(members)

    notebooks = {path: [] for path in sorted(scope)}
    pivot_info = {}
    for pivot in sorted(set(pivots)):
        references = read_pivot(repo / pivot)
        live = references & tracked
        covered = live & scope
        for notebook in covered:
            notebooks[notebook].append(pivot)
        pivot_info[pivot] = {
            "referenced": len(references),
            "in_scope": len(covered),
            "outside_scope": len(live - covered),
            "stale": sorted(references - live),
        }

    return {
        "notebooks": notebooks,
        "pivots": pivot_info,
        "missing": [path for path, owners in notebooks.items() if not owners],
        "multiple": [path for path, owners in notebooks.items() if len(owners) > 1],
        "entirely_stale": [p for p, info in pivot_info.items()
                           if info["stale"] and len(info["stale"]) == info["referenced"]],
        "empty": [p for p, info in pivot_info.items() if not info["referenced"]],
    }


def print_report(report: dict) -> None:
    for path, pivots in report["notebooks"].items():
        print(f"{path} : {', '.join(pivots) if pivots else '(sans pivot)'}")
    for path, info in report["pivots"].items():
        print(f"{path} : {info['in_scope']} carnet(s) du périmètre, "
              f"{info['outside_scope']} hors périmètre, {len(info['stale'])} chemin(s) périmé(s)")
    for key, label in (("missing", "Sans pivot"), ("multiple", "Plusieurs pivots"),
                       ("entirely_stale", "Pivot entièrement périmé"), ("empty", "Pivot vide")):
        for path in report[key]:
            print(f"{label} : {path}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2],
                        help="racine du dépôt (les autres chemins lui sont relatifs)")
    parser.add_argument("--series", action="append", required=True, type=relative_path,
                        help="dossier de carnets suivis dans HEAD (répétable)")
    parser.add_argument("--pivot", action="append", required=True, type=relative_path,
                        help="CSV à lire dans l'arbre de travail (répétable)")
    parser.add_argument("--json", action="store_true", help="émettre le rapport en JSON")
    args = parser.parse_args(argv)
    # Les colonnes de texte d’une cellule peuvent dépasser les 128 Kio du lecteur CSV.
    previous_limit = csv.field_size_limit()
    csv.field_size_limit(max(previous_limit, 2**31 - 1))
    try:
        report = coverage(args.repo, args.series, args.pivot)
    except subprocess.CalledProcessError as exc:
        print(f"Inventaire Git impossible : {os.fsdecode(exc.stderr).strip()}", file=sys.stderr)
        return 2
    except (ValueError, OSError) as exc:
        print(f"Mesure impossible : {exc}", file=sys.stderr)
        return 2
    finally:
        csv.field_size_limit(previous_limit)
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print_report(report)
    return int(any(report[key] for key in ("missing", "multiple", "entirely_stale", "empty")))


if __name__ == "__main__":
    raise SystemExit(main())
