#!/usr/bin/env python3
"""Mesure la couverture des carnets par les pivots CSV déclarés (#30933).

Sans argument, le contrôle lit la déclaration de translations/PERIMETER.md
(section « Affectation des pivots aux séries de carnets ») et échoue si elle
manque ou si elle diverge de l'arbre :

    python scripts/translation/check_pivot_coverage.py

Mesure libre, sans déclaration, depuis la racine du dépôt :

    python scripts/translation/check_pivot_coverage.py --series MyIA.AI.Notebooks/Search \\
        --pivot translations/search-part1/search-part1.csv \\
        --pivot translations/search-part5/search-part5.csv

Répéter --series et --pivot pour déclarer tout le périmètre à examiner.
L'inventaire des carnets provient de HEAD (y compris en checkout sparse).
Les CSV sont lus dans l'arbre de travail : répéter la commande après le
rattachement des chemins par remap_renamed_notebooks.py --repair-main --apply.
Cette mesure ne modifie aucun fichier et ne choisit aucun pivot de référence.

Codes de sortie : 0 = couvert (ou conforme à la déclaration), 1 = anomalie de
couverture ou divergence avec la déclaration, 2 = mesure impossible (dont
déclaration absente ou illisible).
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import subprocess
import sys
from pathlib import Path


DECLARATION = "translations/PERIMETER.md"
NO_PIVOT = "(aucun)"
# Aucune de ces lignes ne commence par « | translations/ » : elles ne sont donc pas
# prises pour des lignes de la matrice des langues lue par check_perimeter.py.
AFFECTATION_HEADER = ["Pivot", "Série", "Carnets de la série", "Carnets du pivot",
                      "Références périmées"]
OVERLAP_HEADER = ["Pivot A", "Pivot B", "Carnets communs", "Cellules communes"]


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


def table_rows(lines: list[str], header: list[str]) -> list[list[str]]:
    """Lignes du tableau portant exactement cet en-tête (accents graves retirés)."""
    def cells(line: str) -> list[str]:
        return [c.strip().strip("`") for c in line.strip().strip("|").split("|")]

    starts = [i for i, line in enumerate(lines)
              if line.startswith("|") and cells(line) == header]
    if len(starts) != 1:
        raise ValueError(f"un tableau unique « | {' | '.join(header)} | » est requis, "
                         f"{len(starts)} trouvé(s)")
    rows = []
    for line in lines[starts[0] + 2:]:
        if not line.startswith("|"):
            break
        row = cells(line)
        if len(row) != len(header):
            raise ValueError(f"ligne de déclaration mal dimensionnée : {line}")
        rows.append(row)
    return rows


def parse_declaration(path: Path) -> tuple[str, list, dict]:
    """Rend (racine du périmètre, affectations, recouvrements) depuis PERIMETER.md."""
    lines = path.read_text(encoding="utf-8").splitlines()
    roots = [m.group(1) for line in lines
             if (m := re.fullmatch(r"Périmètre mesuré : `([^`]+)`", line.strip()))]
    if len(roots) != 1:
        raise ValueError("une ligne unique « Périmètre mesuré : `<dossier>` » est requise")
    affectations = [(pivot, serie, int(total), int(own), int(stale))
                    for pivot, serie, total, own, stale
                    in table_rows(lines, AFFECTATION_HEADER)]
    if not affectations:
        raise ValueError("aucune affectation déclarée")
    pivots = [row[0] for row in affectations if row[0] != NO_PIVOT]
    if len(pivots) != len(set(pivots)):
        raise ValueError("un pivot ne peut être affecté qu'à une série")
    overlaps = {tuple(sorted((a, b))): (int(notebooks), int(cells))
                for a, b, notebooks, cells in table_rows(lines, OVERLAP_HEADER)}
    return roots[0], affectations, overlaps


def cell_keys(path: Path, notebooks: set[str]) -> set[tuple[str, str]]:
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream)
        if "cell_id" not in (reader.fieldnames or []):
            raise ValueError(f"{path} : colonne 'cell_id' requise pour chiffrer un recouvrement")
        return {(row["notebook"], row["cell_id"]) for row in reader
                if row["notebook"] in notebooks}


def check_declaration(repo: Path, declaration: str) -> dict:
    """Confronte la déclaration aux carnets de HEAD et aux CSV de l'arbre de travail."""
    source = repo / declaration
    root, affectations, overlaps = parse_declaration(source)
    base = source.parent
    declared = {row[0] for row in affectations if row[0] != NO_PIVOT}
    for name in sorted(declared):
        if not (base / name).is_file():
            raise ValueError(f"pivot déclaré introuvable : {name}")
    # Tout CSV voisin de la déclaration qui cite le périmètre doit y figurer.
    present = {p.relative_to(base).as_posix(): p for p in sorted(base.rglob("*.csv"))}
    references = {name: read_pivot(path) for name, path in present.items()}
    in_root = sorted(name for name, refs in references.items()
                     if name in declared or any(r.startswith(root + "/") for r in refs))
    paths = [(base / name).relative_to(repo).as_posix() for name in in_root]
    report = coverage(repo, [root], paths)
    short = dict(zip(paths, in_root))
    notebooks = {nb: [short[p] for p in owners] for nb, owners in report["notebooks"].items()}
    info = {short[p]: data for p, data in report["pivots"].items()}

    gaps = [f"pivot non déclaré : {name}" for name in in_root if name not in declared]
    series = {row[1] for row in affectations}
    for nb in notebooks:
        if sum(nb.startswith(serie + "/") for serie in series) != 1:
            gaps.append(f"carnet hors des séries déclarées : {nb}")
    uncovered_declared = {row[1]: row[3] for row in affectations if row[0] == NO_PIVOT}
    for pivot, serie, total, own, stale in affectations:
        members = {nb: owners for nb, owners in notebooks.items()
                   if nb.startswith(serie + "/")}
        if len(members) != total:
            gaps.append(f"{serie} : {total} carnet(s) déclaré(s), {len(members)} mesuré(s)")
        if pivot == NO_PIVOT:
            if stale:
                gaps.append(f"{serie} : la ligne {NO_PIVOT} ne porte pas de référence périmée")
            continue
        measured = sum(pivot in owners for owners in members.values())
        if measured != own:
            gaps.append(f"{pivot} : {own} carnet(s) déclaré(s), {measured} mesuré(s) dans {serie}")
        outside = info[pivot]["in_scope"] + info[pivot]["outside_scope"] - measured
        if outside:
            gaps.append(f"{pivot} : {outside} carnet(s) hors de {serie}")
        if len(info[pivot]["stale"]) != stale:
            gaps.append(f"{pivot} : {stale} référence(s) périmée(s) déclarée(s), "
                        f"{len(info[pivot]['stale'])} mesurée(s)")
    for serie in sorted(series):
        missing = sum(not owners for nb, owners in notebooks.items()
                      if nb.startswith(serie + "/"))
        expected = uncovered_declared.get(serie, 0)
        if missing != expected:
            gaps.append(f"{serie} : {expected} carnet(s) sans pivot déclaré(s), "
                        f"{missing} mesuré(s)")

    shared: dict[tuple[str, str], set[str]] = {}
    for nb, owners in notebooks.items():
        for i, first in enumerate(owners):
            for second in owners[i + 1:]:
                shared.setdefault(tuple(sorted((first, second))), set()).add(nb)
    for pair in sorted(set(shared) | set(overlaps)):
        common = shared.get(pair, set())
        cells = (len(cell_keys(base / pair[0], common) & cell_keys(base / pair[1], common))
                 if common else 0)
        expected = overlaps.get(pair)
        if expected != (len(common), cells):
            text = "non déclaré" if expected is None else f"déclaré {expected[0]}/{expected[1]}"
            gaps.append(f"recouvrement {pair[0]} / {pair[1]} {text}, mesuré "
                        f"{len(common)} carnet(s) / {cells} cellule(s)")

    report["divergences"] = gaps
    return report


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
    parser.add_argument("--declaration", type=relative_path,
                        help=f"déclaration d'affectation (défaut : {DECLARATION}) ; "
                             "exclut --series et --pivot")
    parser.add_argument("--series", action="append", type=relative_path,
                        help="dossier de carnets suivis dans HEAD (répétable)")
    parser.add_argument("--pivot", action="append", type=relative_path,
                        help="CSV à lire dans l'arbre de travail (répétable)")
    parser.add_argument("--json", action="store_true", help="émettre le rapport en JSON")
    args = parser.parse_args(argv)
    if bool(args.series) != bool(args.pivot):
        parser.error("--series et --pivot vont ensemble")
    if args.declaration and args.series:
        parser.error("--declaration exclut --series et --pivot")
    # Les colonnes de texte d’une cellule peuvent dépasser les 128 Kio du lecteur CSV.
    previous_limit = csv.field_size_limit()
    csv.field_size_limit(max(previous_limit, 2**31 - 1))
    try:
        if args.series:
            report = coverage(args.repo, args.series, args.pivot)
        else:
            report = check_declaration(args.repo, args.declaration or DECLARATION)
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
        for gap in report.get("divergences", []):
            print(f"Divergence : {gap}")
    # Avec une déclaration, les manques et recouvrements déclarés sont admis.
    if "divergences" in report:
        return int(any(report[key] for key in ("divergences", "entirely_stale", "empty")))
    return int(any(report[key] for key in ("missing", "multiple", "entirely_stale", "empty")))


if __name__ == "__main__":
    raise SystemExit(main())
