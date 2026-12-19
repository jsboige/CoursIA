#!/usr/bin/env python3
"""Signale les crédits étudiants susceptibles de contenir un nom (#31621).

Heuristique advisory : elle cherche des formulations explicites de crédit
étudiant (« contribution étudiante », « contribution de ... PR étudiante »,
« contribution de **...** », « crédités à », et leurs pendants anglais des
jumeaux `_en` : « student contribution », « contribution by/from ») et au
moins deux mots commençant par une majuscule, après retrait
préalable des identifiants GitHub et des références PR. Elle examine aussi
certaines formulations réparties sur deux lignes consécutives d'une cellule.
Elle ne prouve pas l'absence de noms : d'autres formulations peuvent lui échapper.
Les résultats ne reproduisent jamais le contenu des lignes ; les chemins affichés
peuvent néanmoins contenir des données personnelles ; --counts-only les masque.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
from pathlib import Path
from typing import Iterator

CREDIT = re.compile(
    r"\bcontributions?\s+[eé]tudiantes?\b"
    r"|\bcontributions?\s+de\b[^\n]*\bPR\s+[eé]tudiantes?\b"
    r"|\bcontributions?\s+de\s+\*\*"
    r"|\bcr[eé]dit[eé]s?(?:\*\*)?\s+[aà]\b"
    r"|\bstudent\s+contributions?\b"
    r"|\bcontributions?\s+(?:by|from)\b",
    re.IGNORECASE,
)
LOGIN = re.compile(r"@[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?")
REFERENCE = re.compile(r"\bPR\s*#\d+|#\d+", re.IGNORECASE)
NAME = re.compile(
    r"\b[A-ZÀ-ÖØ-Þ][A-Za-zÀ-ÖØ-öø-ÿ]+(?:[-'][A-ZÀ-ÖØ-Þa-zà-öø-ÿ]+)*"
    r"\s+[A-ZÀ-ÖØ-Þ][A-Za-zÀ-ÖØ-öø-ÿ'-]+\b"
)


# Le nom d'un crédit suit sa formule : on ne le cherche que dans cette fenêtre,
# pour ne pas lire comme un nom un titre placé plus tôt sur une longue ligne.
WINDOW = 120


def suspect(line: str) -> bool:
    """Reconnaître une forme courante, y compris si un login est présent."""
    for match in CREDIT.finditer(line):
        window = line[match.start():match.end() + WINDOW]
        candidate = REFERENCE.sub("", LOGIN.sub("", window))
        if NAME.search(candidate):
            return True
    return False


def lines(path: Path) -> Iterator[tuple[str, int, str]]:
    """Itérer les lignes Markdown en gardant uniquement leur emplacement."""
    if path.suffix.lower() == ".ipynb":
        notebook = json.loads(path.read_text(encoding="utf-8"))
        cells = notebook["cells"]
        if not isinstance(cells, list):
            raise ValueError("La liste des cellules est invalide")
        for index, cell in enumerate(cells):
            if cell["cell_type"] not in ("markdown", "code", "raw"):
                raise ValueError("Type de cellule invalide")
            if cell["cell_type"] == "markdown":
                source = cell["source"]
                text = "".join(source) if isinstance(source, list) else source
                for number, line in enumerate(text.splitlines(), 1):
                    yield str(index), number, line
    else:
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            yield "markdown", number, line


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="Dossier de carnets et README à parcourir")
    parser.add_argument(
        "--counts-only", action="store_true",
        help="Afficher uniquement les compteurs, sans chemins ni détails de lecture",
    )
    args = parser.parse_args()
    if not args.root.is_dir():
        parser.error("le dossier indiqué est introuvable")
    matches = errors = files = 0
    def enumeration_error(exc: OSError) -> None:
        raise exc

    try:
        paths = sorted(
            Path(directory) / name
            for directory, _, names in os.walk(args.root, onerror=enumeration_error)
            for name in names
        )
    except OSError:
        print("0 fichiers examinés ; 0 signalement(s) ; 1 erreur(s). "
              "Énumération impossible ; détection incomplète.")
        return 2
    for path in paths:
        if path.suffix.lower() != ".ipynb" and path.name.lower() != "readme.md":
            continue
        files += 1
        try:
            previous_cell = None
            previous_line = ""
            previous_number = 0
            previous_matched = False
            for cell, number, line in lines(path):
                matched = suspect(line)
                if matched:
                    if not args.counts_only:
                        print(f"{path.relative_to(args.root)} : cellule {cell}, ligne {number}")
                    matches += 1
                elif (cell == previous_cell and number == previous_number + 1
                      and not previous_matched
                      and re.search(r"\bcontributions?\b", previous_line, re.IGNORECASE)
                      and suspect(previous_line + " " + line.lstrip("> "))):
                    if not args.counts_only:
                        print(f"{path.relative_to(args.root)} : cellule {cell}, ligne {previous_number}")
                    matches += 1
                previous_cell, previous_number, previous_line = cell, number, line
                previous_matched = matched
        except (OSError, ValueError, KeyError, TypeError, AttributeError, RecursionError) as exc:
            if not args.counts_only:
                print(f"Lecture impossible : {path.relative_to(args.root)} ({type(exc).__name__})", file=sys.stderr)
            errors += 1
    print(
        f"{files} fichiers examinés ; {matches} signalement(s) ; {errors} erreur(s). "
        "Détection partielle, à vérifier manuellement."
    )
    return 2 if errors else 1 if matches else 0


if __name__ == "__main__":
    raise SystemExit(main())
