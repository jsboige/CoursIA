#!/usr/bin/env python3
"""Signale les crédits étudiants susceptibles de contenir un nom (#31621).

Heuristique advisory : elle cherche une mention explicite de contribution
étudiante et au moins deux mots commençant par une majuscule, après retrait
préalable des identifiants GitHub et des références PR. Elle ne prouve pas
l'absence de noms : d'autres formulations et noms peuvent lui échapper.
Les résultats ne reproduisent jamais le contenu des lignes.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Iterator

CREDIT = re.compile(r"\bcontributions?\s+[eé]tudiantes?\b", re.IGNORECASE)
LOGIN = re.compile(r"@[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?")
REFERENCE = re.compile(r"\bPR\s*#\d+|#\d+", re.IGNORECASE)
NAME = re.compile(
    r"\b[A-ZÀ-ÖØ-Þ][A-Za-zÀ-ÖØ-öø-ÿ]+(?:[-'][A-ZÀ-ÖØ-Þa-zà-öø-ÿ]+)*"
    r"\s+[A-ZÀ-ÖØ-Þ][A-Za-zÀ-ÖØ-öø-ÿ'-]+\b"
)


def suspect(line: str) -> bool:
    """Reconnaître une forme courante, y compris si un login est présent."""
    if not CREDIT.search(line):
        return False
    candidate = REFERENCE.sub("", LOGIN.sub("", line))
    return bool(NAME.search(candidate))


def lines(path: Path) -> Iterator[tuple[str, int, str]]:
    """Itérer les lignes Markdown en gardant uniquement leur emplacement."""
    if path.suffix.lower() == ".ipynb":
        notebook = json.loads(path.read_text(encoding="utf-8"))
        cells = notebook["cells"]
        if not isinstance(cells, list):
            raise ValueError("La liste des cellules est invalide")
        for index, cell in enumerate(cells):
            if cell.get("cell_type") == "markdown":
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
    args = parser.parse_args()
    if not args.root.is_dir():
        parser.error("le dossier indiqué est introuvable")
    matches = errors = files = 0
    for path in sorted(args.root.rglob("*")):
        if not path.is_file() or (path.suffix.lower() != ".ipynb" and path.name.lower() != "readme.md"):
            continue
        files += 1
        try:
            for cell, number, line in lines(path):
                if suspect(line):
                    print(f"{path.relative_to(args.root)} : cellule {cell}, ligne {number}")
                    matches += 1
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
            print(f"Lecture impossible : {path.relative_to(args.root)} ({type(exc).__name__})", file=sys.stderr)
            errors += 1
    print(
        f"{files} fichiers examinés ; {matches} signalement(s) ; {errors} erreur(s). "
        "Détection partielle, à vérifier manuellement."
    )
    return 2 if errors else 1 if matches else 0


if __name__ == "__main__":
    raise SystemExit(main())
