#!/usr/bin/env python3
"""Inventorier les documents suivis et les cellules à traduire, sans les modifier.

Le périmètre est celui des fichiers suivis par Git dans le dépôt indiqué ; les
sous-modules sont des dépôts distincts et ne sont pas parcourus implicitement.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any


def inventory(repo: Path) -> dict[str, Any]:
    """Retourner un inventaire déterministe et les erreurs de lecture éventuelles."""
    prefix = subprocess.run(
        ["git", "rev-parse", "--show-prefix"], cwd=repo, check=True,
        stdout=subprocess.PIPE,
    ).stdout
    if prefix.strip():
        raise ValueError("--repo doit désigner la racine du dépôt Git")
    result = subprocess.run(
        ["git", "ls-files", "-z"], cwd=repo, check=True, stdout=subprocess.PIPE,
    )
    paths = sorted(
        path for item in result.stdout.split(b"\0") if item
        if (path := item.decode("utf-8")).lower().endswith((".ipynb", ".md"))
    )
    markdown = []
    notebooks = []
    errors = []
    for path in paths:
        if path.lower().endswith(".md"):
            markdown.append(path)
            continue
        try:
            data = json.loads((repo / path).read_text(encoding="utf-8"))
            cells = data["cells"]
            if not isinstance(cells, list):
                raise ValueError("cells n'est pas une liste")
            entries = []
            for index, cell in enumerate(cells):
                if not isinstance(cell, dict):
                    raise ValueError(f"cellule {index} invalide")
                kind = cell.get("cell_type")
                if kind in ("markdown", "code"):
                    entries.append({"index": index, "id": cell.get("id"), "type": kind})
            notebooks.append({"path": path, "cells": entries})
        except (OSError, UnicodeError, ValueError, KeyError, TypeError) as exc:
            errors.append({"path": path, "error": str(exc)})
    return {"scope": "git-tracked; submodules excluded", "markdown_files": markdown,
            "notebooks": notebooks, "errors": errors}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd(), help="racine du dépôt Git")
    args = parser.parse_args()
    try:
        report = inventory(args.repo.resolve())
    except (OSError, UnicodeError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"Inventaire impossible : {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 1 if report["errors"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
