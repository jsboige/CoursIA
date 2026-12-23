#!/usr/bin/env python3
"""Signaler en advisory les carnets modifies sans introduction pedagogique.

La reconnaissance repose sur une liste fermee de motifs ; des introductions
valides peuvent donc etre signalees a tort.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
PURPOSE_PATTERNS = (
    re.compile(
        r"\b(?:ce|cet|cette)\s+(?:notebook|carnet|document|séance)\s+"
        r"(?:présente|explore|introduit|étudie|analyse|compare|montre|"
        r"permet|vise|explique|illustre|construit|applique)\b",
        re.IGNORECASE,
    ),
    re.compile(
        r"\b(?:vous allez|vous apprendrez|vous saurez|vous pourrez|"
        r"nous allons|nous étudierons|on va)\b",
        re.IGNORECASE,
    ),
    re.compile(
        r"\b(?:learning objectives?|this notebook|this tutorial)\s+"
        r"(?:are|is|introduces|explores|presents|examines|compares|"
        r"demonstrates|teaches|you will)\b",
        re.IGNORECASE,
    ),
    re.compile(
        r"\b(?:the goal|the purpose)\s+(?:is|of this notebook is)\b", re.IGNORECASE
    ),
)
OBJECTIVES_HEADING = re.compile(
    r"^\s*(?:#{1,6}\s*)?(?:\*\*)?objectifs?(?: d['’]apprentissage)?"
    r"(?:\*\*)?(?P<rest>.*)$",
    re.IGNORECASE,
)
# Un `inline` n'est un enonce que s'il est suivi d'un deux-points, ou s'il
# n'est pas sur une ligne commencant par `#` : un titre nu (`# Objectifs`)
# ne prouve rien, et `## Objectifs pédagogiques du carnet :` non plus.
INLINE_ON_HEADING = re.compile(r"^\s*#{1,6}\s")


def _inline_statement(rest: str, line: str) -> str:
    """Retourne la partie de l'`inline` qui constitue un enonce (vide sinon).

    Un `inline` n'est un enonce que s'il suit un deux-points, ou s'il n'est
    pas sur une ligne commencant par `#` : un titre nu (`# Objectifs`) ne
    prouve rien, et `## Objectifs pedagogiques du carnet :` non plus.
    """
    text = rest.strip()
    if not text:
        return ""
    if ":" in text:
        _, _, after = text.partition(":")
        return after.strip()
    if INLINE_ON_HEADING.match(line):
        return ""
    return text


def cell_source(cell: dict) -> str:
    source = cell.get("source", "")
    return "".join(source) if isinstance(source, list) else str(source)


def has_purpose_statement(markdown: str) -> bool:
    """Retourne vrai si la prose exprime un objectif, pas seulement un titre."""
    if any(pattern.search(markdown) for pattern in PURPOSE_PATTERNS):
        return True
    lines = markdown.splitlines()
    for index, line in enumerate(lines):
        heading = OBJECTIVES_HEADING.match(line)
        if not heading:
            continue
        inline = heading.group("rest").strip()
        statement = _inline_statement(inline, line)
        if len(re.findall(r"\w+", statement, flags=re.UNICODE)) >= 3:
            return True
        for following in lines[index + 1 :]:
            candidate = following.strip()
            if not candidate:
                continue
            if candidate.startswith("#"):
                break
            if candidate.startswith(("-", "*", "+")):
                candidate = candidate[1:].strip()
            if len(re.findall(r"\w+", candidate, flags=re.UNICODE)) >= 3:
                return True
            break
    return False


def _findings(cells: list[dict]) -> list[dict]:
    """Retourne les défauts de but dans la zone précédant le premier code."""
    first_code = next(
        (index for index, cell in enumerate(cells) if cell.get("cell_type") == "code"),
        None,
    )
    if first_code is None:
        return []

    opening_markdown = [
        cell_source(cell)
        for cell in cells[:first_code]
        if cell.get("cell_type") == "markdown" and cell_source(cell).strip()
    ]
    if not opening_markdown:
        return [{"kind": "MISSING_OPENING_MARKDOWN", "cell": first_code}]
    if not any(has_purpose_statement(source) for source in opening_markdown):
        return [{"kind": "MISSING_PURPOSE_STATEMENT", "cell": first_code}]
    return []


def analyze(head_cells: list[dict], base_cells: list[dict] | None = None) -> list[dict]:
    """Ne signale que les défauts nouveaux par rapport à la base de la PR."""
    head_findings = _findings(head_cells)
    if not head_findings:
        return []
    if base_cells is not None and _findings(base_cells):
        return []
    return head_findings


def merge_base(base: str, head: str) -> str:
    """Retourne le commit de fusion de `base` et `head`.

    La comparaison base/head doit se faire au MERGE-BASE : la branche de
    base peut avancer sur le carnet APRES la divergence, et lire ses
    cellules a la tete de `base` ferait porter a la PR un defaut deja
    corrige en amont. C'est la meme borne que le diff a trois points
    `base...head` utilise par `changed_notebooks`.
    """
    result = subprocess.run(
        ["git", "merge-base", base, head],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=REPO_ROOT,
        check=False,
    )
    commit = result.stdout.strip()
    if result.returncode or not commit:
        raise RuntimeError(
            f"base de comparaison illisible {base}...{head}: "
            f"{result.stderr.strip() or 'aucun merge-base'}"
        )
    return commit


def base_ref_for(base: str, head: str) -> str:
    """Retourne la ref a lire pour la base de la comparaison.

    Le merge-base est la borne correcte (cf `merge_base`). Si aucun
    merge-base n'est lisible, on retombe sur `base` : c'est alors
    `load_cells` qui rend le message « reference de base illisible », et
    non une erreur de merge-base qui masquerait la cause reelle.
    """
    try:
        return merge_base(base, head)
    except RuntimeError:
        return base


def changed_notebooks(base: str, head: str) -> list[tuple[str, str | None]]:
    result = subprocess.run(
        [
            "git",
            "-c",
            "core.quotePath=false",
            "diff",
            "--name-status",
            "-z",
            "-M",
            "--diff-filter=ACMR",
            f"{base}...{head}",
            "--",
            "*.ipynb",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=REPO_ROOT,
        check=False,
    )
    if result.returncode:
        raise RuntimeError(result.stderr.strip() or "git diff a échoué")

    records = result.stdout.split("\0")
    changed: list[tuple[str, str | None]] = []
    index = 0
    while index < len(records) - 1:
        status = records[index]
        index += 1
        if status.startswith(("R", "C")):
            old_path, new_path = records[index : index + 2]
            changed.append((new_path, old_path))
            index += 2
        else:
            changed.append((records[index], None if status == "A" else records[index]))
            index += 1
    return sorted(changed)


def load_cells(
    ref: str, path: str, *, allow_missing: bool = False
) -> list[dict] | None:
    if allow_missing:
        tree = subprocess.run(
            [
                "git",
                "-c",
                "core.quotePath=false",
                "ls-tree",
                "-r",
                "--name-only",
                ref,
                "--",
                path,
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            cwd=REPO_ROOT,
            check=False,
        )
        if tree.returncode:
            raise RuntimeError(
                f"référence de base illisible {ref}: {tree.stderr.strip()}"
            )
        if not tree.stdout.splitlines():
            return None

    result = subprocess.run(
        ["git", "show", f"{ref}:{path}"],
        capture_output=True,
        cwd=REPO_ROOT,
        check=False,
    )
    if result.returncode:
        raise RuntimeError(f"carnet illisible à {ref}: {path}")
    try:
        notebook = json.loads(result.stdout)
        cells = notebook["cells"]
    except (json.JSONDecodeError, KeyError, TypeError, UnicodeDecodeError) as exc:
        raise RuntimeError(f"format de carnet illisible: {path}") from exc
    if not isinstance(cells, list):
        raise TypeError(f"liste de cellules invalide: {path}")
    return cells


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, help="SHA/ref de la base de la PR")
    parser.add_argument(
        "--head", default="HEAD", help="SHA/ref de la tête (défaut: HEAD)"
    )
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    args = parser.parse_args(argv)

    try:
        paths = changed_notebooks(args.base, args.head)
        # La base de comparaison se lit au MERGE-BASE : la branche de base
        # peut avancer sur le carnet apres la divergence, et ses cellules
        # lues a la tete de `base` feraient porter a la PR un defaut deja
        # corrige en amont.
        base_ref = base_ref_for(args.base, args.head)
        findings = {}
        for path, old_path in paths:
            base_path = old_path if old_path is not None else path
            base_cells = load_cells(base_ref, base_path, allow_missing=True)
            # `allow_missing=True` sur la tete aussi : le message « carnet
            # absent de la tete » doit etre EMIS, pas leve par une exception
            # de lecture qui dirait autre chose.
            head_cells = load_cells(args.head, path, allow_missing=True)
            if head_cells is None:
                raise RuntimeError(f"carnet absent de la tête {args.head}: {path}")
            findings[path] = analyze(head_cells, base_cells)
    except (RuntimeError, TypeError) as exc:
        print(f"Erreur de mesure : {exc}", file=sys.stderr)
        return 2
    except subprocess.CalledProcessError as exc:  # pragma: no cover
        print(f"Erreur de mesure : {exc}", file=sys.stderr)
        return 2
    findings = {path: items for path, items in findings.items() if items}
    report = {
        "base": args.base,
        "base_ref": base_ref,
        "head": args.head,
        "scanned": len(paths),
        "findings": findings,
    }
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        for path, items in findings.items():
            for finding in items:
                print(f"[{finding['kind']}] {path} (cellule de code {finding['cell']})")
        print(
            f"\nADVISORY : {len(paths)} carnet(s) vérifié(s), {len(findings)} constat(s)."
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
