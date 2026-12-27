#!/usr/bin/env python3
"""Add real Quarto listing-grid vignettes to notebooks (#27750).

The Quarto ``listing:`` grid (``index.qmd``) renders one card per notebook and
takes the card thumbnail from a ``raw`` cell placed FIRST in the notebook,
carrying YAML front matter ``image: <relpath>``. The PNG lives in the
series-level ``assets/vignettes/`` directory.

For each target notebook this organe:

1. extracts the first ``image/png`` already present in the notebook's
   COMMITTED cell outputs (no re-execution),
2. saves it to ``<series>/assets/vignettes/<stem>.png``,
3. inserts a ``raw`` cell with the ``image:`` front matter as the FIRST cell.

Insertion is a SURGICAL TEXT edit at the ``"cells": [`` anchor, so no existing
byte of the notebook is re-flowed (unlike a full nbformat/json re-serialisation,
which would re-indent the file and normalise source lists). Only a raw cell and
a PNG are added; no code cell is touched, so committed outputs are preserved
verbatim (rules C.2 / C.3 — no re-execution due). The file is written with LF
line endings, the form the repo commits notebooks in (``eol: lf``).

The relative path is::

    ("../" * depth) + "assets/vignettes/" + stem + ".png"

where ``depth`` is the number of subdirectories between the series root
(``MyIA.AI.Notebooks/<SERIES>``) and the notebook's own directory.

Idempotent: a notebook whose first cell is already a raw ``image:`` front
matter cell is skipped.

Usage::

    python scripts/notebook_tools/prose/add_vignettes.py <notebook> [<notebook> ...]
        [--dry-run]

Exit 0 on success (including skips), 1 if any notebook had no extractable
figure.
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import sys

NOTEBOOKS_ROOT = "MyIA.AI.Notebooks"


def _parts(rel_path: str) -> list[str]:
    return rel_path.replace("\\", "/").split("/")


def series_root_for(rel_path: str) -> str:
    """``MyIA.AI.Notebooks/GameTheory/SocialChoice/x.ipynb`` -> ``.../GameTheory``."""
    parts = _parts(rel_path)
    if len(parts) < 3 or parts[0] != NOTEBOOKS_ROOT:
        raise ValueError(f"not under {NOTEBOOKS_ROOT}/<series>/: {rel_path}")
    return "/".join(parts[:2])


def depth_from_series(rel_path: str) -> int:
    """Subdirs between the series root and the notebook's own directory."""
    return len(_parts(rel_path)) - 3


def first_png_b64(nb: dict) -> str | None:
    """First image/png in committed outputs, else None."""
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        for out in cell.get("outputs", []):
            data = out.get("data")
            if isinstance(data, dict) and "image/png" in data:
                img = data["image/png"]
                if isinstance(img, list):
                    img = "".join(img)
                return img
    return None


def already_has_vignette(nb: dict) -> bool:
    cells = nb.get("cells", [])
    if not cells:
        return False
    first = cells[0]
    if first.get("cell_type") != "raw":
        return False
    src = first.get("source", "")
    if isinstance(src, list):
        src = "".join(src)
    return "image:" in src


def build_raw_cell(relpath: str, cell_indent: int, cell_id: str) -> str:
    """The raw front-matter cell as text, indented to match the file."""
    i0 = " " * cell_indent
    i1 = " " * (cell_indent + 1)
    i2 = " " * (cell_indent + 2)
    return (
        f"{i0}{{\n"
        f"{i1}\"cell_type\": \"raw\",\n"
        f"{i1}\"id\": \"{cell_id}\",\n"
        f"{i1}\"metadata\": {{}},\n"
        f"{i1}\"source\": [\n"
        f"{i2}\"---\\n\",\n"
        f"{i2}\"image: {relpath}\\n\",\n"
        f"{i2}\"---\"\n"
        f"{i1}]\n"
        f"{i0}}},\n"
    )


def insert_raw_cell(text: str, relpath: str) -> str:
    """Insert the raw cell as the first element of the ``cells`` array."""
    anchor = text.index('"cells": [')
    nl = text.index("\n", anchor)
    insert_pos = nl + 1
    # indent of the first existing cell's opening brace
    rest = text[insert_pos:]
    cell_indent = len(rest) - len(rest.lstrip(" "))
    # fixed ID, the repo convention for vignette cells (series Search,
    # e.g. MGS-04-Islands-CSharp): deterministic diffs across runs (Hermes R4)
    cell_id = "quarto-vignette"
    block = build_raw_cell(relpath, cell_indent, cell_id)
    return text[:insert_pos] + block + text[insert_pos:]


def process(nb_path_abs: str, rel_path: str, dry_run: bool, root: str = ".") -> tuple[bool, str]:
    with open(nb_path_abs, encoding="utf-8") as fh:
        text = fh.read()
    # validate + inspect the parsed form (never trust the text alone)
    nb = json.loads(text)

    if already_has_vignette(nb):
        return True, f"SKIP  {rel_path}  (already has an image: front matter cell)"

    b64 = first_png_b64(nb)
    if b64 is None:
        return False, f"NOIMG {rel_path}  (no image/png in committed outputs)"

    stem = os.path.splitext(os.path.basename(rel_path))[0]
    depth = depth_from_series(rel_path)
    relpath = ("../" * depth) + f"assets/vignettes/{stem}.png"
    series_root = series_root_for(rel_path)
    # resolve the PNG against the REPO ROOT, not the process cwd: a relative
    # series_root joined against a bare dirname used to land the file outside
    # the tree whenever --cwd was given (Hermes R1)
    png_abs = os.path.normpath(os.path.join(
        os.path.abspath(root),
        series_root, "assets", "vignettes", f"{stem}.png",
    ))

    if dry_run:
        return True, f"OK    {rel_path}  ->  {relpath}"

    # normalise to LF (the committed form), then surgical insert
    text_lf = text.replace("\r\n", "\n")
    new_text = insert_raw_cell(text_lf, relpath)

    # verify the result parses and the raw cell is now first
    new_nb = json.loads(new_text)
    assert new_nb["cells"][0]["cell_type"] == "raw"
    assert "image:" in "".join(new_nb["cells"][0]["source"])
    assert len(new_nb["cells"]) == len(nb["cells"]) + 1

    os.makedirs(os.path.dirname(png_abs), exist_ok=True)
    with open(png_abs, "wb") as fh:
        fh.write(base64.b64decode(b64))
    with open(nb_path_abs, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(new_text)
    return True, f"OK    {rel_path}  ->  {relpath}  ({os.path.getsize(png_abs)} B)"


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("notebooks", nargs="+", help="notebook paths (repo-relative)")
    ap.add_argument("--dry-run", action="store_true", help="report without writing")
    ap.add_argument("--cwd", default=".", help="repo root to resolve paths against")
    args = ap.parse_args(argv)

    ok_all = True
    for rel in args.notebooks:
        rel_n = rel.replace("\\", "/")
        abs_path = os.path.join(args.cwd, rel_n)
        if not os.path.exists(abs_path):
            ok_all = False
            print(f"MISS  {rel_n}  (file not found)")
            continue
        try:
            ok, msg = process(abs_path, rel_n, args.dry_run, args.cwd)
        except Exception as exc:  # noqa: BLE001 - report and continue
            ok = False
            msg = f"ERROR {rel_n}  ({exc})"
        print(msg)
        ok_all = ok_all and ok
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
