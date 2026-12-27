#!/usr/bin/env python3
"""Bloque toute hausse des identifiants de cellule invalides par carnet."""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ID_RE = re.compile(r"^[A-Za-z0-9_-]{1,64}$")


def invalid_count(text: str) -> int | None:
    """Compte les défauts d'id; None signifie que le format ne les exige pas."""
    doc = json.loads(text)
    version = (doc.get("nbformat", 0), doc.get("nbformat_minor", 0))
    if version < (4, 5):
        return None
    cells = doc.get("cells")
    if not isinstance(cells, list):
        raise ValueError("propriété cells absente ou invalide")
    count = 0
    seen: set[str] = set()
    for cell in cells:
        value = cell.get("id") if isinstance(cell, dict) else None
        if not isinstance(value, str) or not ID_RE.fullmatch(value):
            count += 1
        elif value in seen:
            count += 1
        else:
            seen.add(value)
    return count


def changed_notebook_pairs(base: str) -> list[tuple[str, str]]:
    """Rend (chemin dans la base, chemin dans HEAD) pour chaque carnet modifié.

    Un carnet renommé (statut `R`) se compare au blob de son ANCIEN chemin.
    Lire la base sous le nouveau chemin ne trouvait rien : la base valait 0,
    et un carnet antérieur à nbformat 4.5, renommé sans retouche, rendait `0 -> None`,
    lu comme un retour au format ancien (#31970 : six carnets QC Python
    renommés au canon, aucun id touché). Une copie (`C`) reste un carnet
    neuf : la source existe toujours, ses défauts s'ajoutent au dépôt.
    """
    # `-c core.quotePath=false` : sans ce drapeau, git cite les chemins non
    # ASCII et le chemin cite n'existe pas sur le disque -- la lecture du
    # carnet levait `Invalid argument` et l'organe rendait exit 2 « mesure
    # impossible » au lieu de mesurer (#28632). Precedent dans le depot :
    # `check_notebook_navlinks.py`, `check_notebook_nav_chain.py`. `-z`
    # rend les chemins bruts séparés par NUL ; le drapeau reste par symétrie.
    result = subprocess.run(
        ["git", "-c", "core.quotePath=false",
         "diff", "--name-status", "-z", "-M", "--diff-filter=ACMR",
         f"{base}...HEAD", "--", "*.ipynb"],
        capture_output=True, text=True, encoding="utf-8",
    )
    if result.returncode:
        raise RuntimeError(result.stderr.strip())
    fields = result.stdout.split("\0")
    pairs: list[tuple[str, str]] = []
    i = 0
    while i < len(fields) and fields[i]:
        status = fields[i]
        if status[:1] in ("R", "C"):
            old, new = fields[i + 1], fields[i + 2]
            pairs.append((old if status[:1] == "R" else new, new))
            i += 3
        else:
            pairs.append((fields[i + 1], fields[i + 1]))
            i += 2
    return pairs


def changed_notebooks(base: str) -> list[str]:
    """Chemins dans HEAD des carnets modifiés depuis `base`."""
    return [head for _, head in changed_notebook_pairs(base)]


def compare(base_count: int | None, head_count: int | None) -> bool:
    """Autorise les carnets legacy inchangés, jamais un downgrade depuis 4.5+."""
    if base_count is None:
        return head_count is None or head_count == 0
    if head_count is None:
        return False
    return head_count <= base_count


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", help="ref de base de la PR, par exemple origin/main")
    args = parser.parse_args(argv)
    try:
        pairs = changed_notebook_pairs(args.base)
        paths = [head for _, head in pairs]
        failures = []
        print("Ratchet des ids de cellules (comptes par carnet)")
        for base_path, path in pairs:
            base_blob = subprocess.run(
                ["git", "show", f"{args.base}:{base_path}"], capture_output=True,
                text=True, encoding="utf-8",
            )
            base_count = invalid_count(base_blob.stdout) if base_blob.returncode == 0 else 0
            head_count = invalid_count(Path(path).read_text(encoding="utf-8"))
            state = "OK" if compare(base_count, head_count) else "ÉCHEC"
            origin = f" (renommé depuis {base_path})" if base_path != path else ""
            print(f"{state} {path}{origin}: {base_count} -> {head_count}")
            if not compare(base_count, head_count):
                failures.append(path)
        if failures:
            print("Hausse d'identifiants invalides détectée:", file=sys.stderr)
            for path in failures:
                print(f"  {path}", file=sys.stderr)
            return 1
        print(f"Aucune hausse sur {len(paths)} carnet(s) modifié(s).")
        return 0
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"Erreur: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
