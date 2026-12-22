#!/usr/bin/env python3
"""Deplacer une cellule d'un carnet SANS re-identifier les cellules (#33471).

POURQUOI CET ORGANE
-------------------
Le MCP ``jupyter-papermill`` ne sait pas choisir l'identifiant d'une cellule :
``FileUtils.add_cell`` appelle ``nbformat.v4.new_markdown_cell``, qui invente
un id aleatoire ; ``write_notebook`` fait de meme pour chaque cellule qu'il
reecrit. Un deplacement fait avec ``remove_cell`` puis ``add_cell``
re-identifie donc la cellule deplacee, et perd au passage son
``metadata.papermill`` (les nombres y sont reecrits en chaines).

L'identifiant n'est pas un detail : c'est une CLEF dans
``translations/<famille>/<serie>.csv``. Re-identifier la cellule rompt le lien
de traduction et fait rougir ``check_cell_id_churn.py`` (#22595), qui detecte
exactement la signature « id de base absent, source identique sous un autre
id ».

Cet organe deplace la cellule en conservant son objet JSON tel quel : meme id,
meme metadata, meme source, meme sorties. Seul l'ORDRE des cellules change.

INVARIANTS
----------
  I1  dry-run par defaut : rien n'est ecrit sans ``--apply``.
  I2  la cellule deplacee garde son id, sa metadata et sa source.
  I3  les autres cellules conservent leur contenu ; l'identite des octets
      suppose un carnet deja au format canonique de ``nbformat``.
  I4  apres ecriture, le fichier est relu : meme nombre de cellules, meme
      multiset d'ids, cellule deplacee retrouvee a l'indice annonce, avec la
      meme source.

USAGE
-----
    python scripts/notebook_tools/move_notebook_cell.py <carnet.ipynb> \\
        --cell-id <id> --before-heading "## A retenir" [--apply]
    python scripts/notebook_tools/move_notebook_cell.py <carnet.ipynb> \\
        --cell-id <id> --to-index 42 [--apply]
    python scripts/notebook_tools/move_notebook_cell.py <carnet.ipynb> \\
        --from-index 2 --before-cell-id c45084ed [--apply]

``--to-index`` est exprime dans la liste APRES retrait de la cellule deplacee
; les indices negatifs comptent depuis la fin, ``-1`` signifiant a la fin.
``--before-heading`` designe la premiere cellule dont
la source commence par le motif donne ; ``--before-cell-id`` designe la cellule
par son identifiant.

Sortie : 0 = plan (dry-run) ou deplacement ecrit ; 1 = refus (cellule ou cible
introuvable, verification post-ecriture en echec) ; 2 = erreur d'invocation.
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Any, Optional

try:
    import nbformat
except ImportError as exc:  # pragma: no cover - dependance declaree du depot
    raise SystemExit(f"nbformat est requis pour deplacer une cellule : {exc}")


def cell_source(cell: Any) -> str:
    """Source d'une cellule en texte unique (liste de lignes ou chaine)."""
    src = cell.get("source", "")
    if isinstance(src, list):
        return "".join(src)
    return src or ""


def cell_ids(cells: list) -> list:
    """Identifiants des cellules, dans l'ordre."""
    return [cell.get("id", "") for cell in cells]


def find_index_by_heading(cells: list, heading: str) -> Optional[int]:
    """Premier indice dont la source commence par ``heading`` (None sinon)."""
    for index, cell in enumerate(cells):
        if cell_source(cell).lstrip().startswith(heading):
            return index
    return None


def find_index_by_cell_id(cells: list, wanted: str) -> Optional[int]:
    """Indice de la cellule portant l'identifiant ``wanted`` (None sinon)."""
    for index, cell in enumerate(cells):
        if cell.get("id") == wanted:
            return index
    return None


def detect_newline(path: Path) -> str:
    """Fin de ligne du fichier d'origine, pour ne pas le faire bouger."""
    data = path.read_bytes()
    return "\r\n" if b"\r\n" in data else "\n"


def resolve_target(
    cells: list,
    to_index: Optional[int],
    before_heading: Optional[str],
    before_cell_id: Optional[str],
) -> Optional[int]:
    """Indice d'insertion dans la liste (apres retrait), ou None si introuvable."""
    if before_heading is not None:
        return find_index_by_heading(cells, before_heading)
    if before_cell_id is not None:
        return find_index_by_cell_id(cells, before_cell_id)
    if to_index is None:
        return None
    if to_index < 0:
        return len(cells) + to_index + 1
    return to_index


def move_cell(
    path: Path,
    cell_id: Optional[str] = None,
    from_index: Optional[int] = None,
    to_index: Optional[int] = None,
    before_heading: Optional[str] = None,
    before_cell_id: Optional[str] = None,
    apply: bool = False,
) -> dict:
    """Deplace une cellule ; retourne le plan (et n'ecrit que si ``apply``)."""
    path = Path(path)
    if not path.is_file():
        return {"status": "refus", "raison": f"carnet introuvable : {path}"}

    newline = detect_newline(path)
    with path.open("r", encoding="utf-8") as handle:
        notebook = nbformat.read(handle, as_version=4)

    cells = notebook.cells
    if cell_id is not None:
        origin = find_index_by_cell_id(cells, cell_id)
        if origin is None:
            return {"status": "refus", "raison": f"cellule introuvable : id={cell_id}"}
    else:
        origin = from_index
        if origin is None or not (0 <= origin < len(cells)):
            return {
                "status": "refus",
                "raison": f"indice de depart hors bornes : {origin} (0..{len(cells) - 1})",
            }

    moved = cells[origin]
    if not moved.get("id"):
        return {
            "status": "refus",
            "raison": "cellule sans identifiant : deplacement refuse",
        }
    reduced = list(cells)
    reduced.pop(origin)

    target = resolve_target(reduced, to_index, before_heading, before_cell_id)
    if target is None:
        return {"status": "refus", "raison": "cible introuvable (indice ou titre)"}
    if target < 0 or target > len(reduced):
        return {
            "status": "refus",
            "raison": f"indice d'insertion hors bornes : {target} (0..{len(reduced)})",
        }

    plan = {
        "status": "plan",
        "carnet": str(path),
        "cellule": moved.get("id", ""),
        "type": moved.get("cell_type", ""),
        "de": origin,
        "vers": target,
        "source": cell_source(moved).split("\n")[0][:80],
        "ecrit": False,
    }
    if not apply:
        return plan

    reduced.insert(target, moved)
    notebook.cells = reduced

    original = path.read_bytes()
    try:
        with path.open("w", encoding="utf-8", newline=newline) as handle:
            nbformat.write(notebook, handle)

        # Verification post-ecriture (I4).
        with path.open("r", encoding="utf-8") as handle:
            reloaded = nbformat.read(handle, as_version=4)
        after = reloaded.cells
        problems = []
        if len(after) != len(cells):
            problems.append(f"nombre de cellules : {len(cells)} -> {len(after)}")
        if sorted(cell_ids(after)) != sorted(cell_ids(cells)):
            problems.append("multiset d'identifiants modifie")
        landed = find_index_by_cell_id(after, moved.get("id", ""))
        if landed != target:
            problems.append(f"cellule deplacee a l'indice {landed}, attendu {target}")
        elif cell_source(after[landed]) != cell_source(moved):
            problems.append("source de la cellule deplacee modifiee")
        if problems:
            path.write_bytes(original)
            return {
                "status": "refus",
                "raison": "verification post-ecriture : " + " ; ".join(problems),
            }
    except Exception:
        path.write_bytes(original)
        raise

    plan["status"] = "ecrit"
    plan["ecrit"] = True
    return plan


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=__doc__.split("\n", 1)[0],
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("carnet", type=Path, help="Chemin du carnet (.ipynb)")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--cell-id", help="Identifiant de la cellule a deplacer")
    source.add_argument("--from-index", type=int, help="Indice de la cellule a deplacer")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--to-index", type=int, help="Indice d'insertion apres retrait")
    target.add_argument(
        "--before-heading",
        help="Deplacer avant la premiere cellule dont la source commence par ce motif",
    )
    target.add_argument("--before-cell-id", help="Deplacer avant la cellule portant cet identifiant")
    parser.add_argument("--apply", action="store_true", help="Ecrire le deplacement (sans ce drapeau : dry-run)")
    return parser


def main(argv: Optional[list] = None) -> int:
    args = build_parser().parse_args(argv)
    result = move_cell(
        args.carnet,
        cell_id=args.cell_id,
        from_index=args.from_index,
        to_index=args.to_index,
        before_heading=args.before_heading,
        before_cell_id=args.before_cell_id,
        apply=args.apply,
    )
    if result["status"] == "refus":
        print(f"REFUS : {result['raison']}")
        return 1
    print(f"{'ECRIT' if result['ecrit'] else 'PLAN'} : {result['carnet']}")
    print(
        f"  cellule {result['cellule']} ({result['type']}) : "
        f"indice {result['de']} -> {result['vers']}"
    )
    print(f"  source : {result['source']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
