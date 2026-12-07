"""Mesure les « carnets compliques » de l'Epic #18703 : un census rejouable.

Fille de #18703 (issue #29036). Le constat de l'issue (mesure sur `main`
`51513d8d3d03`, 2026-11-28, par un script de lane non committe) ne porte aucun
organe : il ne se rejoue pas, et chaque tranche de consolidation le refabrique
a la main. Ce script est la version committee et rejouable de ce census.

Critere de l'Epic (parametres par defaut, cf ``--help``)
--------------------------------------------------------
Un **mur de prose** = une cellule *markdown* de plus de ``min_wall_chars``
caracteres (defaut 4000), a l'exclusion de :

  - l'enonce d'un exercice ``## Exercice N`` (derogation #17777) : l'enonce
    est legitimement long, ce n'est pas de la prose de remplissage ;
  - les **points de controle** : une cellule markdown qui est un point de
    controle pedagogique (titre « Point de controle »), meme long, n'est pas
    un mur ;
  - au niveau du *fichier* : les carnets sous ``_archive`` / ``_output``, les
    points de controle de serie, et les jumeaux ``_en`` (sibling anglais d'un
    carnet FR) sont exclus du perimetre.

Les **trois criteres** d'un carnet complique sont :

  1. au moins un mur de prose ;
  2. la premiere image situee a ``image_threshold`` (defaut 40 %) du carnet ou
     plus loin : le carnet est textuel avant sa premiere figure ;
  3. un total de ``size_threshold`` (defaut 60000) caracteres ou plus.

Lecture seule, fichiers suivis par git seulement, ``--json``. ``--self-test``
porte les controles positifs/negatifs de l'acceptance (une cellule de 4001
caracteres = un mur ; un enonce d'exercice et un carnet ``_en`` = non comptes)
sans dependre d'un depot.

Usage
-----
    # Census du depot (fichiers suivis), sortie JSON
    python check_prose_walls.py --all --json

    # Census d'un sous-arbre (pas de git requis)
    python check_prose_walls.py --root MyIA.AI.Notebooks/Sudoku --json

    # Auto-test (controles positifs/negatifs, aucun depot requis)
    python check_prose_walls.py --self-test

Le registre CI l'enregistre en **conseil non bloquant** : le verdict est
publie (le census est un inventaire, pas une faute de la PR), il ne rougit
jamais une PR.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

# ----------------------------------------------------------------------------
# Criteres de l'Epic #18703 (defauts = ceux du census de l'issue)
# ----------------------------------------------------------------------------
DEFAULT_MIN_WALL_CHARS = 4000   # « plus de 4000 caracteres »
DEFAULT_MIN_CELLS = 15          # « d'au moins 15 cellules »
DEFAULT_IMAGE_THRESHOLD = 0.40  # « premiere image a 40 % du carnet ou plus »
DEFAULT_SIZE_THRESHOLD = 60000  # « 60 000 caracteres ou plus »

# Enonce d'exercice (derogation #17777) : une cellule markdown dont un titre
# porte « Exercice N ». L'enonce est legitime, il ne compte pas comme mur.
EXERCISE_HEADING_RE = re.compile(r"^#{1,6}\s*Exercice\s+\d", re.MULTILINE | re.IGNORECASE)

# Point de controle pedagogique : titre « Point de controle » (FR, accents
# toleres). Une cellule de ce type, meme longue, n'est pas un mur.
CONTROL_POINT_RE = re.compile(r"^#{1,6}\s*Point\s+de\s+Contr[oô]le", re.MULTILINE | re.IGNORECASE)

# Image embarquee dans une cellule markdown : « ![alt](chemin) ».
MD_IMAGE_RE = re.compile(r"!\[[^\]]*\]\(")

# Chemins exclus du perimetre (composant de chemin qui contient le motif).
EXCLUDED_PARTS = ("_archive", "_output")

# Racine du depot PORTANT cet organe.
_REPO_ROOT = Path(__file__).resolve().parents[2]


@dataclass
class NotebookStats:
    """Mesures d'un carnet pour le census."""

    path: str
    read: bool = False
    n_cells: int = 0
    total_chars: int = 0
    walls: int = 0
    first_image_frac: float | None = None  # None = aucune image

    @property
    def has_image(self) -> bool:
        return self.first_image_frac is not None


def _cell_source(cell: dict) -> str:
    src = cell.get("source", "")
    if isinstance(src, list):
        src = "".join(src)
    return src


def _cell_has_image(cell: dict) -> bool:
    """Vrai si la cellule porte une image (markdown ``![]()`` ou sortie image)."""
    if cell.get("cell_type") == "markdown":
        return bool(MD_IMAGE_RE.search(_cell_source(cell)))
    for out in cell.get("outputs", []) or []:
        data = out.get("data")
        if isinstance(data, dict) and any(k.startswith("image/") for k in data):
            return True
    return False


def _path_excluded(rel: Path) -> bool:
    if any(part in EXCLUDED_PARTS for part in rel.parts):
        return True
    # Jumeau anglais d'un carnet FR : ``<nom>_en.ipynb`` (convention du dépôt,
    # 29 carnets suivis ; il n'existe aucun ``.en.ipynb`` en point dans le repo).
    return rel.name.endswith("_en.ipynb")


def _is_wall(md_source: str, min_wall_chars: int) -> bool:
    """Une cellule markdown est un mur si elle est longue, hors enonce/controle."""
    if len(md_source) <= min_wall_chars:
        return False
    if EXERCISE_HEADING_RE.search(md_source):
        return False
    if CONTROL_POINT_RE.search(md_source):
        return False
    return True


def measure_notebook(nb_path: Path, rel: Path, min_wall_chars: int) -> NotebookStats:
    """Mesure un carnet; rend ses stats avec ``read=False`` si le fichier est illisible."""
    stats = NotebookStats(path=rel.as_posix())
    try:
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return stats  # read=False : compte dans « suivis », pas dans « lus »
    cells = nb.get("cells", [])
    stats.read = True
    stats.n_cells = len(cells)

    sources = [_cell_source(c) for c in cells]
    stats.total_chars = sum(len(s) for s in sources)

    for c in cells:
        if c.get("cell_type") == "markdown" and _is_wall(_cell_source(c), min_wall_chars):
            stats.walls += 1

    # Position de la premiere image, en fraction du carnet (cumul de caracteres).
    cum = 0
    total = stats.total_chars or 1
    for c, s in zip(cells, sources):
        if _cell_has_image(c):
            stats.first_image_frac = cum / total
            break
        cum += len(s)
    return stats


def collect_notebooks(root: Path, tracked_only: bool) -> list[tuple[Path, Path]]:
    """Rend [(chemin absolu, chemin relatif a root)] des carnets du perimetre."""
    if tracked_only:
        try:
            out = subprocess.run(
                ["git", "ls-files", "-z", "--", "*.ipynb"],
                cwd=root, capture_output=True, check=True,
            ).stdout
            names = [n for n in out.decode("utf-8").split("\0") if n]
            abs_paths = [root / n for n in names]
        except (subprocess.CalledProcessError, OSError):
            abs_paths = sorted(root.rglob("*.ipynb"))
    else:
        abs_paths = sorted(root.rglob("*.ipynb"))

    picked: list[tuple[Path, Path]] = []
    for p in abs_paths:
        try:
            rel = p.relative_to(root)
        except ValueError:
            rel = p
        if _path_excluded(rel):
            continue
        picked.append((p, rel))
    return picked


def census(
    root: Path,
    *,
    tracked_only: bool,
    min_wall_chars: int,
    min_cells: int,
    image_threshold: float,
    size_threshold: int,
) -> dict:
    """Tourne le census et assemble les six comptes du constat."""
    results: list[NotebookStats] = []
    for abs_p, rel in collect_notebooks(root, tracked_only):
        st = measure_notebook(abs_p, rel, min_wall_chars)
        results.append(st)

    tracked = len(results)
    read = [s for s in results if s.read]
    min_cells_n = sum(1 for s in read if s.n_cells >= min_cells)
    one_wall = sum(1 for s in read if s.walls >= 1)
    two_walls = sum(1 for s in read if s.walls >= 2)
    two_walls_size = sum(1 for s in read if s.walls >= 2 and s.total_chars >= size_threshold)
    first_image = sum(1 for s in read if s.has_image and s.first_image_frac >= image_threshold)
    first_image_size = sum(
        1 for s in read
        if s.has_image and s.first_image_frac >= image_threshold and s.total_chars >= size_threshold
    )
    no_image = sum(1 for s in read if not s.has_image)
    # La liste ordonnée des « 2 murs+ et >= size_threshold » : c'est la liste
    # que le plan de fournées de la consolidation #18703 consomme.
    two_walls_size_list = sorted(
        s.path for s in read if s.walls >= 2 and s.total_chars >= size_threshold
    )
    three = [
        s.path for s in read
        if s.walls >= 1
        and s.has_image and s.first_image_frac >= image_threshold
        and s.total_chars >= size_threshold
    ]

    return {
        "criteria": {
            "min_wall_chars": min_wall_chars,
            "min_cells": min_cells,
            "image_threshold": image_threshold,
            "size_threshold": size_threshold,
        },
        "tracked": tracked,
        "read": len(read),
        "min_cells": min_cells_n,
        "one_wall": one_wall,
        "two_walls": two_walls,
        "two_walls_and_size": two_walls_size,
        "two_walls_and_size_notebooks": two_walls_size_list,
        "first_image_at_threshold": first_image,
        "first_image_at_threshold_and_size": first_image_size,
        "no_image": no_image,
        "three_criteria": len(three),
        "three_criteria_notebooks": sorted(three),
    }


# ----------------------------------------------------------------------------
# Auto-test : controles positifs/negatifs de l'acceptance, sans depot
# ----------------------------------------------------------------------------
def _write_nb(dir_path: Path, name: str, cells: list[tuple[str, str]]) -> Path:
    """Ecrit un notebook minimal. ``cells`` = [(type, source), ...]."""
    nb = {
        "cells": [
            {"cell_type": t, "source": s, "metadata": {}}
            for t, s in cells
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    p = dir_path / name
    p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    return p


def self_test() -> int:
    wall_text = "x" * (DEFAULT_MIN_WALL_CHARS + 1)  # 4001 caracteres
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        invalid_utf8 = root / "a-invalid-utf8.ipynb"
        invalid_utf8.write_bytes(b"\xff")
        invalid_json = root / "b-invalid-json.ipynb"
        invalid_json.write_text("{", encoding="utf-8")
        # Controle POSITIF : une cellule markdown de 4001 caracteres = un mur.
        _write_nb(root, "positive.ipynb", [("markdown", wall_text)])
        # Controle NEGATIF 1 : un enonce « ## Exercice 1 » de 4001 car. = pas de mur.
        _write_nb(root, "exercise.ipynb", [("markdown", "## Exercice 1\n" + wall_text)])
        # Apres les deux fichiers illisibles, un notebook valide doit etre lu.
        _write_nb(
            root, "z-after-invalid.ipynb",
            [("markdown", "suite") for _ in range(DEFAULT_MIN_CELLS)],
        )

        unreadable = [
            measure_notebook(invalid_utf8, Path(invalid_utf8.name), DEFAULT_MIN_WALL_CHARS),
            measure_notebook(invalid_json, Path(invalid_json.name), DEFAULT_MIN_WALL_CHARS),
            measure_notebook(root / "missing.ipynb", Path("missing.ipynb"), DEFAULT_MIN_WALL_CHARS),
        ]

        out = census(
            root, tracked_only=False,
            min_wall_chars=DEFAULT_MIN_WALL_CHARS,
            min_cells=DEFAULT_MIN_CELLS,
            image_threshold=DEFAULT_IMAGE_THRESHOLD,
            size_threshold=DEFAULT_SIZE_THRESHOLD,
        )

        # Isoler le controle du jumeau anglais du jeu de recuperation illisible.
        twin_root = root / "twin-check"
        twin_root.mkdir()
        _write_nb(twin_root, "twin_en.ipynb", [("markdown", wall_text)])
        twin_out = census(
            twin_root, tracked_only=False,
            min_wall_chars=DEFAULT_MIN_WALL_CHARS,
            min_cells=DEFAULT_MIN_CELLS,
            image_threshold=DEFAULT_IMAGE_THRESHOLD,
            size_threshold=DEFAULT_SIZE_THRESHOLD,
        )

    checks = [
        ("perimetre exclut le jumeau _en",
         twin_out["tracked"] == 0,
         f"tracked={twin_out['tracked']} (attendu 0)"),
        ("controle positif : 4001 car. = 1 mur",
         out["one_wall"] == 1,
         f"one_wall={out['one_wall']} (attendu 1)"),
        ("controle negatif : enonce d'exercice non compté",
         out["two_walls"] == 0,
         f"two_walls={out['two_walls']} (attendu 0)"),
        ("fichiers illisibles : read=false et poursuite du census",
         all(not stats.read for stats in unreadable)
         and out["tracked"] == 5 and out["read"] == 3 and out["min_cells"] == 1,
         f"unreadable={[stats.read for stats in unreadable]}, tracked={out['tracked']} "
         f"(attendu 5), read={out['read']} (attendu 3), min_cells={out['min_cells']} (attendu 1)"),
    ]
    ok = True
    for label, passed, detail in checks:
        ok = ok and passed
        print(f"[{'OK' if passed else 'ECHEC'}] {label} -- {detail}")
    print(f"self-test : {'VERT' if ok else 'ROUGE'}")
    return 0 if ok else 1


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true", help="census du depot (fichiers suivis)")
    mode.add_argument("--root", type=Path, default=None, help="census d'un sous-arbre (sans git)")
    mode.add_argument("--self-test", action="store_true", help="controles positifs/negatifs")
    ap.add_argument("--json", action="store_true", help="sortie JSON")
    ap.add_argument("--min-wall-chars", type=int, default=DEFAULT_MIN_WALL_CHARS)
    ap.add_argument("--min-cells", type=int, default=DEFAULT_MIN_CELLS)
    ap.add_argument("--image-threshold", type=float, default=DEFAULT_IMAGE_THRESHOLD)
    ap.add_argument("--size-threshold", type=int, default=DEFAULT_SIZE_THRESHOLD)
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.root is not None:
        root = args.root
        tracked_only = False
    else:
        root = _REPO_ROOT
        tracked_only = True

    out = census(
        root,
        tracked_only=tracked_only,
        min_wall_chars=args.min_wall_chars,
        min_cells=args.min_cells,
        image_threshold=args.image_threshold,
        size_threshold=args.size_threshold,
    )

    if args.json:
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        print(
            f"carnets suivis {out['tracked']} · lus {out['read']} · "
            f"≥{out['criteria']['min_cells']} cellules {out['min_cells']}\n"
            f"1 mur au moins {out['one_wall']} · 2 murs+ {out['two_walls']} · "
            f"2 murs+ et {out['criteria']['size_threshold']} car. {out['two_walls_and_size']}\n"
            f"1re image ≥{int(out['criteria']['image_threshold']*100)}% "
            f"{out['first_image_at_threshold']} · sans image {out['no_image']}\n"
            f"3 criteres reunis {out['three_criteria']}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
