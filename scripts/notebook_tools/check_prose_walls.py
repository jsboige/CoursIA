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

Les comptes du constat sont emboites : tous ceux qui suivent la ligne
« au moins ``min_cells`` cellules » (defaut 15) portent sur **cette population**,
pas sur l'ensemble des carnets lus (le compte « un mur au moins » du constat,
297, n'est atteint que sur elle ; sur tous les carnets lus il vaut 299).

Les **trois criteres** d'un carnet complique sont :

  1. **deux murs de prose ou plus** : la ligne « trois criteres » du constat
     prolonge la ligne « 2 murs+ et 60 000 caracteres », elle ne repart pas
     d'un seul mur (avec un seul mur, le compte rejoue a 21 au lieu de 5) ;
  2. la premiere image situee a ``image_threshold`` (defaut 40 %) du carnet ou
     plus loin : le carnet est textuel avant sa premiere figure. La position se
     lit par **rang de cellule** (``--image-position cells``, defaut : rang de
     la cellule / nombre de cellules) ; ``--image-position chars`` la lit par
     cumul de caracteres ;
  3. un total de ``size_threshold`` (defaut 60000) caracteres ou plus.

Lecture seule, fichiers suivis par git seulement, ``--json``. ``--ref <commit>``
rejoue le census sur les blobs d'un commit, sans extraction de l'arbre : c'est
ainsi que le constat se compare a son commit de mesure. ``--self-test`` porte
les controles positifs/negatifs de l'acceptance (une cellule de 4001 caracteres
= un mur ; un enonce d'exercice, un carnet ``_en`` et un carnet de moins de
``min_cells`` cellules = non comptes) sans dependre d'un depot.

Usage
-----
    # Census du depot (fichiers suivis), sortie JSON
    python check_prose_walls.py --all --json

    # Census rejoue sur le commit du constat (blobs, sans extraction)
    python check_prose_walls.py --all --ref 51513d8d3d03 --json

    # Census d'un sous-arbre (pas de git requis)
    python check_prose_walls.py --root MyIA.AI.Notebooks/Sudoku --json

    # Auto-test (controles positifs/negatifs, aucun depot requis)
    python check_prose_walls.py --self-test

    # Delta d'une PR : base contre tete, carnets touches seulement
    python check_prose_walls.py --delta --json --base origin/main --head <tete>

Le mode ``--delta`` rend 1 quand la tete ajoute une inversion de strates (un titre
d'annexe ou d'approfondissement suivi d'un titre principal ; issue #31420, Epic
#31411), 0 sinon, 2 quand la mesure est impossible. Une inversion heritee de la
base n'est pas imputee a la PR.

Les deux gardes du registre CI l'enregistrent en **conseil non bloquant** : le
verdict est publie (le census est un inventaire, le delta de strates un signal a
relire, ni l'un ni l'autre une faute etablie de la PR), il ne rougit jamais une
PR.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

# ----------------------------------------------------------------------------
# Criteres de l'Epic #18703 (defauts = ceux du census de l'issue)
# ----------------------------------------------------------------------------
DEFAULT_MIN_WALL_CHARS = 4000   # « plus de 4000 caracteres »
DEFAULT_MIN_CELLS = 15          # « d'au moins 15 cellules »
DEFAULT_IMAGE_THRESHOLD = 0.40  # « premiere image a 40 % du carnet ou plus »
DEFAULT_SIZE_THRESHOLD = 60000  # « 60 000 caracteres ou plus »
THREE_CRITERIA_MIN_WALLS = 2    # « trois criteres » prolonge la ligne « 2 murs+ »
IMAGE_POSITIONS = ("cells", "chars")
DEFAULT_IMAGE_POSITION = "cells"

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
    strata_headings: list[dict] = field(default_factory=list)
    strata_inversions: list[dict] = field(default_factory=list)
    # Position de la premiere image, par base de mesure (cf IMAGE_POSITIONS) ;
    # dictionnaire vide = aucune image.
    first_image: dict[str, float] = field(default_factory=dict)

    @property
    def has_image(self) -> bool:
        return bool(self.first_image)

    def image_at(self, threshold: float, position: str) -> bool:
        """Vrai si la premiere image est a ``threshold`` du carnet ou plus loin."""
        return self.has_image and self.first_image[position] >= threshold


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


def first_image_position(cells: list[dict], sources: list[str]) -> dict[str, float]:
    """Position de la premiere image en fraction du carnet, dans les deux bases.

    ``cells`` : rang de la cellule porteuse / nombre de cellules ;
    ``chars`` : caracteres des cellules qui la precedent / total du carnet.
    Rend un dictionnaire vide quand le carnet n'a aucune image.
    """
    total = sum(len(s) for s in sources) or 1
    cumulative = 0
    for index, (cell, source) in enumerate(zip(cells, sources)):
        if _cell_has_image(cell):
            return {"cells": index / (len(cells) or 1), "chars": cumulative / total}
        cumulative += len(source)
    return {}


def measure_source(data: bytes | str, rel: Path, min_wall_chars: int) -> NotebookStats:
    """Mesure le contenu d'un carnet ; ``read=False`` s'il ne se decode pas."""
    stats = NotebookStats(path=rel.as_posix())
    try:
        text = data.decode("utf-8") if isinstance(data, bytes) else data
        nb = json.loads(text)
    except (UnicodeDecodeError, json.JSONDecodeError):
        return stats  # read=False : compte dans « suivis », pas dans « lus »
    cells = nb.get("cells", [])
    stats.read = True
    stats.n_cells = len(cells)
    stats.strata_headings = strata(cells)
    stats.strata_inversions = strata_inversions(stats.strata_headings)

    sources = [_cell_source(c) for c in cells]
    stats.total_chars = sum(len(s) for s in sources)

    for c, s in zip(cells, sources):
        if c.get("cell_type") == "markdown" and _is_wall(s, min_wall_chars):
            stats.walls += 1

    stats.first_image = first_image_position(cells, sources)
    return stats


def measure_notebook(nb_path: Path, rel: Path, min_wall_chars: int) -> NotebookStats:
    """Mesure un carnet; rend ses stats avec ``read=False`` si le fichier est illisible."""
    try:
        data = nb_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return NotebookStats(path=rel.as_posix())
    return measure_source(data, rel, min_wall_chars)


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


def measure_ref(root: Path, ref: str, min_wall_chars: int) -> list[NotebookStats]:
    """Mesure les carnets du perimetre tels qu'ils sont au commit ``ref``.

    Lit les blobs par ``git ls-tree`` + ``git cat-file --batch`` : aucun fichier
    de l'arbre de travail n'est lu ni ecrit. Leve ``subprocess.CalledProcessError``
    si ``ref`` ne se resout pas.
    """
    listing = _git(root, "ls-tree", "-r", "-z", ref).decode("utf-8")
    entries: list[tuple[str, str]] = []
    for record in listing.split("\0"):
        if not record:
            continue
        meta, path = record.split("\t", 1)
        _mode, kind, sha = meta.split()
        if kind == "blob" and path.endswith(".ipynb") and not _path_excluded(Path(path)):
            entries.append((path, sha))

    results: list[NotebookStats] = []
    proc = subprocess.Popen(["git", "cat-file", "--batch"], cwd=root,
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        for path, sha in entries:
            proc.stdin.write(f"{sha}\n".encode())
            proc.stdin.flush()
            header = proc.stdout.readline().decode().split()
            if len(header) != 3:  # « <sha> missing » : blob absent du depot
                results.append(NotebookStats(path=path))
                continue
            data = proc.stdout.read(int(header[2]))
            proc.stdout.read(1)  # saut de ligne final de chaque enregistrement
            results.append(measure_source(data, Path(path), min_wall_chars))
    finally:
        proc.stdin.close()
        proc.stdout.close()
        proc.wait()
    return results


def census(
    root: Path,
    *,
    tracked_only: bool,
    min_wall_chars: int,
    min_cells: int,
    image_threshold: float,
    size_threshold: int,
    image_position: str = DEFAULT_IMAGE_POSITION,
    ref: str | None = None,
) -> dict:
    """Tourne le census et assemble les comptes emboites du constat.

    ``ref`` : mesurer les blobs de ce commit plutot que l'arbre de travail.
    """
    if image_position not in IMAGE_POSITIONS:
        raise ValueError(f"image_position inconnue : {image_position!r}")
    if ref is not None:
        results = measure_ref(root, ref, min_wall_chars)
    else:
        results = [measure_notebook(abs_p, rel, min_wall_chars)
                   for abs_p, rel in collect_notebooks(root, tracked_only)]

    tracked = len(results)
    read = [s for s in results if s.read]
    # Les comptes qui suivent « au moins min_cells cellules » portent sur cette
    # population (lignes emboitees du constat), pas sur tous les carnets lus.
    population = [s for s in read if s.n_cells >= min_cells]
    one_wall = sum(1 for s in population if s.walls >= 1)
    two_walls = sum(1 for s in population if s.walls >= 2)
    two_walls_size = sum(1 for s in population
                         if s.walls >= 2 and s.total_chars >= size_threshold)
    first_image = sum(1 for s in population if s.image_at(image_threshold, image_position))
    first_image_size = sum(
        1 for s in population
        if s.image_at(image_threshold, image_position) and s.total_chars >= size_threshold
    )
    no_image = sum(1 for s in population if not s.has_image)
    # La liste ordonnée des « 2 murs+ et >= size_threshold » : c'est la liste
    # que le plan de fournées de la consolidation #18703 consomme.
    two_walls_size_list = sorted(
        s.path for s in population if s.walls >= 2 and s.total_chars >= size_threshold
    )
    three = [
        s.path for s in population
        if s.walls >= THREE_CRITERIA_MIN_WALLS
        and s.image_at(image_threshold, image_position)
        and s.total_chars >= size_threshold
    ]

    return {
        "criteria": {
            "min_wall_chars": min_wall_chars,
            "min_cells": min_cells,
            "image_threshold": image_threshold,
            "image_position": image_position,
            "size_threshold": size_threshold,
            "three_criteria_min_walls": THREE_CRITERIA_MIN_WALLS,
            "population": "min_cells",
        },
        "ref": ref,
        "tracked": tracked,
        "read": len(read),
        "min_cells": len(population),
        "one_wall": one_wall,
        "two_walls": two_walls,
        "two_walls_and_size": two_walls_size,
        "two_walls_and_size_notebooks": two_walls_size_list,
        "first_image_at_threshold": first_image,
        "first_image_at_threshold_and_size": first_image_size,
        "no_image": no_image,
        "three_criteria": len(three),
        "three_criteria_notebooks": sorted(three),
        "strata_marked_notebooks": sum(bool(s.strata_headings) for s in read),
        "strata_unmarked_notebooks": sum(not s.strata_headings for s in read),
        "strata_inverted_notebooks": sorted(s.path for s in read if s.strata_inversions),
        "strata_inversions": sum(len(s.strata_inversions) for s in read),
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


def _padded(cells: list[tuple[str, str]], n_cells: int = DEFAULT_MIN_CELLS) -> list[tuple[str, str]]:
    """Complete ``cells`` par des cellules courtes jusqu'a ``n_cells`` cellules.

    Les comptes du constat portent sur les carnets d'au moins ``min_cells``
    cellules : un controle d'une seule cellule serait hors population, et son
    verdict ne dirait rien du critere qu'il est cense tester.
    """
    return list(cells) + [("markdown", "suite")] * max(0, n_cells - len(cells))


def self_test() -> int:
    wall_text = "x" * (DEFAULT_MIN_WALL_CHARS + 1)  # 4001 caracteres
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        invalid_utf8 = root / "a-invalid-utf8.ipynb"
        invalid_utf8.write_bytes(b"\xff")
        invalid_json = root / "b-invalid-json.ipynb"
        invalid_json.write_text("{", encoding="utf-8")
        # Controle POSITIF : une cellule markdown de 4001 caracteres = un mur.
        _write_nb(root, "positive.ipynb", _padded([("markdown", wall_text)]))
        # Controle NEGATIF 1 : un enonce « ## Exercice 1 » de 4001 car. = pas de mur.
        _write_nb(root, "exercise.ipynb", _padded([("markdown", "## Exercice 1\n" + wall_text)]))
        # Controle NEGATIF 3 : le meme mur dans un carnet d'une seule cellule est
        # hors population (moins de min_cells cellules) : il ne compte pas.
        _write_nb(root, "short.ipynb", [("markdown", wall_text)])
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
        _write_nb(twin_root, "twin_en.ipynb", _padded([("markdown", wall_text)]))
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
        ("controle positif : 4001 car. = 1 mur, carnet court hors population",
         out["one_wall"] == 1,
         f"one_wall={out['one_wall']} (attendu 1 : positive.ipynb seul ; "
         f"short.ipynb a moins de {DEFAULT_MIN_CELLS} cellules)"),
        ("controle negatif : enonce d'exercice non compté",
         out["two_walls"] == 0,
         f"two_walls={out['two_walls']} (attendu 0)"),
        ("fichiers illisibles : read=false et poursuite du census",
         all(not stats.read for stats in unreadable)
         and out["tracked"] == 6 and out["read"] == 4 and out["min_cells"] == 3,
         f"unreadable={[stats.read for stats in unreadable]}, tracked={out['tracked']} "
         f"(attendu 6), read={out['read']} (attendu 4), min_cells={out['min_cells']} (attendu 3)"),
    ]
    ok = True
    for label, passed, detail in checks:
        ok = ok and passed
        print(f"[{'OK' if passed else 'ECHEC'}] {label} -- {detail}")
    print(f"self-test : {'VERT' if ok else 'ROUGE'}")
    return 0 if ok else 1


def strata(cells: list[dict]) -> list[dict]:
    """Repère les titres explicites, sans inférer la difficulté du contenu."""
    headings = []
    pattern = re.compile(r"^\s{0,3}(#{1,6})\s+(.+?)\s*#*\s*$")
    section_stack: list[tuple[int, str]] = []
    for index, cell in enumerate(cells):
        if cell.get("cell_type") != "markdown":
            continue
        fenced = False
        for line in _cell_source(cell).splitlines():
            if re.match(r"^\s*(```|~~~)", line):
                fenced = not fenced
                continue
            match = pattern.match(line) if not fenced else None
            if not match:
                continue
            level = len(match.group(1))
            while section_stack and section_stack[-1][0] >= level:
                section_stack.pop()
            title = match.group(2)
            if re.search(r"\bannex(?:e|es)\b", title, re.IGNORECASE):
                kind = "annexe"
            elif re.search(r"\bapprofondissement\w*\b", title, re.IGNORECASE):
                kind = "approfondissement"
            elif re.search(r"\b(introduction|r[eé]sultat\w*)\b", title, re.IGNORECASE):
                kind = "principal"
            else:
                kind = "other"
            parent_is_late = any(kind in {"annexe", "approfondissement"}
                                 for _, kind in section_stack)
            section_stack.append((level, kind))
            if kind == "other" or (kind == "principal" and parent_is_late):
                continue
            headings.append({"title": title, "kind": kind, "cell": index,
                             "position": index / max(len(cells), 1)})
    return headings


def strata_inversions(headings: list[dict]) -> list[dict]:
    """Signale une strate explicitement tardive suivie d'une strate principale."""
    ranks = {"principal": 0, "approfondissement": 1, "annexe": 2}
    return [{"before": a["title"], "after": b["title"]}
            for i, a in enumerate(headings) for b in headings[i + 1:]
            if ranks[a["kind"]] > ranks[b["kind"]]]


def _git(root: Path, *args: str) -> bytes:
    """Lit Git sans interprétation par un shell."""
    return subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=root, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def _revision_stats(root: Path, ref: str, path: str, present: bool,
                    min_wall_chars: int,
                    image_position: str = DEFAULT_IMAGE_POSITION) -> dict | None:
    """Mesure un blob existant ; une absence attestée reste distincte d'une erreur."""
    if not present:
        return None
    nb = json.loads(_git(root, "show", f"{ref}:{path}"))
    cells = nb["cells"]
    sources = [_cell_source(c) for c in cells]
    image = first_image_position(cells, sources).get(image_position)
    headings = strata(cells)
    return {"walls": sum(_is_wall(s, min_wall_chars) for c, s in zip(cells, sources)
                         if c.get("cell_type") == "markdown"),
            "first_image_frac": image, "strata": headings,
            "inversions": strata_inversions(headings)}


def delta(root: Path, base: str, head: str, min_wall_chars: int,
          image_position: str = DEFAULT_IMAGE_POSITION) -> dict:
    """Compare les blobs du diff, y compris les ajouts et suppressions."""
    merge_base = _git(root, "merge-base", base, head).decode().strip()
    raw = _git(root, "diff", "--name-status", "--no-renames", "-z",
               merge_base, head, "--", "*.ipynb").decode("utf-8").split("\0")
    results = []
    for status, path in zip(raw[0::2], raw[1::2]):
        if not path:
            continue
        before = _revision_stats(root, merge_base, path, status != "A", min_wall_chars,
                                 image_position)
        after = _revision_stats(root, head, path, status != "D", min_wall_chars,
                                image_position)
        movements = []
        if before is not None and after is not None:
            remaining = list(after["strata"])
            for old in before["strata"]:
                match = next((h for h in remaining if h["title"] == old["title"]
                              and h["kind"] == old["kind"]), None)
                if match is not None:
                    remaining.remove(match)
                    movements.append({"title": old["title"], "kind": old["kind"],
                                      "before": old["position"], "after": match["position"]})
        change = None
        if before is not None and after is not None:
            old_image, new_image = before["first_image_frac"], after["first_image_frac"]
            change = {"walls": after["walls"] - before["walls"],
                      "first_image": (new_image - old_image
                                      if old_image is not None and new_image is not None
                                      else None),
                      "inversions": len(after["inversions"]) - len(before["inversions"])}
        def inversion_counts(stats: dict | None) -> Counter:
            if stats is None:
                return Counter()
            return Counter((item["before"], item["after"]) for item in stats["inversions"])

        added_inversions = inversion_counts(after) - inversion_counts(before)
        regressions = ["strata_order"] if added_inversions else []
        results.append({"path": path, "status": status, "before": before,
                        "after": after, "change": change, "movements": movements,
                        "regressions": regressions,
                        "added_inversions": [{"before": a, "after": b, "count": n}
                                             for (a, b), n in added_inversions.items()]})
    return {"base": merge_base, "head": head,
            "strata_regression": any(item["regressions"] for item in results),
            "notebooks": results}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true", help="census du depot (fichiers suivis)")
    mode.add_argument("--root", type=Path, default=None, help="census d'un sous-arbre (sans git)")
    mode.add_argument("--self-test", action="store_true", help="controles positifs/negatifs")
    mode.add_argument("--delta", action="store_true", help="compare les carnets touches")
    ap.add_argument("--base", default=os.environ.get("FAST_LANE_BASE", "origin/main"))
    ap.add_argument("--head", default=os.environ.get("FAST_LANE_HEAD_SHA", "HEAD"))
    ap.add_argument("--json", action="store_true", help="sortie JSON")
    ap.add_argument("--min-wall-chars", type=int, default=DEFAULT_MIN_WALL_CHARS)
    ap.add_argument("--min-cells", type=int, default=DEFAULT_MIN_CELLS)
    ap.add_argument("--image-threshold", type=float, default=DEFAULT_IMAGE_THRESHOLD)
    ap.add_argument("--size-threshold", type=int, default=DEFAULT_SIZE_THRESHOLD)
    ap.add_argument("--image-position", choices=IMAGE_POSITIONS, default=DEFAULT_IMAGE_POSITION,
                    help="base de la position de la 1re image : rang de cellule (defaut) "
                         "ou cumul de caracteres")
    ap.add_argument("--ref", default=None,
                    help="rejouer le census sur les blobs de ce commit (sans extraction)")
    args = ap.parse_args(argv)

    if args.ref is not None and (args.root is not None or args.self_test or args.delta):
        print("--ref ne se combine qu'avec le census du depot (--all ou sans mode)",
              file=sys.stderr)
        return 2
    if args.self_test:
        return self_test()
    if args.delta:
        try:
            out = delta(_REPO_ROOT, args.base, args.head, args.min_wall_chars,
                        args.image_position)
        except (subprocess.CalledProcessError, OSError, ValueError, KeyError, TypeError) as exc:
            print(f"delta non mesuré : {exc}", file=sys.stderr)
            return 2
        print(json.dumps(out, ensure_ascii=False, indent=2))
        return 1 if out["strata_regression"] else 0

    if args.root is not None:
        root = args.root
        tracked_only = False
    else:
        root = _REPO_ROOT
        tracked_only = True

    try:
        out = census(
            root,
            tracked_only=tracked_only,
            min_wall_chars=args.min_wall_chars,
            min_cells=args.min_cells,
            image_threshold=args.image_threshold,
            size_threshold=args.size_threshold,
            image_position=args.image_position,
            ref=args.ref,
        )
    except (subprocess.CalledProcessError, OSError) as exc:
        print(f"census non mesuré : {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        crit = out["criteria"]
        print(
            f"carnets suivis {out['tracked']} · lus {out['read']} · "
            f"≥{crit['min_cells']} cellules {out['min_cells']} "
            f"(population des comptes suivants)\n"
            f"1 mur au moins {out['one_wall']} · 2 murs+ {out['two_walls']} · "
            f"2 murs+ et {crit['size_threshold']} car. {out['two_walls_and_size']}\n"
            f"1re image ≥{int(crit['image_threshold']*100)}% ({crit['image_position']}) "
            f"{out['first_image_at_threshold']} · et {crit['size_threshold']} car. "
            f"{out['first_image_at_threshold_and_size']} · sans image {out['no_image']}\n"
            f"3 criteres reunis ({crit['three_criteria_min_walls']} murs+) "
            f"{out['three_criteria']}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
