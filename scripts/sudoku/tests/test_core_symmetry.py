#!/usr/bin/env python3
"""Tests pour scripts/sudoku/core/symmetry.py — la distribution du corpus de
puzzles de la serie Sudoku (classes de symetrie, doublons exacts).

Couvre :
- le **groupe des huit symetries** du carre : il est clos, et les huit
  images d'une grille asymetrique sont distinctes ;
- la **forme canonique** : elle identifie la classe, et deux grilles
  distinctes ne peuvent pas partager la meme classe ;
- la **classe d'equivalence** : les huit images d'une grille connue
  tombent dans **une seule** classe, deux grilles distinctes en **deux** ;
- les **doublons exacts** : comptes, et distincts des equivalences par
  symetrie (une rotation n'est pas un doublon) ;
- l'**orbite reduite** : une grille construite symetrique a une orbite de
  taille < 8, c'est la mesure du biais d'un generateur ;
- l'**audit reel** : les six corpus du depot sont mesures, et le doublon
  constate dans `Easy51` est **fige** (une correction du corpus le ferait
  echouer).

Import direct par chemin (sys.path.insert sur core/) pour contourner le
core/__init__.py qui force-importe torch : ces tests restent numpy-only et
hermetiques.
"""

import importlib.util
import json
import sys
from pathlib import Path

import numpy as np
import pytest

HERE = Path(__file__).resolve().parent
CORE_DIR = HERE.parent / "core"
sys.path.insert(0, str(CORE_DIR))


def _load_core(name: str):
    """Charge `scripts/sudoku/core/<name>.py` par chemin de fichier.

    Le nom nu ne suffit pas dans la suite complete : des que `scripts/` est sur
    `sys.path` — les tests de `scripts/tests/` l'y mettent pour leur paquet
    `scripts/symmetry/` — `import symmetry` resout ce **paquet**-la, et
    `sys.modules` conserve la premiere resolution pour tout le processus. Le
    fichier seul passait, la suite entiere levait « module 'symmetry' has no
    attribute 'PUZZLE_DIR' » a la collecte. Le chargement par chemin ne depend
    ni de `sys.path` ni de l'ordre de collecte.
    """
    path = CORE_DIR / (name + ".py")
    spec = importlib.util.spec_from_file_location("_sudoku_core_" + name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


symmetry = _load_core("symmetry")

np = pytest.importorskip("numpy")

#: Repertoire des corpus : il est derivé par l'organe lui-meme (source unique).
PUZZLE_DIR = symmetry.PUZZLE_DIR


# --------------------------------------------------------------------------
# Grilles de reference
# --------------------------------------------------------------------------

#: Grille complete resolue (solution canonique de reference) : elle n'a
#: aucune symetrie non triviale, son orbite vaut donc 8.
SOLVED = np.array(
    [
        5, 3, 4, 6, 7, 8, 9, 1, 2,
        6, 7, 2, 1, 9, 5, 3, 4, 8,
        1, 9, 8, 3, 4, 2, 5, 6, 7,
        8, 5, 9, 7, 6, 1, 4, 2, 3,
        4, 2, 6, 8, 5, 3, 7, 9, 1,
        7, 1, 3, 9, 2, 4, 8, 5, 6,
        9, 6, 1, 5, 3, 7, 2, 8, 4,
        2, 8, 7, 4, 1, 9, 6, 3, 5,
        3, 4, 5, 2, 8, 6, 1, 7, 9,
    ],
    dtype=np.int64,
)

#: Grille d'indices de reference, asymetrique (premieres lignes du corpus
#: `Easy51`), connue pour ne posseder aucune symetrie non triviale.
PUZZLE = np.array(
    [int(c) for c in "000900002050123400030000160908000000070000090000000205091000050007439020400007000"],
    dtype=np.int64,
)


def _rot90_invariant(seed: np.ndarray) -> np.ndarray:
    """Construit une grille invariante par la rotation d'un quart de tour.

    Sous la rotation d'un quart de tour, les 81 cases se repartissent en 20
    orbites de 4 cases et la case centrale (fixe). On attribue un chiffre a
    chaque orbite : la grille obtenue est **fixee** par la rotation d'un
    quart de tour, son orbite sous les huit symetries est donc de taille
    inferieure a 8.

    Args:
        seed: grille de depart (ses valeurs fournissent les chiffres).

    Returns:
        La grille symetrique.
    """
    base = seed.reshape(9, 9)
    grid = np.zeros((9, 9), dtype=np.int64)
    filled = np.zeros((9, 9), dtype=bool)
    for r in range(9):
        for c in range(9):
            if filled[r, c]:
                continue
            digit = int(base[r, c])
            if digit == 0:
                digit = 1 + (r + c) % 9
            for rr, cc in ((r, c), (c, 8 - r), (8 - r, 8 - c), (8 - c, r)):
                grid[rr, cc] = digit
                filled[rr, cc] = True
    return grid.reshape(-1)


# --------------------------------------------------------------------------
# Le groupe des huit symetries
# --------------------------------------------------------------------------

def test_le_groupe_comporte_huit_symetries():
    assert len(symmetry.SYMMETRIES) == 8
    assert set(symmetry.SYMMETRIES) == {
        "identity",
        "rot90",
        "rot180",
        "rot270",
        "flip_columns",
        "flip_rows",
        "transpose",
        "antitranspose",
    }


def test_le_groupe_est_clos():
    """La composition de deux symetries est encore une symetrie du carre."""
    for first in symmetry.SYMMETRIES:
        for second in symmetry.SYMMETRIES:
            composed = symmetry.apply_symmetry(
                symmetry.apply_symmetry(PUZZLE, first), second
            )
            images = symmetry.symmetry_images(PUZZLE)
            assert any(
                np.array_equal(composed, image) for image in images.values()
            ), f"{first} puis {second} sort du groupe"


def test_les_huit_images_d_une_grille_asymetrique_sont_distinctes():
    images = symmetry.symmetry_images(PUZZLE)
    encodings = {symmetry.encode(image) for image in images.values()}
    assert len(encodings) == 8
    assert symmetry.orbit_size(PUZZLE) == 8


def test_une_symetrie_non_triviale_ne_laisse_pas_la_grille_inchangee():
    assert symmetry.invariant_symmetries(PUZZLE) == []


# --------------------------------------------------------------------------
# Forme canonique et classes d'equivalence
# --------------------------------------------------------------------------

def test_les_huit_images_tombent_dans_une_seule_classe():
    """Critere d'acceptation : les huit images par symetrie sont UNE classe."""
    images = symmetry.symmetry_images(PUZZLE)
    classes = symmetry.equivalence_classes(list(images.values()))
    assert len(classes) == 1
    (members,) = classes.values()
    assert len(members) == 8


def test_deux_grilles_distinctes_sont_deux_classes():
    """Critere d'acceptation : deux grilles distinctes, deux classes."""
    other = SOLVED.copy()
    classes = symmetry.equivalence_classes([PUZZLE, other])
    assert len(classes) == 2
    assert symmetry.canonical_form(PUZZLE) != symmetry.canonical_form(other)


def test_la_forme_canonique_ne_depend_pas_de_l_image_de_depart():
    rotated = symmetry.apply_symmetry(PUZZLE, "rot90")
    assert symmetry.canonical_form(rotated) == symmetry.canonical_form(PUZZLE)


def test_une_orbite_reduite_signale_une_grille_symetrique():
    grid = _rot90_invariant(PUZZLE)
    assert symmetry.orbit_size(grid) < 8
    assert symmetry.invariant_symmetries(grid)


# --------------------------------------------------------------------------
# Doublons exacts
# --------------------------------------------------------------------------

def test_les_doublons_exacts_sont_comptes():
    duplicates, distinct = symmetry.count_exact_duplicates(
        [PUZZLE, PUZZLE.copy(), SOLVED]
    )
    assert duplicates == 1
    assert distinct == 2


def test_une_rotation_n_est_pas_un_doublon_exact():
    """Une rotation est dans la meme classe, mais n'est pas un doublon."""
    rotated = symmetry.apply_symmetry(PUZZLE, "rot90")
    duplicates, distinct = symmetry.count_exact_duplicates([PUZZLE, rotated])
    assert duplicates == 0
    assert distinct == 2
    assert symmetry.canonical_form(rotated) == symmetry.canonical_form(PUZZLE)


def test_les_paires_de_doublons_sont_nommees():
    pairs = symmetry.duplicate_pairs([PUZZLE, PUZZLE.copy(), SOLVED])
    assert pairs == [[1, 2]]


# --------------------------------------------------------------------------
# Audit d'un corpus
# --------------------------------------------------------------------------

def test_audit_d_un_corpus_temporaire(tmp_path):
    source = tmp_path / "corpus.txt"
    lines = [
        "".join(str(int(v)) for v in PUZZLE),
        "".join(str(int(v)) for v in PUZZLE),  # doublon exact
        "".join(str(int(v)) for v in SOLVED),
    ]
    source.write_text("\n".join(lines) + "\n", encoding="utf-8")
    audit = symmetry.audit_distribution(source)
    assert audit["count"] == 3
    assert audit["exact_duplicates"] == 1
    assert audit["duplicate_pairs"] == [[1, 2]]
    assert audit["distinct_grids"] == 2
    assert audit["classes"] == 2
    assert audit["largest_class"] == 2
    assert audit["min_clues"] == int((PUZZLE != 0).sum())
    assert audit["max_clues"] == 81
    assert audit["anomalies"]


def test_audit_des_six_corpus_du_depot():
    """Les six corpus sont mesures, et le doublon d'`Easy51` est fige."""
    audits = symmetry.audit_distributions(PUZZLE_DIR)
    assert len(audits) == 6
    for name, audit in audits.items():
        assert audit["count"] > 0, name
        assert audit["min_clues"] <= audit["median_clues"] <= audit["max_clues"]
        assert audit["unique_solutions"] == audit["count"], name
        assert audit["not_unique"] == 0, name
    # Easy51 : 51 lignes, 50 grilles distinctes, un doublon exact (lignes
    # 10 et 42). Les cinq autres corpus sont sans doublon.
    easy = audits["Sudoku_Easy51.txt"]
    assert easy["count"] == 51
    assert easy["exact_duplicates"] == 1
    assert easy["duplicate_pairs"] == [[10, 42]]
    assert easy["distinct_grids"] == 50
    for name in (
        "Sudoku_hardest.txt",
        "Sudoku_top95.txt",
        "Sudoku_gen_facile.txt",
        "Sudoku_gen_moyen.txt",
        "Sudoku_gen_difficile.txt",
    ):
        assert audits[name]["exact_duplicates"] == 0, name
        assert audits[name]["classes"] == audits[name]["count"], name


def test_les_organes_ressortent_six_entrees_en_json(capsys):
    """Critere d'acceptation : six entrees en JSON, hors reseau, rc=0."""
    rc = symmetry.main(["--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert len(payload) == 6
    for audit in payload.values():
        assert {"file", "count", "min_clues", "median_clues", "max_clues"} <= set(audit)


def test_le_mode_strict_signale_le_doublon(capsys):
    assert symmetry.main(["--strict"]) == 1
    assert "doublon" in capsys.readouterr().out
