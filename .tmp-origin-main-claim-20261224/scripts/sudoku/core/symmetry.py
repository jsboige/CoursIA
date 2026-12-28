#!/usr/bin/env python3
"""Distribution du corpus de puzzles : classes de symetrie et doublons exacts.

L'organe `corpus.py` (de la meme famille) mesure ce qu'une grille **est** :
validite, unicite, effort de recherche, irredundance des indices. Il ne dit
rien de ce qu'un corpus **contient** : deux corpus de meme taille peuvent
porter les memes grilles, des grilles qui ne sont que des rotations les unes
des autres, ou des grilles symetriques que le generateur produit par-hasard
beaucoup plus souvent qu'il ne devrait.

Ce module rend ces trois proprietes **mesurables** :

- les **classes d'equivalence** sous le groupe des **huit symetries du
  carre** (les quatre rotations et les quatre symetries axiales) : deux
  grilles sont dans la meme classe quand l'une est une image de l'autre par
  l'une de ces huit transformations ;
- les **doublons exacts** : deux grilles qui sont le meme tableau, a
  l'identique ;
- la part de grilles **invariantes** par une symetrie non triviale (orbite de
  taille < 8) -- c'est la mesure du **biais du generateur** : une grille
  symetrique a une chance sur 8 d'en etre une, un generateur qui en produit
  une sur quatre est biaise.

**Organe, pas second mesureur.** La lecture des grilles, leur validite, leur
unicite et leur nombre d'indices viennent de `corpus.py` : ce module ne
reimplement ni la lecture ni le denombrement, il ajoute la partition en
classes d'equivalence et le comptage des doublons, et il **reutilise**
`corpus.load_corpus` et `corpus.audit_puzzle`.

Le groupe des huit symetries est **fini et clos** : la composition de deux
symetries du carre est encore une symetrie du carre. La classe d'equivalence
est donc bien une relation d'equivalence, et la forme canonique (la plus
petite des huit images, lue ligne par ligne) identifie la classe sans avoir a
enumerer les paires -- l'algorithme est lineaire en le nombre de grilles.

Point d'entree :

    python scripts/sudoku/core/symmetry.py           # tableau de synthese
    python scripts/sudoku/core/symmetry.py --json    # sortie machine
"""

from __future__ import annotations

import json
import statistics
import sys
from pathlib import Path
from typing import Any, Iterable, Sequence

import numpy as np

try:  # import comme membre du paquet `scripts.sudoku.core`
    from .corpus import audit_puzzle, load_corpus
except ImportError:  # import par chemin de fichier (tests) : la chaine
    # `core/__init__.py` force-importe torch, on la contourne comme le font
    # deja `scripts/sudoku/tests/test_core_corpus.py` et `test_core_solvers.py`.
    from corpus import audit_puzzle, load_corpus  # type: ignore[no-redef]

#: Repertoire du corpus, derive de l'emplacement du module (racine du depot).
PUZZLE_DIR: Path = (
    Path(__file__).resolve().parents[3] / "MyIA.AI.Notebooks" / "Sudoku" / "Puzzles"
)

#: Cote de la grille (9 cases de large).
SIDE = 9

#: Les six corpus de la serie : les trois heredites et les trois generes.
#: `corpus.CORPUS_FILES` ne porte que les trois heredites (il date d'avant la
#: generation certifiee) ; la liste des six est reprise ici, completee par
#: les trois paliers de `generate_certified_corpus.py`.
CORPUS_FILES: tuple[str, ...] = (
    "Sudoku_Easy51.txt",
    "Sudoku_hardest.txt",
    "Sudoku_top95.txt",
    "Sudoku_gen_facile.txt",
    "Sudoku_gen_moyen.txt",
    "Sudoku_gen_difficile.txt",
)


def _permutations(side: int = SIDE) -> dict[str, np.ndarray]:
    """Construit les huit permutations du carre (une par symetrie).

    Chaque permutation `p` verifie `image.flat[i] = source.flat[p[i]]` : la
    case `i` de l'image est prise dans la case `p[i]` de la source. Les huit
    transformations sont celles du groupe dihedrique D4.

    Args:
        side: cote de la grille.

    Returns:
        Un dictionnaire `{nom: permutation}` sur les 81 cases.
    """
    last = side - 1
    # (ligne, colonne) -> (ligne, colonne) de la case d'origine.
    maps: dict[str, Any] = {
        "identity": lambda r, c: (r, c),
        "rot90": lambda r, c: (c, last - r),
        "rot180": lambda r, c: (last - r, last - c),
        "rot270": lambda r, c: (last - c, r),
        "flip_columns": lambda r, c: (r, last - c),
        "flip_rows": lambda r, c: (last - r, c),
        "transpose": lambda r, c: (c, r),
        "antitranspose": lambda r, c: (last - c, last - r),
    }
    perms: dict[str, np.ndarray] = {}
    for name, mapping in maps.items():
        perm = np.empty(side * side, dtype=np.int64)
        for index in range(side * side):
            r, c = divmod(index, side)
            tr, tc = mapping(r, c)
            perm[index] = tr * side + tc
        perms[name] = perm
    return perms


#: Les huit symetries du carre, nommees.
SYMMETRIES: tuple[str, ...] = tuple(_permutations().keys())

#: Les permutations associees (calculees une fois).
PERMUTATIONS: dict[str, np.ndarray] = _permutations()


# ---------------------------------------------------------------------------
# Symetries d'une grille
# ---------------------------------------------------------------------------

def apply_symmetry(
    puzzle: Sequence[int] | np.ndarray, symmetry: str
) -> np.ndarray:
    """Applique une symetrie du carre a une grille.

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.
        symmetry: nom de la symetrie (une cle de `SYMMETRIES`).

    Returns:
        La grille image, sous forme de tableau numpy d'entiers.

    Raises:
        KeyError: si la symetrie demandee n'existe pas.
    """
    if symmetry not in PERMUTATIONS:
        raise KeyError(
            f"symetrie inconnue : {symmetry!r} (connues : {', '.join(SYMMETRIES)})"
        )
    source = np.asarray(puzzle, dtype=np.int64).reshape(SIDE * SIDE)
    return source[PERMUTATIONS[symmetry]].reshape(SIDE, SIDE)


def symmetry_images(
    puzzle: Sequence[int] | np.ndarray,
) -> dict[str, np.ndarray]:
    """Les huit images d'une grille par les huit symetries du carre.

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.

    Returns:
        Un dictionnaire `{nom de symetrie: grille image}`.
    """
    return {name: apply_symmetry(puzzle, name) for name in SYMMETRIES}


def encode(puzzle: Sequence[int] | np.ndarray) -> str:
    """Encode une grille en chaine de 81 caracteres ('0' pour une case vide).

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.

    Returns:
        La chaine des 81 caracteres, lue ligne par ligne.
    """
    return "".join(str(int(value)) for value in np.asarray(puzzle).reshape(SIDE * SIDE))


def canonical_form(puzzle: Sequence[int] | np.ndarray) -> str:
    """Forme canonique d'une grille : la plus petite de ses huit images.

    Deux grilles sont dans la meme classe d'equivalence **si et seulement si**
    leurs formes canoniques sont egales : la classe est donc identifiee par
    une chaine, sans enumerer les paires de grilles.

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.

    Returns:
        La forme canonique (81 caracteres).
    """
    return min(encode(image) for image in symmetry_images(puzzle).values())


def orbit_size(puzzle: Sequence[int] | np.ndarray) -> int:
    """Taille de l'orbite d'une grille sous les huit symetries.

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.

    Returns:
        Le nombre d'images **distinctes** (entre 1 et 8). Une taille < 8
        signifie que la grille est invariante par une symetrie non triviale.
    """
    return len({encode(image) for image in symmetry_images(puzzle).values()})


def invariant_symmetries(
    puzzle: Sequence[int] | np.ndarray,
) -> list[str]:
    """Les symetries non triviales qui laissent la grille inchangee.

    Args:
        puzzle: tableau de 81 entiers, 0 pour une case vide.

    Returns:
        La liste des noms de symetries (hors `identity`) qui fixent la grille.
    """
    grid = np.asarray(puzzle, dtype=np.int64).reshape(SIDE, SIDE)
    return [
        name
        for name in SYMMETRIES
        if name != "identity" and np.array_equal(apply_symmetry(grid, name), grid)
    ]


# ---------------------------------------------------------------------------
# Classes d'equivalence et doublons
# ---------------------------------------------------------------------------

def equivalence_classes(
    puzzles: Sequence[Sequence[int] | np.ndarray],
) -> dict[str, list[int]]:
    """Partitionne des grilles en classes d'equivalence sous D4.

    Args:
        puzzles: la liste des grilles.

    Returns:
        Un dictionnaire `{forme canonique: indices des grilles de la classe}`.
    """
    classes: dict[str, list[int]] = {}
    for index, puzzle in enumerate(puzzles):
        classes.setdefault(canonical_form(puzzle), []).append(index)
    return classes


def duplicate_pairs(
    puzzles: Sequence[Sequence[int] | np.ndarray],
) -> list[list[int]]:
    """Les paires de grilles **identiques** (numéros de ligne, 1-based).

    Args:
        puzzles: la liste des grilles.

    Returns:
        La liste des paires `[i, j]` de grilles identiques, `i < j`, les
        numeros etant ceux des **lignes du fichier de corpus**.
    """
    seen: dict[str, int] = {}
    pairs: list[list[int]] = []
    for index, puzzle in enumerate(puzzles):
        key = encode(puzzle)
        if key in seen:
            pairs.append([seen[key] + 1, index + 1])
        else:
            seen[key] = index
    return pairs


def count_exact_duplicates(
    puzzles: Sequence[Sequence[int] | np.ndarray],
) -> tuple[int, int]:
    """Compte les doublons exacts d'un ensemble de grilles.

    Un doublon exact est une grille **identique** a une autre grille (meme
    tableau, meme place). C'est plus fort que l'equivalence par symetrie :
    deux rotations d'une meme grille sont dans la meme classe mais ne sont
    pas des doublons exacts.

    Args:
        puzzles: la liste des grilles.

    Returns:
        Le couple `(nombre de doublons, nombre de grilles distinctes)`. Le
        nombre de doublons vaut `len(puzzles) - len(distinctes)`.
    """
    distinct = len({encode(puzzle) for puzzle in puzzles})
    return len(puzzles) - distinct, distinct


# ---------------------------------------------------------------------------
# Audit d'un corpus
# ---------------------------------------------------------------------------

def audit_distribution(path: Path | str) -> dict[str, Any]:
    """Mesure la distribution d'un corpus : indices, classes, doublons.

    Args:
        path: chemin du fichier de corpus.

    Returns:
        Un dictionnaire de mesures : nombre de grilles, nombre d'indices
        (minimum, mediane, maximum), nombre de classes d'equivalence, taille
        de la plus grande classe, doublons exacts, part de grilles a solution
        unique, et nombre de grilles invariantes par une symetrie non
        triviale.
    """
    source = Path(path)
    puzzles = load_corpus(source)
    records = [audit_puzzle(puzzle) for puzzle in puzzles]
    clues = [record["clues"] for record in records]
    classes = equivalence_classes(puzzles)
    duplicates, distinct = count_exact_duplicates(puzzles)
    sizes = sorted(classes.values(), key=len, reverse=True)
    anomalies: list[str] = []
    if duplicates:
        anomalies.append(f"{duplicates} doublon(s) exact(s)")
    if any(not record["valid"] for record in records):
        anomalies.append("grille(s) invalide(s)")
    if any(record["solutions"] != 1 for record in records):
        anomalies.append("grille(s) sans solution unique")
    return {
        "file": source.name,
        "count": len(puzzles),
        "min_clues": min(clues, default=0),
        "median_clues": float(statistics.median(clues)) if clues else 0.0,
        "max_clues": max(clues, default=0),
        "classes": len(classes),
        "largest_class": len(sizes[0]) if sizes else 0,
        "largest_class_members": [index + 1 for index in sizes[0]] if sizes else [],
        "exact_duplicates": duplicates,
        "duplicate_pairs": duplicate_pairs(puzzles),
        "distinct_grids": distinct,
        "unique_solutions": sum(1 for r in records if r["solutions"] == 1),
        "not_unique": sum(1 for r in records if r["solutions"] != 1),
        "symmetric": sum(1 for puzzle in puzzles if orbit_size(puzzle) < len(SYMMETRIES)),
        "anomalies": anomalies,
        "orbit_sizes": [orbit_size(puzzle) for puzzle in puzzles],
    }


def audit_distributions(
    directory: Path | str = PUZZLE_DIR,
) -> dict[str, dict[str, Any]]:
    """Mesure la distribution des six corpus de la serie.

    Args:
        directory: repertoire contenant les fichiers de corpus.

    Returns:
        Un dictionnaire `{nom de fichier: mesures}`, dans l'ordre de
        `CORPUS_FILES`.
    """
    root = Path(directory)
    return {name: audit_distribution(root / name) for name in CORPUS_FILES}


def format_summary(audits: dict[str, dict[str, Any]]) -> str:
    """Met en forme le tableau de synthese d'une distribution.

    Args:
        audits: sortie de `audit_distributions`.

    Returns:
        Un tableau texte, une ligne par corpus.
    """
    header = (
        f"{'corpus':<24}{'n':>5}{'indices min/med/max':>24}{'classes':>9}"
        f"{'max classe':>12}{'doublons':>10}{'uniques':>10}{'symetriques':>13}"
    )
    lines = [header, "-" * len(header)]
    for name, audit in audits.items():
        clues = (
            f"{audit['min_clues']}/{audit['median_clues']:.1f}/{audit['max_clues']}"
        )
        unique_pct = 100 * audit["unique_solutions"] // max(audit["count"], 1)
        lines.append(
            f"{audit['file']:<24}{audit['count']:>5}{clues:>24}{audit['classes']:>9}"
            f"{audit['largest_class']:>12}{audit['exact_duplicates']:>10}"
            f"{unique_pct:>9} %{audit['symmetric']:>13}"
        )
    return "\n".join(lines)


def main(argv: Iterable[str] | None = None) -> int:
    """Point d'entree : audite les six corpus et affiche la synthese.

    Args:
        argv: arguments de la ligne de commande (`--json` pour une sortie
            machine).

    Returns:
        0 si la mesure se termine, 1 si un corpus porte une anomalie
        (doublons exacts, grille non unique ou grille invalide).
    """
    args = list(sys.argv[1:] if argv is None else argv)
    audits = audit_distributions()
    if "--json" in args:
        printable = {
            name: {key: value for key, value in audit.items() if key != "orbit_sizes"}
            for name, audit in audits.items()
        }
        print(json.dumps(printable, indent=2, ensure_ascii=False))
    else:
        print(format_summary(audits))
    broken = any(audit["anomalies"] for audit in audits.values())
    if broken and "--strict" in args:
        # `--strict` transforme la mesure en controle : le code de sortie
        # vaut alors 1 des qu'un corpus porte une anomalie. Sans ce drapeau,
        # la mesure **reussie** vaut 0 : l'organe mesure, il ne gate pas.
        for name, audit in audits.items():
            if audit["anomalies"]:
                print(f"{audit['file']} : {' ; '.join(audit['anomalies'])}")
        return 1
    return 0


if __name__ == "__main__":  # pragma: no cover - point d'entree CLI
    raise SystemExit(main())
