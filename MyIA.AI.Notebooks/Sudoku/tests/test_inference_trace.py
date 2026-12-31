"""Tests for Sudoku/scripts/inference_trace.py (#26242 volet 3).

Couvre les criteres d'acceptation du volet 3 :

  1. Format de trace verifiable : chaque etape (placement / elimination) est
     controlee independamment contre l'oracle exact ``dlx_certificates`` --
     la solution unique du puzzle.
  2. Couverture mesuree par strate sur le corpus certifie #26426, recherche
     desactivee : les grilles resolues ET non resolues sont conservees
     (temoins de la frontiere de l'inference pure).
  3. Temoin negatif (regle organ-first) : une etape qui elimine un candidat
     present dans la solution unique est rejetee par la verification, et
     nommee avec sa raison.
  4. Frontiere « sans gomme » : le solveur instrumente ne fait AUCUNE
     recherche -- une grille non resolue par inference pure est marquee
     ``stalled``, jamais completee par un essai/retour arriere.

Pas d'erreur volontaire (regle C.1) : les controles negatifs construisent des
etapes *fausses* a partir d'une trace *bonne*, jamais du code qui leve.
"""
from __future__ import annotations

import copy
import hashlib
import itertools
import json
import os
import random
import re
import subprocess
import sys
from collections import deque
from pathlib import Path

import pytest

# Le module vit dans Sudoku/scripts/ ; l'oracle a la racine Sudoku/.
_SUDOKU = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(_SUDOKU))
sys.path.insert(0, str(_SUDOKU / "scripts"))

from dlx_certificates import solve_certificate  # noqa: E402
from inference_trace import (  # noqa: E402
    _RECTANGLES,
    _peers,
    InferenceSolver,
    Step,
    Trace,
    init_candidates,
    measure_coverage,
    parse_grid,
    verify_trace,
)
from path_profile import support  # noqa: E402
from trace_document import (  # noqa: E402
    COVERAGE_FORMAT,
    COVERAGE_VERSION,
    FORMAT,
    STATUS_SOLVED,
    STATUS_STALLED,
    VERSION,
    candidates_from_snapshot,
    coverage_entry,
    coverage_report,
    from_document,
    main as trace_document_main,
    render_coverage,
    to_document,
    verify_document,
)

PUZZLES = _SUDOKU / "Puzzles"


def _load(name: str, n: int | None = None) -> list[str]:
    out = []
    for line in (PUZZLES / name).read_text().splitlines():
        line = line.strip()
        if len(line) >= 81:
            out.append(line[:81])
            if n and len(out) >= n:
                break
    return out


# Grille facile connue : resolue par inference pure seule.
EASY = _load("Sudoku_gen_facile.txt", 1)[0]


def _solution(puzzle: str) -> list[int]:
    cert = solve_certificate(puzzle, find_all=True, limit=2)
    assert cert is not None and cert.solutions_found == 1
    sol = [0] * 81
    for ci, v in cert.placements:
        sol[ci] = v + 1
    return sol


# ---------------------------------------------------------------------------
# 1. Format de trace : structure et etat resultat
# ---------------------------------------------------------------------------


def test_parse_grid_roundtrip():
    grid = parse_grid(EASY)
    assert len(grid) == 9 and all(len(row) == 9 for row in grid)
    # la valeur d'indice 0 de la grille facile est 0 (case vide)
    assert grid[0][0] == 0
    assert grid[0][1] == 8


def test_trace_steps_have_verifiable_shape():
    solver = InferenceSolver(EASY)
    trace = solver.solve()
    assert trace.steps, "une grille facile produit des etapes"
    for k, step in enumerate(trace.steps):
        assert step.index == k
        assert step.rule in InferenceSolver.RULE_ORDER
        assert step.premises
        assert len(step.grid_after) == 81
        # une etape agit : placement ou elimination
        assert step.placements or step.eliminations


def test_easy_grid_solved_by_pure_inference():
    solver = InferenceSolver(EASY)
    trace = solver.solve()
    assert trace.solved and not trace.stalled


# ---------------------------------------------------------------------------
# 2. Verification contre l'oracle : toute trace valide est acceptee
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("name", [
    "Sudoku_gen_facile.txt",
    "Sudoku_gen_moyen.txt",
    "Sudoku_gen_difficile.txt",
])
def test_every_produced_trace_is_oracle_accepted(name):
    for p in _load(name):
        trace = InferenceSolver(p).solve()
        verdict = verify_trace(trace)
        assert verdict.accepted, (
            f"{name}: etape(s) invalide(s) : "
            + "; ".join(v.reason for v in verdict.step_verdicts if not v.ok)
        )


# ---------------------------------------------------------------------------
# 3. Temoin negatif : une elimination fausse est rejetee et nommee
# ---------------------------------------------------------------------------


def _unsolved_by_inference() -> InferenceSolver:
    # Grille a solution unique, encore bloquee apres les 33 regles.
    puzzle = "1....7.9..3..2...8..96..5....53..9...1..8...26....4...3......1..4......7..7...3.."
    solver = InferenceSolver(puzzle)
    assert solver.solve().stalled, "choisir un nouveau temoin si la frontiere progresse"
    return solver


def test_negative_witness_bad_elimination_rejected():
    solver = _unsolved_by_inference()
    trace = solver.solve()
    sol = _solution(trace.puzzle)
    # case encore vide : on elimine le BON candidat (invalide)
    target = next((r, c) for r in range(9) for c in range(9)
                  if solver.grid[r][c] == 0)
    r, c = target
    good = sol[r * 9 + c]
    trace.steps.append(Step(len(trace.steps), "naked_pair", "etape fabriquee",
                            eliminations=[(r, c, good)], grid_after=trace.puzzle))
    verdict = verify_trace(trace)
    assert not verdict.accepted
    assert verdict.n_bad == 1
    bad = next(v for v in verdict.step_verdicts if not v.ok)
    assert "solution" in bad.reason and str(good) in bad.reason


def test_negative_witness_bad_placement_rejected():
    solver = _unsolved_by_inference()
    trace = solver.solve()
    sol = _solution(trace.puzzle)
    r, c = next((r, c) for r in range(9) for c in range(9)
                if solver.grid[r][c] == 0)
    good = sol[r * 9 + c]
    wrong = (good % 9) + 1  # une autre valeur
    trace.steps.append(Step(len(trace.steps), "naked_single", "etape fabriquee",
                            placements=[(r, c, wrong)], grid_after=trace.puzzle))
    verdict = verify_trace(trace)
    assert not verdict.accepted
    assert any("contredit la solution" in v.reason
               for v in verdict.step_verdicts if not v.ok)


# ---------------------------------------------------------------------------
# 4. Frontiere « sans gomme » : pas de recherche, stalled conserve
# ---------------------------------------------------------------------------


def test_no_backtracking_unsolved_is_stalled():
    solver = _unsolved_by_inference()
    trace = solver.solve()
    # non resolue par inference pure : marquee stalled, grille incomplete
    assert trace.stalled and not trace.solved
    # la grille reste incomplete (aucune recherche n'a comble les cases)
    assert "0" in trace.steps[-1].grid_after if trace.steps else True


def test_coverage_rows_keep_solved_and_unsolved():
    # Figer la frontiere historique des 29 regles : la nouvelle regle resout
    # maintenant toutes les grilles moyennes, sans invalider ce temoin.
    historical_rules = tuple(rule for rule in InferenceSolver.RULE_ORDER
                             if rule not in {"xor_coloring", "aic", "als_xz",
                                             "sue_de_coq"})
    rows = measure_coverage(_load("Sudoku_gen_moyen.txt"), rules=historical_rules)
    assert len(rows) == 10
    # temoins des deux classes conserves
    solved = [r for r in rows if r.solved_by_inference]
    unsolved = [r for r in rows if not r.solved_by_inference]
    assert solved and unsolved, "la frontiere doit produire les deux classes"
    # toutes les traces sont valides, resolues ou non
    assert all(r.trace_accepted for r in rows)


def test_coverage_by_stratum_is_measured():
    """La frontiere de l'inference pure decroit avec la difficulte (mesure)."""
    easy = measure_coverage(_load("Sudoku_gen_facile.txt"))
    hard = measure_coverage(_load("Sudoku_gen_difficile.txt"))
    easy_rate = sum(r.solved_by_inference for r in easy) / len(easy)
    hard_rate = sum(r.solved_by_inference for r in hard) / len(hard)
    assert easy_rate == 1.0, "facile : entierement resolu par inference pure"
    assert hard_rate < easy_rate, "la couverture chute sur le corpus difficile"


# ---------------------------------------------------------------------------
# 5. Lot 2 (#27533) : tuples nus/caches d'ordre 2 a 4 + candidats verrouilles
#
# Les motifs sont sculptes sur une grille vide a candidats pleins (les tests
# visent la logique du chercheur, independamment de l'ordre de resolution) ;
# la garde oracle sur le corpus reel est le test d'integration du lot.
# ---------------------------------------------------------------------------


def _blank_solver() -> InferenceSolver:
    """Solveur sur grille vide a candidats pleins, pour sculpter des motifs."""
    solver = InferenceSolver(EASY)
    solver.grid = [[0] * 9 for _ in range(9)]
    solver.cands = [[set(range(1, 10)) for _ in range(9)] for _ in range(9)]
    return solver


def test_naked_triple_eliminates_union_from_other_cells():
    solver = _blank_solver()
    solver.cands[0][0] = {1, 2, 3}
    solver.cands[0][1] = {1, 2}
    solver.cands[0][2] = {2, 3}
    solver.cands[0][4] = {1, 9}
    step = solver._naked_triple()
    assert step is not None and step.rule == "naked_triple"
    assert (0, 4, 1) in step.eliminations
    assert (0, 4, 9) not in step.eliminations
    assert 9 in solver.cands[0][4], "9 hors du tuple reste candidat"


def test_naked_triple_silent_when_union_exceeds_n():
    solver = _blank_solver()
    solver.cands[0][0] = {1, 2, 3}
    solver.cands[0][1] = {1, 2}
    solver.cands[0][2] = {3, 4}  # union {1,2,3,4} : ordre 4, pas 3
    assert solver._naked_triple() is None


def test_naked_tuple_ignores_single_candidate_cells():
    """Invariant d'ordre documente : dans la boucle, ``naked_single`` passe
    toujours avant les tuples (RULE_ORDER + reprise au sommet), donc aucune
    case a candidat unique ne devrait exister au scan. Ce test negatif prouve
    que la correction ne DEPEND pas de cet ordre : appelee hors ordre, la
    regle exclut structurellement les cases a candidat unique (filtre
    ``2 <= len(cands) <= n``) et ne les touche pas."""
    solver = _blank_solver()
    solver.cands[0][0] = {5}  # candidat unique en attente (single non joue)
    solver.cands[0][1] = {1, 2, 3}
    solver.cands[0][2] = {1, 2}
    solver.cands[0][3] = {2, 3}
    solver.cands[0][4] = {1, 9}
    step = solver._naked_triple()
    # le tuple {(0,1),(0,2),(0,3)} est trouve malgre la case a candidat unique
    assert step is not None and step.rule == "naked_triple"
    assert (0, 4, 1) in step.eliminations
    # la case a candidat unique n'est ni membre ni cible : son candidat survit
    assert solver.cands[0][0] == {5}
    assert all((0, 0, v) not in step.eliminations for v in range(1, 10))


def test_naked_quad_eliminates_union_from_other_cells():
    solver = _blank_solver()
    solver.cands[0][0] = {1, 2, 3, 4}
    solver.cands[0][1] = {1, 2}
    solver.cands[0][2] = {3, 4}
    solver.cands[0][3] = {2, 3}
    solver.cands[0][5] = {4, 9}
    step = solver._naked_quad()
    assert step is not None and step.rule == "naked_quad"
    assert (0, 5, 4) in step.eliminations
    assert (0, 5, 9) not in step.eliminations


def test_hidden_pair_confines_two_digits_to_two_cells():
    solver = _blank_solver()
    # dans la ligne 0, les valeurs 7 et 8 ne peuvent aller qu'en (0,0)/(0,1)
    for c in range(9):
        for v in (7, 8):
            solver.cands[0][c].discard(v)
    solver.cands[0][0] |= {7, 8}
    solver.cands[0][1] |= {7, 8}
    step = solver._hidden_pair()
    assert step is not None and step.rule == "hidden_pair"
    # tout autre candidat des deux cases est elimine
    assert solver.cands[0][0] == {7, 8}
    assert solver.cands[0][1] == {7, 8}


def test_hidden_pair_silent_when_digits_escape_the_two_cells():
    solver = _blank_solver()
    for c in range(9):
        for v in (7, 8):
            solver.cands[0][c].discard(v)
    solver.cands[0][0] |= {7, 8}
    solver.cands[0][1] |= {7}
    solver.cands[0][2] |= {8}  # union de 3 cases : pas une paire cachee
    assert solver._hidden_pair() is None
    assert 8 in solver.cands[0][2], "aucune elimination ne doit survenir"


def test_hidden_triple_removes_outsider_candidates():
    solver = _blank_solver()
    for c in range(9):
        for v in (7, 8, 9):
            solver.cands[0][c].discard(v)
    solver.cands[0][0] |= {7}
    solver.cands[0][1] |= {8}
    solver.cands[0][2] |= {7, 8, 9}
    step = solver._hidden_triple()
    assert step is not None and step.rule == "hidden_triple"
    assert solver.cands[0][0] == {7}
    assert solver.cands[0][1] == {8}
    assert solver.cands[0][2] == {7, 8, 9}


def test_hidden_quad_removes_outsider_candidates():
    solver = _blank_solver()
    for c in range(9):
        for v in (6, 7, 8, 9):
            solver.cands[0][c].discard(v)
    solver.cands[0][0] |= {6, 7}
    solver.cands[0][1] |= {8}
    solver.cands[0][2] |= {6, 9}
    solver.cands[0][3] |= {7, 8, 9}
    step = solver._hidden_quad()
    assert step is not None and step.rule == "hidden_quad"
    assert solver.cands[0][0] == {6, 7}
    assert solver.cands[0][1] == {8}
    assert solver.cands[0][2] == {6, 9}
    assert solver.cands[0][3] == {7, 8, 9}


def test_locked_claiming_removes_value_from_rest_of_block():
    solver = _blank_solver()
    # valeur 5 de la colonne 0 confinee au bloc (0,0)
    for r in range(9):
        solver.cands[r][0].discard(5)
    solver.cands[0][0] |= {5}
    solver.cands[1][0] |= {5}
    step = solver._locked_claiming()
    assert step is not None and step.rule == "locked_claiming"
    for (r, c) in [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)]:
        assert (r, c, 5) in step.eliminations, f"5 doit partir de ({r},{c})"
    assert 5 not in solver.cands[2][2]
    assert 5 in solver.cands[0][0] and 5 in solver.cands[1][0]


def test_locked_claiming_silent_when_spans_two_blocks():
    solver = _blank_solver()
    # valeur 5 de la ligne 0 presente dans deux blocs differents
    for c in range(9):
        solver.cands[0][c].discard(5)
    solver.cands[0][0] |= {5}
    solver.cands[0][4] |= {5}
    assert solver._locked_claiming() is None
    assert 5 in solver.cands[2][2], "aucune elimination ne doit survenir"


# ---------------------------------------------------------------------------
# X-Wing (#30443) : les deux orientations de base
# ---------------------------------------------------------------------------


def test_x_wing_base_columns_eliminates_from_cover_rows():
    """Un X-Wing peut se former sur la base colonnes.

    v=6 : colonnes 1 et 4 n'ont de position qu'aux lignes 0 et 5 (les memes) ;
    les lignes 0 et 5 portent en outre une position hors couverture, donc
    elles ne peuvent pas etre une base LIGNE (trois positions chacune).
    Seule la base colonnes peut tirer, et elle elimine le 6 des lignes de
    couverture hors colonnes de base.
    """
    solver = _blank_solver()
    _keep_only(solver, 6, [(0, 1), (5, 1),
                           (0, 4), (5, 4),
                           (0, 8), (5, 8)])
    step = solver._x_wing()
    assert step is not None and step.rule == "x_wing"
    assert step.premises == "valeur 6 : colonnes 1,4 partagent lignes [0, 5]"
    assert sorted(step.eliminations) == [(0, 8, 6), (5, 8, 6)]


def test_x_wing_row_base_still_plays_first_with_its_original_text():
    """Temoin negatif de la generalisation : la base lignes est inchangee.

    Le meme motif existe dans les deux orientations (lignes 0,5 sur les
    colonnes 1,4 et colonnes 7,8 sur les lignes 2,6) ; la base lignes est
    jouee d'abord, avec le texte et l'elimination de la version precedente.
    """
    solver = _blank_solver()
    _keep_only(solver, 7, [(0, 1), (0, 4),
                           (5, 1), (5, 4),
                           (3, 1), (3, 4), (3, 7),
                           (2, 3),
                           (2, 7), (6, 7),
                           (2, 8), (6, 8)])
    step = solver._x_wing()
    assert step is not None and step.rule == "x_wing"
    assert step.premises == "valeur 7 : lignes 0,5 partagent colonnes [1, 4]"
    assert (3, 1, 7) in step.eliminations
    assert (3, 4, 7) in step.eliminations
    assert 7 in solver.cands[2][3], "le motif de l'autre orientation reste intact"


def test_x_wing_silent_when_no_orientation_forms_a_pattern():
    """Temoin negatif : trois positions par ligne et par colonne, aucune paire."""
    solver = _blank_solver()
    _keep_only(solver, 8, [(0, 1), (0, 4), (0, 7),
                           (5, 1), (5, 4), (5, 7),
                           (8, 1), (8, 4), (8, 7)])
    assert solver._x_wing() is None
    assert 8 in solver.cands[0][1], "aucune elimination ne doit survenir"


# ---------------------------------------------------------------------------
# Lot 3 (#27533) : fish d'ordre 3 et 4 -- swordfish, jellyfish
# ---------------------------------------------------------------------------


def _keep_only(solver: InferenceSolver, v: int, cells: list[tuple[int, int]]):
    """Sculpte le motif : v n'est candidat QUE dans ``cells``."""
    for r in range(9):
        for c in range(9):
            solver.cands[r][c].discard(v)
    for (r, c) in cells:
        solver.cands[r][c].add(v)


def test_swordfish_eliminates_from_cover_columns():
    solver = _blank_solver()
    # v=5 : base lignes {0,3,6}, positions confinees aux colonnes {1,4,7} ;
    # les cibles (une par ligne hors base, 1 position -> jamais base) portent
    # le candidat que le fish doit eliminer.
    _keep_only(solver, 5, [(0, 1), (0, 4),
                           (3, 4), (3, 7),
                           (6, 1), (6, 7)])
    for (r, c) in [(1, 1), (2, 1), (5, 7), (8, 4)]:
        solver.cands[r][c].add(5)
    step = solver._swordfish()
    assert step is not None and step.rule == "swordfish"
    for (r, c) in [(1, 1), (2, 1), (5, 7), (8, 4)]:
        assert (r, c, 5) in step.eliminations, f"5 doit partir de ({r},{c})"
    # les 6 positions de base survivent
    for (r, c) in [(0, 1), (0, 4), (3, 4), (3, 7), (6, 1), (6, 7)]:
        assert 5 in solver.cands[r][c]


def test_swordfish_silent_when_cover_spans_four_columns():
    solver = _blank_solver()
    # couverture de 4 colonnes {1,4,7,8} : pas un fish d'ordre 3
    _keep_only(solver, 5, [(0, 1), (0, 4),
                           (3, 4), (3, 7),
                           (6, 1), (6, 8)])
    solver.cands[1][1].add(5)  # cible potentielle : ne doit pas etre touchee
    assert solver._swordfish() is None
    assert 5 in solver.cands[1][1], "aucune elimination ne doit survenir"


def test_swordfish_base_columns_orientation():
    solver = _blank_solver()
    # v=6 : base colonnes {0,3,6} confinee aux lignes {2,5,8} ; la ligne 2
    # porte en outre (2,1),(2,2) hors couverture -> 4 positions, elle ne peut
    # pas etre une base LIGNE : seul le fish base colonnes peut tirer.
    _keep_only(solver, 6, [(2, 0), (5, 0),
                           (2, 3), (8, 3),
                           (5, 6), (8, 6),
                           (2, 1), (2, 2)])
    step = solver._swordfish()
    assert step is not None and step.rule == "swordfish"
    assert sorted(step.eliminations) == [(2, 1, 6), (2, 2, 6)]


def test_jellyfish_eliminates_from_cover_columns():
    solver = _blank_solver()
    # v=7 : base lignes {0,2,4,6}, couverture colonnes {1,3,5,7} ; aucun
    # sous-ensemble de 3 lignes ne couvre exactement 3 colonnes (chaque
    # triplet en couvre 4) : motif jellyfish pur, pas un swordfish deguise.
    _keep_only(solver, 7, [(0, 1), (0, 3),
                           (2, 3), (2, 5),
                           (4, 5), (4, 7),
                           (6, 1), (6, 7)])
    for (r, c) in [(1, 1), (3, 3), (5, 5), (7, 7)]:
        solver.cands[r][c].add(7)
    step = solver._jellyfish()
    assert step is not None and step.rule == "jellyfish"
    for (r, c) in [(1, 1), (3, 3), (5, 5), (7, 7)]:
        assert (r, c, 7) in step.eliminations, f"7 doit partir de ({r},{c})"
    for (r, c) in [(0, 1), (2, 5), (6, 7)]:
        assert 7 in solver.cands[r][c]


def test_fish_ignores_units_with_single_position():
    """Invariant d'ordre documente : dans la boucle, ``hidden_single``
    consomme une unite a position unique avant ce scan. Ce temoin negatif
    prouve que la correction ne DEPEND pas de cet ordre : appelee hors
    ordre, la regle exclut structurellement les unites a position unique
    du filtre ``2 <= len(spots) <= n`` -- la ligne 0 a 1 position de 8,
    elle ne peut pas completer la base {0,3,6} (cover {1,4,7})."""
    solver = _blank_solver()
    _keep_only(solver, 8, [(0, 1),            # ligne 0 : 1 position
                           (3, 1), (3, 4),
                           (6, 4), (6, 7)])
    solver.cands[1][7].add(8)  # cible potentielle : ne doit pas etre touchee
    assert solver._swordfish() is None
    assert 8 in solver.cands[1][7], "aucune elimination ne doit survenir"


# ---------------------------------------------------------------------------
# Lot 10 (#27533) : fish avec ailerons -- finned X-Wing et finned Swordfish
# ---------------------------------------------------------------------------


def test_finned_x_wing_eliminates_in_the_fin_block():
    """Fish a ailerons, base lignes : l'aileron est la position hors couvertures.

    v=7 : lignes 0 et 4, couvertures colonnes 0 et 1, aileron (0,2) dans le
    bloc (0,0) avec les couvertures. Aileron faux, le motif est un X-Wing et
    la valeur sort des colonnes 0 et 1 hors bases ; aileron vrai, elle sort du
    reste de son bloc. Les deux cas tuent les memes quatre cases.
    """
    solver = _blank_solver()
    _keep_only(solver, 7, [(0, 0), (0, 1), (0, 2),
                           (4, 0), (4, 1)])
    solver.cands[1][0].add(7)
    solver.cands[2][1].add(7)
    step = solver._finned_x_wing()
    assert step is not None and step.rule == "finned_x_wing"
    assert sorted(step.eliminations) == [(1, 0, 7), (2, 1, 7)]
    assert 7 in solver.cands[0][2], "l'aileron n'est jamais elimine"
    assert 7 in solver.cands[4][0], "une case de base n'est pas eliminee"


def test_finned_x_wing_column_base_orientation():
    """Le meme motif transpose : base COLONNES, couvertures lignes.

    Etat : colonne 0 en (0,0),(1,0),(2,0) ; colonnes 1, 2 et 4 en (0,*) et
    (1,*) ; les cases des lignes 0 et 1 dans le bloc (0,0) portent 6. Le scan
    a base lignes ne conclut pas (chaque colonne de couverture candidate
    n'apparait qu'a une place par ligne), alors que la base colonnes 0 et 1
    tient un fish a ailerons dont (2,0) est l'aileron : la valeur sort des
    couvertures lignes 0 et 1 dans le bloc, et l'aileron reste candidat.

    Ordonnancement : l'organe enumere les combinaisons de bases dans l'ordre
    des indices ; les colonnes {0,1} passent avant {0,4}, et les deux sont des
    motifs valides. Le test verifie donc l'ORIENTATION et la regle de cible,
    pas une combinaison particuliere.
    """
    solver = _blank_solver()
    _keep_only(solver, 6, [(0, 0), (1, 0), (2, 0),
                           (0, 4), (1, 4)])
    for (r, c) in [(0, 1), (0, 2), (1, 1), (1, 2)]:
        solver.cands[r][c].add(6)
    step = solver._finned_x_wing()
    assert step is not None and step.rule == "finned_x_wing"
    assert "colonnes" in step.premises, step.premises
    assert step.eliminations, "le motif doit eliminer au moins une case"
    for (r, c, v) in step.eliminations:
        assert v == 6
        assert (r // 3, c // 3) == (0, 0), "cible hors du bloc de l'aileron"
        assert (r, c) not in {(0, 0), (1, 0), (2, 0)}, "cible sur une base"
    assert 6 in solver.cands[2][0], "l'aileron n'est jamais elimine"


def test_finned_swordfish_eliminates_in_the_fin_block():
    """Fish a ailerons d'ordre 3 : bases lignes 0, 4 et 8, couvertures 1, 2 et
    3, aileron (0,4) dans le bloc (0,1) qui porte la couverture 3."""
    solver = _blank_solver()
    _keep_only(solver, 5, [(0, 1), (0, 2), (0, 3), (0, 4),
                           (4, 1), (4, 2), (4, 3),
                           (8, 1), (8, 2), (8, 3)])
    for (r, c) in [(1, 3), (2, 3)]:
        solver.cands[r][c].add(5)
    step = solver._finned_swordfish()
    assert step is not None and step.rule == "finned_swordfish"
    assert sorted(step.eliminations) == [(1, 3, 5), (2, 3, 5)]
    assert 5 in solver.cands[0][4], "l'aileron n'est jamais elimine"


def test_finned_x_wing_silent_when_fins_span_two_boxes():
    """Temoin negatif : les ailerons hors couvertures tombent dans deux blocs.

    v=5, bases lignes 0 et 4, couvertures 0 et 1 ; (0,6) est hors couverture
    dans le bloc (0,2), mais aucune unite de couverture n'y passe : rien a
    eliminer. L'autre lecture ({0,6} en couvertures) met les ailerons dans
    deux blocs et ne conclut pas.
    """
    solver = _blank_solver()
    _keep_only(solver, 5, [(0, 0), (0, 1), (0, 6),
                           (4, 0), (4, 1)])
    solver.cands[1][0].add(5)   # cible d'une conclusion fausse : doit rester
    assert solver._finned_x_wing() is None
    assert 5 in solver.cands[1][0], "aucune elimination ne doit survenir"


def test_finned_x_wing_silent_on_a_plain_fish():
    """Temoin negatif : sans aileron, le motif reste au poisson ordinaire.

    Meme etat qu'un X-Wing nu : le scan a ailerons ne produit aucune etape,
    et ``x_wing`` tire -- l'ordre de RULE_ORDER place les poissons ordinaires
    avant celui-ci.
    """
    solver = _blank_solver()
    _keep_only(solver, 3, [(0, 1), (0, 4), (5, 1), (5, 4)])
    solver.cands[2][1].add(3)
    assert solver._finned_x_wing() is None
    assert 3 in solver.cands[2][1], "aucune elimination ne doit survenir"
    step = solver._x_wing()
    assert step is not None and step.rule == "x_wing"
    assert step.eliminations == [(2, 1, 3)]


def test_skyscraper_eliminates_value_from_cells_seeing_both_roofs():
    solver = _blank_solver()
    # v=5 : lignes 0 et 1 a deux positions, ancrees en colonne 2 ; toits
    # (0,5) et (1,4), tous deux dans le bloc (0,1) ; (2,4) et (2,5) voient
    # les deux toits sans appartenir aux deux lignes de base.
    _keep_only(solver, 5, [(0, 2), (0, 5), (1, 2), (1, 4)])
    for (r, c) in [(2, 4), (2, 5)]:
        solver.cands[r][c].add(5)
    step = solver._skyscraper()
    assert step is not None and step.rule == "skyscraper"
    assert (2, 4, 5) in step.eliminations
    assert (2, 5, 5) in step.eliminations
    for (r, c) in [(0, 2), (0, 5), (1, 2), (1, 4)]:
        assert 5 in solver.cands[r][c], "les cases du motif restent candidates"


def test_skyscraper_silent_when_rows_share_both_columns():
    """Temoin negatif : deux lignes sur les memes deux colonnes forment un
    X-Wing, pas un skyscraper -- il n'y a pas de base unique, les deux unites
    se recouvrent entierement et le motif ne conclut rien de plus."""
    solver = _blank_solver()
    _keep_only(solver, 6, [(0, 1), (0, 6), (5, 1), (5, 6)])
    solver.cands[2][1].add(6)  # cible d'un x_wing : ne doit pas etre touchee
    assert solver._skyscraper() is None
    assert 6 in solver.cands[2][1], "aucune elimination ne doit survenir"


def test_two_string_kite_eliminates_value_from_cells_seeing_both_pincers():
    solver = _blank_solver()
    # v=5 : ligne 0 a deux positions (0,1) (0,6) ; colonne 2 a deux positions
    # (1,2) (7,2) ; (0,1) et (1,2) partagent le bloc (0,0) sans etre la meme
    # case. Les pinces sont (0,6) et (7,2) ; (7,6) les voit toutes deux.
    _keep_only(solver, 5, [(0, 1), (0, 6), (1, 2), (7, 2)])
    solver.cands[7][6].add(5)
    step = solver._two_string_kite()
    assert step is not None and step.rule == "two_string_kite"
    assert (7, 6, 5) in step.eliminations
    for (r, c) in [(0, 1), (0, 6), (1, 2), (7, 2)]:
        assert 5 in solver.cands[r][c], "les cases des deux liens restent candidates"


def test_two_string_kite_silent_when_the_links_share_the_hinge_cell():
    """Temoin negatif : la case commune aux deux liens est une charniere.
    Vraie, elle rend les deux pinces fausses : il n'y a pas de conclusion, et
    la cible qui voit les deux pinces garde son candidat."""
    solver = _blank_solver()
    _keep_only(solver, 6, [(0, 1), (0, 6), (7, 1)])
    solver.cands[7][6].add(6)
    assert solver._two_string_kite() is None
    assert 6 in solver.cands[7][6], "aucune elimination ne doit survenir"


def test_lot2_corpus_all_accepted_and_progress_measured():
    """Garde d'integration du lot 2 : toutes les traces du corpus restent
    acceptees par l'oracle, les nouvelles regles tirent, et la couverture
    moyenne progresse (4/10 a l'organe a 5 regles, mesure #27533 lot 2)."""
    fired: set = set()
    for name in ("Sudoku_gen_moyen.txt", "Sudoku_gen_difficile.txt"):
        rows = measure_coverage(_load(name, 10))
        assert all(r.trace_accepted for r in rows), (
            f"{name} : etape(s) invalide(s) apres le lot 2")
        for r in rows:
            fired |= set(r.rules_used)
    assert {"naked_triple", "locked_claiming"} <= fired, (
        "les regles du lot 2 doivent tirer sur le corpus moyen/difficile")
    rows = measure_coverage(_load("Sudoku_gen_moyen.txt", 10))
    solved = sum(r.solved_by_inference for r in rows)
    assert solved >= 5, "couverture moyenne attendue : >= 5/10 apres le lot 2"


def test_lot3_corpus_all_accepted_and_fish_fired():
    """Garde d'integration du lot 3 : toutes les traces du corpus restent
    acceptees par l'oracle (30/30) et les gardes des strates facile/moyen
    tiennent (sans regression). Le swordfish, onboarde et teste par
    sculptures unitaires, ne tire pas sur ces 30 grilles -- les grilles qui
    l'exigent vivent au-dela de la frontiere actuelle.

    Depuis #30443, le X-Wing couvre aussi la base colonnes, et il precede le
    jellyfish dans ``RULE_ORDER`` : sur les 186 grilles du pilote, la mesure
    donne jellyfish 2 -> 0 pas et x_wing 8 -> 11 pas, les grilles resolues
    restant a 131. Trois traces changent, toutes acceptees par l'oracle ; le
    jellyfish reste couvert par ses tests unitaires, ce corpus ne l'exerce
    plus.
    """
    fired: set = set()
    for name in ("Sudoku_gen_facile.txt", "Sudoku_gen_moyen.txt",
                 "Sudoku_gen_difficile.txt"):
        rows = measure_coverage(_load(name, 10))
        assert all(r.trace_accepted for r in rows), (
            f"{name} : etape(s) invalide(s) apres le lot 3")
        for r in rows:
            fired |= set(r.rules_used)
    assert "jellyfish" not in fired, (
        "depuis #30443 le X-Wing base colonnes joue ces pas plus tot")
    easy = measure_coverage(_load("Sudoku_gen_facile.txt", 10))
    assert all(r.solved_by_inference for r in easy), "facile : 10/10 attendues"
    medium = measure_coverage(_load("Sudoku_gen_moyen.txt", 10))
    assert sum(r.solved_by_inference for r in medium) >= 5, (
        "couverture moyenne : >= 5/10 (garde du lot 2 preservee)")


# -- lot 4 (#27533) : wings -------------------------------------------------


def test_xy_wing_eliminates_z_from_targets_seeing_both_wings():
    solver = _blank_solver()
    # pivot (0,0) {1,2} ; pinces (0,1) {1,3} (ligne 0) et (1,0) {2,3}
    # (colonne 0) ; z = 3. La cible (2,2) voit les DEUX pinces (bloc 0) :
    # 3 doit etre elimine. Les keep_only confinent 1/2/3 a l'aile pour
    # qu'aucune autre case ne porte z (ni ne forme un motif concurrent).
    _keep_only(solver, 1, [(0, 0), (0, 1)])
    _keep_only(solver, 2, [(0, 0), (1, 0)])
    _keep_only(solver, 3, [(0, 1), (1, 0), (2, 2)])
    solver.cands[0][0] = {1, 2}          # pivot bi-valeur exact
    solver.cands[0][1] = {1, 3}          # pince 1
    solver.cands[1][0] = {2, 3}          # pince 2
    step = solver._xy_wing()
    assert step is not None and step.rule == "xy_wing"
    assert step.eliminations == [(2, 2, 3)]
    # les candidats des ailes survivent
    assert solver.cands[0][1] == {1, 3}
    assert solver.cands[1][0] == {2, 3}


def test_xy_wing_silent_when_pincers_share_the_same_pivot_value():
    solver = _blank_solver()
    # les deux pinces {1,3} s'ancrent sur la MEME valeur 1 du pivot {1,2} :
    # ce n'est pas une aile (aucune pince ne couvre le cas pivot=2)
    _keep_only(solver, 1, [(0, 0), (0, 1), (1, 0)])
    _keep_only(solver, 2, [(0, 0)])
    _keep_only(solver, 3, [(0, 1), (1, 0), (2, 2)])
    solver.cands[0][0] = {1, 2}
    solver.cands[0][1] = {1, 3}
    solver.cands[1][0] = {1, 3}
    assert solver._xy_wing() is None
    assert 3 in solver.cands[2][2], "aucune elimination ne doit survenir"


def test_xy_wing_target_must_see_both_wings():
    solver = _blank_solver()
    # le motif existe mais la seule case qui porte 3 hors de l'aile,
    # (5,5), ne voit AUCUNE des deux pinces : rien ne doit etre elimine
    _keep_only(solver, 1, [(0, 0), (0, 1)])
    _keep_only(solver, 2, [(0, 0), (1, 0)])
    _keep_only(solver, 3, [(0, 1), (1, 0), (5, 5)])
    solver.cands[0][0] = {1, 2}
    solver.cands[0][1] = {1, 3}
    solver.cands[1][0] = {2, 3}
    assert solver._xy_wing() is None
    assert 3 in solver.cands[5][5], "aucune elimination ne doit survenir"


def test_xyz_wing_eliminates_z_from_targets_seeing_all_three():
    solver = _blank_solver()
    # pivot (0,0) tri-valeur {1,2,3} ; pinces (0,1) {1,3} et (1,0) {2,3} ;
    # z = 3, elimine des cases vides visibles des TROIS (ici le bloc 0)
    _keep_only(solver, 3, [(0, 0), (0, 1), (1, 0), (2, 2)])
    solver.cands[0][0] = {1, 2, 3}       # pivot tri-valeur exact
    solver.cands[0][1] = {1, 3}          # pince 1
    solver.cands[1][0] = {2, 3}          # pince 2
    step = solver._xyz_wing()
    assert step is not None and step.rule == "xyz_wing"
    assert step.eliminations == [(2, 2, 3)]


def test_xyz_wing_silent_when_wing_carries_value_outside_pivot():
    solver = _blank_solver()
    # pince 2 = {2,4} : 4 n'est pas dans le pivot {1,2,3} -- elle ne peut
    # pas etre contreforcee par le pivot, ce n'est pas une pince valide
    solver.cands[0][0] = {1, 2, 3}
    solver.cands[0][1] = {1, 3}
    solver.cands[1][0] = {2, 4}
    solver.cands[2][2] = {3, 4}
    assert solver._xyz_wing() is None
    assert 3 in solver.cands[2][2], "aucune elimination ne doit survenir"


def test_lot4_corpus_all_accepted_and_wings_fired():
    """Garde d'integration du lot 4 : toutes les traces du corpus restent
    acceptees par l'oracle (30/30), les DEUX wings tirent, et la couverture
    PROGRESSE par rapport au lot 3 (mesure #27533 lot 4) : moyen 5/10 -> 6/10
    (grille 7 resolue par xy_wing), difficile 1/10 -> 2/10 (grille 3)."""
    fired: set = set()
    for name in ("Sudoku_gen_facile.txt", "Sudoku_gen_moyen.txt",
                 "Sudoku_gen_difficile.txt"):
        rows = measure_coverage(_load(name, 10))
        assert all(r.trace_accepted for r in rows), (
            f"{name} : etape(s) invalide(s) apres le lot 4")
        for r in rows:
            fired |= set(r.rules_used)
    assert {"xy_wing", "xyz_wing"} <= fired, (
        "les deux wings du lot 4 doivent tirer sur le corpus")
    easy = measure_coverage(_load("Sudoku_gen_facile.txt", 10))
    assert all(r.solved_by_inference for r in easy), "facile : 10/10 attendues"
    medium = measure_coverage(_load("Sudoku_gen_moyen.txt", 10))
    assert sum(r.solved_by_inference for r in medium) >= 6, (
        "couverture moyenne : >= 6/10 (progression xy_wing, garde lot 4)")
    hard = measure_coverage(_load("Sudoku_gen_difficile.txt", 10))
    assert sum(r.solved_by_inference for r in hard) >= 2, (
        "couverture difficile : >= 2/10 (progression wings, garde lot 4)")

# ---------------------------------------------------------------------------
# Lot 5 (#27533) : chaine XY et rectangles d'unicite
#
# Meme discipline que les lots precedents : motifs sculptes sur une grille
# vide a candidats pleins, un positif et des temoins par type. Les trois
# rectangles supposent la solution unique : le lemme qui les fonde est
# controle sur les solutions du pilote
# (``test_deadly_pattern_never_without_a_given_corner``), et chaque pas
# qu'ils tirent sur une grille reelle est verifie par l'oracle.
# ---------------------------------------------------------------------------

_Cell = tuple[int, int]
_Keep = list[tuple[int, list[_Cell]]]
_Exact = list[tuple[_Cell, set[int]]]

_RECT = ((0, 0), (3, 0), (0, 1), (3, 1))     # a cheval sur deux blocs
_A, _B, _C, _D = _RECT


def _lot5_motif(keep: _Keep, exact: _Exact) -> InferenceSolver:
    """``keep`` : (valeur, cases ou elle reste candidate) ; ``exact`` :
    (case, candidats exacts), appliques ensuite."""
    solver = _blank_solver()
    for value, cells in keep:
        _keep_only(solver, value, cells)
    for (r, c), values in exact:
        solver.cands[r][c] = set(values)
    return solver


def _lot5_state(solver: InferenceSolver) -> tuple:
    """Etat des candidats, au format attendu par ``path_profile.support``."""
    return tuple(frozenset(solver.cands[r][c]) for r in range(9) for c in range(9))


# -- chaine XY ---------------------------------------------------------------

_CHAIN = [((0, 0), {1, 2}), ((0, 1), {2, 3}), ((1, 1), {3, 4})]


def _xy_chain_solver(ones: list[_Cell], far: tuple = (1, 4)) -> InferenceSolver:
    """Chaine (0,0) {1,2} - (0,1) {2,3} - (1,1) {3,4} - (1,2) {1,4}, z = 1.
    2, 3 et 4 n'ont d'autres candidatures que les cases de la chaine : aucune
    autre chaine ne porte sur ces valeurs ; 1 n'est candidat que dans ``ones``."""
    return _lot5_motif(
        [(1, ones), (2, [(0, 0), (0, 1)]), (3, [(0, 1), (1, 1)]), (4, [(1, 1), (1, 2)])],
        _CHAIN + [((1, 2), set(far))])


def test_xy_chain_eliminates_z_from_cells_seeing_both_ends() -> None:
    # (0,2) voit la premiere et la derniere case de la chaine ; (5,5) porte 1
    # mais ne voit ni l'une ni l'autre.
    solver = _xy_chain_solver([(0, 0), (1, 2), (0, 2), (5, 5)])
    before = _lot5_state(solver)
    step = solver._xy_chain()
    assert step is not None and step.rule == "xy_chain"
    assert step.eliminations == [(0, 2, 1)]
    assert step.premises == (
        "chaine (0,0) [1, 2] -> (0,1) [2, 3] -> (1,1) [3, 4] -> (1,2) [1, 4] : "
        "1 elimine des cases visibles des deux extremites")
    assert 1 in solver.cands[5][5], "hors de portee des deux extremites"
    assert support(step.rule, step.premises, before) == 4


def test_xy_chain_silent_when_no_cell_sees_both_ends() -> None:
    # meme chaine ; la seule autre case qui porte 1, (5,5), ne voit aucune
    # extremite : la chaine ne tire rien.
    solver = _xy_chain_solver([(0, 0), (1, 2), (5, 5)])
    assert solver._xy_chain() is None
    assert 1 in solver.cands[5][5], "aucune elimination ne doit survenir"


def test_xy_chain_silent_when_the_far_end_misses_z() -> None:
    solver = _xy_chain_solver([(0, 0), (0, 2), (5, 5)], far=(4, 5))
    assert solver._xy_chain() is None
    assert 1 in solver.cands[0][2], "aucune elimination ne doit survenir"


def test_xy_chain_requires_bivalue_cells() -> None:
    solver = _xy_chain_solver([(0, 0), (1, 2), (0, 2), (5, 5)])
    solver.cands[1][1] = {3, 4, 9}      # un maillon a trois candidats
    assert solver._xy_chain() is None
    assert 1 in solver.cands[0][2], "aucune elimination ne doit survenir"


def _aic_motif() -> InferenceSolver:
    solver = _blank_solver()
    for r in range(9):
        for c in range(9):
            solver.cands[r][c] = set(range(3, 10))
    for r, c, value in [(0, 0, 1), (0, 4, 1), (0, 4, 2),
                        (4, 4, 2), (4, 1, 2), (1, 1, 1),
                        (4, 7, 2), (2, 2, 1), (8, 1, 1)]:
        solver.cands[r][c].add(value)
    solver.cands[4][1] = {1, 2}
    return solver


def test_aic_chaine_mixte_elimine_un_candidat() -> None:
    solver = _aic_motif()
    # Les liens faibles intermediaires ne sont pas tous des liens XOR.
    for rule in ("_x_chain", "_xy_chain", "_xor_coloring"):
        assert getattr(copy.deepcopy(solver), rule)() is None
    step = solver._aic()
    assert step is not None
    assert step.rule == "aic"
    assert step.premises == (
        "chaine [(0, 0, 1), (0, 4, 1), (0, 4, 2), "
        "(4, 4, 2), (4, 1, 2), (4, 1, 1)]")
    assert step.eliminations == [(1, 1, 1)]


def test_aic_troisieme_place_rompt_le_lien_fort() -> None:
    solver = _aic_motif()
    solver.cands[0][8].add(1)
    solver._aic()
    assert 1 in solver.cands[1][1]


def test_aic_grille_reelle_controlee_par_dlx() -> None:
    puzzle = _load("Sudoku_top95.txt", 1)[0].replace(".", "0")
    solution = _solution(puzzle)
    solver = InferenceSolver(puzzle)
    step = solver._aic()
    assert step is not None and step.eliminations
    assert all(solution[9 * r + c] != value for r, c, value in step.eliminations)


def test_aic_sans_liens_forts_ne_modifie_rien() -> None:
    solver = _blank_solver()
    before = _lot5_state(solver)
    assert solver._aic() is None
    assert _lot5_state(solver) == before


# -- ALS-XZ -----------------------------------------------------------------


def _als_motif() -> InferenceSolver:
    """A = (0,0) (0,1) = {1,2,5}, B = (4,0) (4,4) = {1,5,7}. Le 1 est restreint
    (colonne 0) ; (0,4) voit les trois places du 5."""
    solver = _blank_solver()
    solver.cands[0][0] = {1, 2, 5}
    solver.cands[0][1] = {2, 5}
    solver.cands[4][0] = {1, 7}
    solver.cands[4][4] = {5, 7}
    return solver


def test_als_xz_elimine_z_des_seules_cases_qui_voient_tout() -> None:
    solver = _als_motif()
    # La case a trois candidats sort le motif des chaines et des ailes.
    for rule in ("_naked_pair", "_naked_triple", "_x_chain", "_xy_wing",
                 "_xyz_wing", "_xy_chain", "_xor_coloring", "_aic"):
        assert getattr(copy.deepcopy(solver), rule)() is None
    step = solver._als_xz()
    assert step is not None
    assert step.rule == "als_xz"
    assert step.premises == (
        "ALS (0,0) (0,1) = [1, 2, 5] et ALS (4,0) (4,4) = [1, 5, 7], "
        "candidat restreint 1 : 5 elimine")
    # (4,1) voit (0,1) mais pas (0,0) : elle garde son 5.
    assert step.eliminations == [(0, 4, 5)]
    assert 5 in solver.cands[4][1]
    assert support("als_xz", step.premises, _lot5_state(solver)) == 4


def test_als_xz_candidat_commun_non_restreint_ne_modifie_rien() -> None:
    solver = _als_motif()
    solver.cands[4][4] = {1, 5, 7}      # un 1 de B que le 1 de A ne voit pas
    before = _lot5_state(solver)
    assert solver._als_xz() is None
    assert _lot5_state(solver) == before


def test_als_xz_grille_reelle_resolue_et_controlee_par_dlx() -> None:
    """top95, rang 39 : les 31 regles anterieures s'arretent, ALS-XZ ferme."""
    puzzle = _load("Sudoku_top95.txt")[39].replace(".", "0")
    before = tuple(r for r in InferenceSolver.RULE_ORDER
                   if r not in {"als_xz", "sue_de_coq"})
    assert InferenceSolver(puzzle).solve(rules=before).stalled
    trace = InferenceSolver(puzzle).solve()
    assert trace.solved
    solution = _solution(puzzle)
    used = [step for step in trace.steps if step.rule == "als_xz"]
    assert used
    assert all(solution[9 * r + c] != value
               for step in used for r, c, value in step.eliminations)
    assert verify_trace(trace).accepted


# -- Sue de Coq ---------------------------------------------------------------


def _sdc_motif() -> InferenceSolver:
    """Noyau (0,0) (0,1) = {1,2,3,4} sur la ligne 0 et le bloc 0 ; secteur de
    ligne (0,5) = {1,2}, secteur de bloc (1,1) = {3,4}."""
    solver = _blank_solver()
    solver.cands[0][0] = {1, 2, 3}
    solver.cands[0][1] = {2, 3, 4}
    solver.cands[0][5] = {1, 2}
    solver.cands[1][1] = {3, 4}
    return solver


def test_sue_de_coq_elimine_de_la_ligne_et_du_bloc() -> None:
    solver = _sdc_motif()
    step = solver._sue_de_coq()
    assert step is not None
    assert step.rule == "sue_de_coq"
    assert step.premises == (
        "intersection (0,0) (0,1) = [1, 2, 3, 4], ligne (0,5) = [1, 2], "
        "bloc (1,1) = [3, 4]")
    line = {(0, c) for c in (3, 4, 6, 7, 8)}
    block = {(r, c) for r in (1, 2) for c in range(3)} - {(1, 1)}
    expected = ([(r, c, v) for r, c in line for v in (1, 2)]
                + [(r, c, v) for r, c in block for v in (3, 4)]
                # (0,2) est sur la ligne et dans le bloc : elle perd les quatre.
                + [(0, 2, v) for v in (1, 2, 3, 4)])
    assert step.eliminations == sorted(expected)
    assert solver.cands[0][5] == {1, 2} and solver.cands[1][1] == {3, 4}
    assert support("sue_de_coq", step.premises, _lot5_state(solver)) == 4


@pytest.mark.parametrize("cell, values", [
    ((1, 1), {1, 4}),       # les deux secteurs partagent le 1
    ((1, 1), {3, 7}),       # cinq valeurs pour quatre cases
    ((0, 5), {7, 8}),       # le secteur de ligne ne touche pas le noyau
    ((0, 1), {1, 2, 3}),    # noyau a trois candidats pour deux cases
])
def test_sue_de_coq_motif_rompu_ne_modifie_rien(cell, values) -> None:
    solver = _sdc_motif()
    solver.cands[cell[0]][cell[1]] = set(values)
    before = _lot5_state(solver)
    assert solver._sue_de_coq() is None
    assert _lot5_state(solver) == before


def test_sue_de_coq_grille_reelle_controlee_par_dlx() -> None:
    """top95, rang 30 : les 32 regles anterieures s'arretent, Sue de Coq retire
    deux candidats sans fermer la grille."""
    puzzle = _load("Sudoku_top95.txt")[30].replace(".", "0")
    before = InferenceSolver.RULE_ORDER[:-1]
    assert InferenceSolver(puzzle).solve(rules=before).stalled
    trace = InferenceSolver(puzzle).solve()
    used = [step for step in trace.steps if step.rule == "sue_de_coq"]
    assert [step.premises for step in used] == [
        "intersection (6,0) (7,0) (8,0) = [2, 4, 5, 6, 8, 9], colonne (4,0) = "
        "[5, 9], bloc (7,1) (8,2) = [4, 6, 8]"]
    assert used[0].eliminations == [(8, 1, 4), (8, 1, 6)]
    solution = _solution(puzzle)
    assert all(solution[9 * r + c] != value
               for r, c, value in used[0].eliminations)
    assert verify_trace(trace).accepted
    assert trace.stalled


def test_xy_chain_is_not_a_naked_pair() -> None:
    # deux cases de memes candidats : l'affaire de ``naked_pair`` ; une chaine
    # XY compte au moins trois cases.
    solver = _lot5_motif([(1, [(0, 0), (0, 1), (0, 2)])],
                         [((0, 0), {1, 2}), ((0, 1), {1, 2})])
    assert solver._xy_chain() is None
    assert 1 in solver.cands[0][2], "aucune elimination ne doit survenir"


# -- Unique Rectangle --------------------------------------------------------


@pytest.mark.parametrize("kind,exact,keep,expected,spared", [
    # type 1 : trois coins serres ; le quatrieme quitte 1 et 2
    (1, [(_A, {1, 2}), (_B, {1, 2}), (_C, {1, 2}), (_D, {1, 2, 3})],
     [(1, list(_RECT)), (2, list(_RECT)), (3, [_D, (7, 7)])],
     [(3, 1, 1), (3, 1, 2)], ((7, 7), 3)),
    # type 2 : deux coins laches alignes portent {1, 2, 3} ; l'un vaut 3
    (2, [(_A, {1, 2}), (_B, {1, 2}), (_C, {1, 2, 3}), (_D, {1, 2, 3})],
     [(1, list(_RECT)), (2, list(_RECT)), (3, [_C, _D, (2, 1), (7, 7)])],
     [(2, 1, 3)], ((7, 7), 3)),
    # type 5 : trois coins laches portent {1, 2, 3} ; l'un vaut 3
    (5, [(_A, {1, 2, 3}), (_B, {1, 2, 3}), (_C, {1, 2, 3}), (_D, {1, 2})],
     [(1, list(_RECT)), (2, list(_RECT)), (3, [_A, _B, _C, (1, 0), (2, 1)])],
     [(1, 0, 3)], ((2, 1), 3)),
    # type 6 : deux coins serres en diagonale valent 1
    (6, [(_A, {1, 2}), (_B, {1, 2, 3}), (_C, {1, 2, 3}), (_D, {1, 2})],
     [(1, list(_RECT)), (2, list(_RECT)), (3, [_B, _C])],
     [(0, 0, 2), (3, 1, 2)], ((3, 0), 3)),
], ids=["type1", "type2", "type5", "type6"])
def test_unique_rectangle_types(kind: int, exact: _Exact, keep: _Keep,
                                expected: list, spared: tuple) -> None:
    """Quatre types sur le rectangle (0,0) (3,0) (0,1) (3,1), valeurs 1 et 2.
    ``spared`` : une case qui ne voit pas tous les coins du motif et garde sa
    valeur 3."""
    solver = _lot5_motif(keep, exact)
    before = _lot5_state(solver)
    step = solver._unique_rectangle()
    assert step is not None and step.rule == "unique_rectangle"
    assert step.eliminations == expected
    assert f", type {kind} :" in step.premises
    assert spared[1] in solver.cands[spared[0][0]][spared[0][1]]
    assert support(step.rule, step.premises, before) == 4


@pytest.mark.parametrize("exact,keep,spared", [
    # type 2 : (3,1) porte un autre extra que (0,1)
    ([(_A, {1, 2}), (_B, {1, 2}), (_C, {1, 2, 3}), (_D, {1, 2, 4})],
     [(1, list(_RECT) + [(1, 1)]), (2, list(_RECT) + [(1, 1)]),
      (3, [_C, (2, 1), (7, 7)]), (4, [_D])], (2, 1)),
    # type 5 : (0,1) porte un autre extra que (0,0) et (3,0)
    ([(_A, {1, 2, 3}), (_B, {1, 2, 3}), (_C, {1, 2, 4}), (_D, {1, 2})],
     [(1, list(_RECT)), (2, list(_RECT)),
      (3, [_A, _B, (1, 0), (2, 1)]), (4, [_C])], (1, 0)),
], ids=["type2", "type5"])
def test_unique_rectangle_types_2_and_5_silent_when_extras_differ(
        exact: _Exact, keep: _Keep, spared: _Cell) -> None:
    # Dans le temoin du type 2, 1 et 2 ont une autre place ((1,1)) dans la
    # colonne des deux coins laches : le type 4 ne prend pas le relais.
    solver = _lot5_motif(keep, exact)
    assert solver._unique_rectangle() is None
    assert 3 in solver.cands[spared[0]][spared[1]], "aucune elimination ne doit survenir"


def test_unique_rectangle_type3_removes_extras_from_the_rest_of_the_line() -> None:
    # (0,0) {1,2,3} et (0,1) {1,2,4} : deux coins laches alignes. Avec (0,5)
    # {3, 4}, les trois cases de la ligne 0 valent {3, 4} plus l'une de 1, 2.
    exact = [(_A, {1, 2, 3}), (_B, {1, 2}), (_C, {1, 2, 4}), (_D, {1, 2}),
             ((0, 5), {3, 4})]
    keep = [(1, list(_RECT)), (2, list(_RECT)),
            (3, [_A, (0, 5), (0, 2)]), (4, [_C, (0, 5), (0, 2)])]
    solver = _lot5_motif(keep, exact)
    before = _lot5_state(solver)
    step = solver._unique_rectangle()
    assert step is not None and step.eliminations == [(0, 2, 3), (0, 2, 4)]
    assert ("type 3 : (0,0) (0,1) portent [1, 2] et [3, 4], avec (0,5) : [3, 4]"
            in step.premises)
    assert support(step.rule, step.premises, before) == 5


def test_unique_rectangle_type3_silent_when_the_third_cell_carries_more() -> None:
    # (0,5) porte {3, 4, 5} : les trois cases ne valent pas {3, 4} plus une
    # valeur. 1 et 2 ont par ailleurs d'autres places dans la ligne et dans le
    # bloc : le type 4 ne prend pas le relais. (0,2) garde ses candidats.
    exact = [(_A, {1, 2, 3}), (_B, {1, 2}), (_C, {1, 2, 4}), (_D, {1, 2}),
             ((0, 5), {3, 4, 5})]
    keep = [(1, list(_RECT) + [(0, 8), (2, 2)]),
            (2, list(_RECT) + [(0, 8), (2, 2)]),
            (3, [_A, (0, 5), (0, 2)]), (4, [_C, (0, 5), (0, 2)]), (5, [(0, 5)])]
    solver = _lot5_motif(keep, exact)
    before = _lot5_state(solver)
    assert {3, 4} <= solver.cands[0][2]
    assert solver._unique_rectangle() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


@pytest.mark.parametrize("ones,twos,expected", [
    # ligne et bloc : 1 n'a d'autre place qu'en (0,0) et (0,1)
    ([], [], [(0, 0, 2), (0, 1, 2)]),
    # le bloc ne confine plus 1 ((2,2)) : la ligne suffit
    ([(2, 2)], [], [(0, 0, 2), (0, 1, 2)]),
    # la ligne ne confine plus 1 ((0,7)) : le bloc suffit
    ([(0, 7)], [], [(0, 0, 2), (0, 1, 2)]),
    # 1 n'est plus confinee, 2 l'est encore : la lecture inverse s'applique
    ([(0, 7), (2, 2)], [], [(0, 0, 1), (0, 1, 1)]),
    # ni 1 ni 2 : rien
    ([(0, 7), (2, 2)], [(0, 8), (2, 1)], None),
], ids=["ligne_et_bloc", "ligne_seule", "bloc_seul", "valeur_inverse", "aucune"])
def test_unique_rectangle_type4_needs_one_confined_unit(
        ones: list, twos: list, expected: list | None) -> None:
    """Type 4 : deux coins laches alignes (0,0) {1,2,3} et (0,1) {1,2,4} ;
    ``ones`` et ``twos`` sont les cases, hors rectangle, ou 1 et 2 ont encore
    une autre place."""
    solver = _lot5_motif([(1, list(_RECT) + ones), (2, list(_RECT) + twos),
                          (3, [_A]), (4, [_C])],
                         [(_A, {1, 2, 3}), (_B, {1, 2}), (_C, {1, 2, 4}), (_D, {1, 2})])
    before = _lot5_state(solver)
    step = solver._unique_rectangle()
    assert (step.eliminations if step else None) == expected
    if step is not None:
        assert ", type 4 :" in step.premises
        assert support(step.rule, step.premises, before) == 4


def test_unique_rectangle_type4_ignores_a_fixed_cell_that_carries_the_value() -> None:
    """Type 4 : la condition qui manquait.

    Dans l'unite qui porte les deux coins laches, la valeur ``v`` doit n'avoir
    d'autre place qu'en eux, et elle ne doit pas y etre deja placee. Ici
    ``(0, 2)`` porte ``1``, fixee : la valeur ``1`` est placee dans la ligne
    *et* dans le bloc des deux coins laches. L'echange ``a`` <-> ``b`` ne
    donnerait alors plus une seconde solution, et l'elimination de ``2``
    serait fausse : la regle ne doit pas eliminer ``2`` des coins laches. La
    lecture inverse (``v = 2``) reste applicable : elle elimine ``1``.

    L'etat est synthetique -- une valeur placee reste candidate ailleurs
    dans sa ligne -- : c'est ce qui rend la condition observable, puisque le
    solveur reel taille toujours les candidats par les valeurs placees.
    """
    solver = _lot5_motif([(1, list(_RECT)), (2, list(_RECT)), (3, [_A]), (4, [_C])],
                         [(_A, {1, 2, 3}), (_B, {1, 2}), (_C, {1, 2, 4}), (_D, {1, 2})])
    solver.grid[0][2] = 1
    step = solver._unique_rectangle()
    assert step is not None, "la lecture inverse (v = 2) doit rester applicable"
    assert step.eliminations == [(0, 0, 1), (0, 1, 1)], "2 ne doit pas etre elimine"
    assert 2 in solver.cands[0][0], "2 reste candidat du coin lache"
    assert 2 in solver.cands[0][1], "2 reste candidat du coin lache"


def test_unique_rectangle_type6_silent_when_a_value_escapes_the_lines() -> None:
    # 1 en (0,7) puis 2 en (0,8) : hors des deux lignes et des deux colonnes
    # du rectangle, a chaque lecture.
    solver = _lot5_motif([(1, list(_RECT) + [(0, 7)]), (2, list(_RECT) + [(0, 8)]),
                          (3, [_B, _C])],
                         [(_A, {1, 2}), (_B, {1, 2, 3}), (_C, {1, 2, 3}), (_D, {1, 2})])
    assert solver._unique_rectangle() is None
    assert solver.cands[0][0] == {1, 2}, "aucune elimination ne doit survenir"


def test_deadly_rectangles_straddle_exactly_two_boxes() -> None:
    assert len(_RECTANGLES) == 486
    assert all(len({(r // 3, c // 3) for r, c in rect}) == 2 for rect in _RECTANGLES)
    assert _RECT in _RECTANGLES
    for rect in (((0, 0), (1, 0), (0, 1), (1, 1)),        # un seul bloc
                 ((0, 0), (3, 0), (0, 4), (3, 4))):      # quatre blocs
        assert rect not in _RECTANGLES


@pytest.mark.parametrize("rect", [((0, 0), (1, 0), (0, 1), (1, 1)),
                                  ((0, 0), (3, 0), (0, 4), (3, 4))],
                         ids=["un_seul_bloc", "quatre_blocs"])
def test_uniqueness_rules_silent_outside_a_two_block_rectangle(rect: tuple) -> None:
    """Le motif mortel n'existe qu'a cheval sur exactement deux blocs : dans
    un seul bloc, quatre cases n'ont que deux valeurs -- impossible dans une
    solution ; sur quatre blocs, l'echange ne donne pas une seconde solution.
    Les trois techniques ignorent ces rectangles."""
    a, b, c, d = rect
    solver = _lot5_motif([(1, list(rect)), (2, list(rect)), (3, [d, (7, 7)])],
                         [(a, {1, 2}), (b, {1, 2}), (c, {1, 2}), (d, {1, 2, 3})])
    assert solver._unique_rectangle() is None
    assert solver.cands[d[0]][d[1]] == {1, 2, 3}
    solver = _lot5_motif([(1, list(rect)), (2, list(rect)), (3, [d]), (4, [b]), (5, [c])],
                         [(a, {1, 2}), (b, {1, 2, 4}), (c, {1, 2, 5}), (d, {1, 2, 3})])
    assert solver._hidden_rectangle() is None
    solver = _lot5_ar([(a, 1), (d, 1), (b, 2)])
    solver.cands[c[0]][c[1]] = {2, 5}
    assert solver._avoidable_rectangle() is None
    assert 2 in solver.cands[c[0]][c[1]], "aucune elimination ne doit survenir"


# -- Hidden Rectangle --------------------------------------------------------

_HR = [(_A, {1, 2}), (_B, {1, 2, 4}), (_C, {1, 2, 5}), (_D, {1, 2, 3})]


def _hidden_rectangle_solver(other_ones: list, other_twos: list) -> InferenceSolver:
    """(0,0) serre {1, 2} ; son diagonal (3,1) porte {1, 2, 3}. Hors rectangle,
    1 et 2 n'ont d'autres places que ``other_ones`` et ``other_twos``."""
    return _lot5_motif([(1, list(_RECT) + other_ones),
                        (2, list(_RECT) + other_twos),
                        (3, [_D]), (4, [_B]), (5, [_C])], _HR)


@pytest.mark.parametrize("other_ones,other_twos,expected", [
    # 1 n'a d'autre place, dans la ligne et la colonne de (3,1), qu'en (3,1)
    # ou un coin adjacent : (3,1) ne vaut pas 2
    ([], [], [(3, 1, 2)]),
    # 1 a une autre place en colonne ((7,1)) : la lecture inverse s'applique,
    # 2 est confinee, (3,1) ne vaut pas 1
    ([(7, 1)], [], [(3, 1, 1)]),
    # 2 a une autre place en ligne ((3,7)) : la premiere lecture conclut
    ([], [(3, 7)], [(3, 1, 2)]),
    # ni 1 ni 2 : rien
    ([(7, 1)], [(3, 7)], None),
], ids=["1_confinee", "1_en_colonne", "2_en_ligne", "aucune"])
def test_hidden_rectangle_removes_the_other_value_from_the_diagonal(
        other_ones: list, other_twos: list, expected: list | None) -> None:
    solver = _hidden_rectangle_solver(other_ones, other_twos)
    before = _lot5_state(solver)
    step = solver._hidden_rectangle()
    assert (step.eliminations if step else None) == expected
    if step is None:
        assert solver.cands[3][1] == {1, 2, 3}, "aucune elimination ne doit survenir"
    else:
        assert "bi-valeur" in step.premises
        assert support(step.rule, step.premises, before) == 4


# -- Avoidable Rectangle -----------------------------------------------------


def _lot5_ar(resolved: list, given_corner: bool = False) -> InferenceSolver:
    """Coins resolus par l'inference sur une grille sans indice : la grille
    d'origine est vide, sauf (0,0) quand ``given_corner``."""
    solver = _blank_solver()
    solver.puzzle = ("1" if given_corner else "0") + "0" * 80
    for (r, c), value in resolved:
        solver.grid[r][c] = value
        solver.cands[r][c] = set()
    return solver


def test_avoidable_rectangle_type1_removes_q_from_the_fourth_corner() -> None:
    # (0,0) et (3,1) valent 1, (3,0) vaut 2 : le motif complet exigerait 2 en
    # (0,1), et la grille aurait une seconde solution.
    resolved = [(_A, 1), (_D, 1), (_B, 2)]
    solver = _lot5_ar(resolved)
    solver.cands[0][1] = {2, 5}
    before = _lot5_state(solver)
    step = solver._avoidable_rectangle()
    assert step is not None and step.rule == "avoidable_rectangle"
    assert step.eliminations == [(0, 1, 2)]
    assert support(step.rule, step.premises, before) == 4
    # un coin indice : l'echange changerait l'enonce, l'argument tombe
    solver = _lot5_ar(resolved, given_corner=True)
    solver.cands[0][1] = {2, 5}
    assert solver._avoidable_rectangle() is None
    assert 2 in solver.cands[0][1], "aucune elimination ne doit survenir"
    # les diagonaux portent deux valeurs : ce n'est pas le motif
    solver = _lot5_ar([(_A, 1), (_B, 2), (_D, 3)])
    solver.cands[0][1] = {2, 5}
    assert solver._avoidable_rectangle() is None


def _avoidable_type2(corner_c: set, corner_d: set, resolved: list,
                     given_corner: bool = False) -> InferenceSolver:
    """(0,0) et (3,0) resolus ; (0,1) et (3,1) vides, candidats imposes."""
    solver = _lot5_ar(resolved, given_corner)
    _keep_only(solver, 3, [_C, _D, (2, 1), (7, 7)])
    solver.cands[0][1] = set(corner_c)
    solver.cands[3][1] = set(corner_d)
    return solver


def test_avoidable_rectangle_type2_removes_the_common_extra() -> None:
    # (0,0) = 1 et (3,0) = 2 : le motif complet demanderait 2 en (0,1) et 1
    # en (3,1). Les deux coins vides portent en outre 3 : l'un d'eux vaut 3,
    # retire des cases qui les voient tous deux ((2,1) ; (7,7) n'en voit aucun).
    resolved = [(_A, 1), (_B, 2)]
    solver = _avoidable_type2({2, 3}, {1, 3}, resolved)
    before = _lot5_state(solver)
    step = solver._avoidable_rectangle()
    assert step is not None and step.eliminations == [(2, 1, 3)]
    assert 3 in solver.cands[7][7], "ne voit pas les deux coins vides"
    assert support(step.rule, step.premises, before) == 4
    # extras differents, valeur du motif absente, coin indice, valeurs egales
    for solver in (_avoidable_type2({2, 3}, {1, 3, 4}, resolved),
                   _avoidable_type2({3, 4}, {1, 3}, resolved),
                   _avoidable_type2({2, 3}, {1, 3}, resolved, given_corner=True),
                   _avoidable_type2({1, 3}, {1, 3}, [(_A, 1), (_B, 1)])):
        assert solver._avoidable_rectangle() is None
        assert 3 in solver.cands[2][1], "aucune elimination ne doit survenir"


# -- lemme du rectangle mortel, sur les solutions du pilote ------------------


def test_deadly_pattern_never_without_a_given_corner() -> None:
    """Controle reel du lemme de ``_deadly_rectangles`` sur les solutions
    uniques des six corpus du pilote : aucun rectangle a cheval sur deux
    blocs n'y prend deux valeurs sans coin indice -- l'echange donnerait une
    seconde solution, que l'oracle ne trouve pas. Le motif avec un coin indice
    s'y rencontre (mesure du 02/12 : 1917 rectangles), ainsi que le rectangle
    a quatre blocs sans indice (366), qui n'est pas mortel."""
    four_blocks = [((r1, c1), (r2, c1), (r1, c2), (r2, c2))
                   for r1 in range(9) for r2 in range(r1 + 1, 9)
                   for c1 in range(9) for c2 in range(c1 + 1, 9)
                   if r1 // 3 != r2 // 3 and c1 // 3 != c2 // 3]
    assert len(four_blocks) == 729
    forbidden: list[str] = []
    with_given = four_without = 0
    for name in ("Sudoku_gen_facile.txt", "Sudoku_gen_moyen.txt",
                 "Sudoku_gen_difficile.txt", "Sudoku_Easy51.txt",
                 "Sudoku_hardest.txt", "Sudoku_top95.txt"):
        for puzzle in _load(name):
            solution = _solution(puzzle)
            for rect in _RECTANGLES:
                if len({solution[9 * r + c] for r, c in rect}) != 2:
                    continue
                if any(puzzle[9 * r + c] not in "0." for r, c in rect):
                    with_given += 1
                else:
                    forbidden.append(f"{name} : {puzzle} {rect}")
            for rect in four_blocks:
                if (len({solution[9 * r + c] for r, c in rect}) == 2 and all(
                        puzzle[9 * r + c] in "0." for r, c in rect)):
                    four_without += 1
    assert not forbidden, f"rectangle mortel sans coin indice : {forbidden[:3]}"
    assert with_given > 0, "le controle doit rencontrer le motif avec coin indice"
    assert four_without > 0, "le rectangle a quatre blocs sans indice doit se rencontrer"


# -- garde d'integration sur les grilles reelles -----------------------------


# Ordre fige au lot 5 : ne depend pas des ajouts ulterieurs a RULE_ORDER.
_LOT5_RULES = ("naked_single", "hidden_single", "naked_pair", "naked_triple",
               "naked_quad", "hidden_pair", "hidden_triple", "hidden_quad",
               "pointing_pair", "locked_claiming", "x_wing", "swordfish",
               "jellyfish", "xy_wing", "xyz_wing", "xy_chain",
               "unique_rectangle", "hidden_rectangle", "avoidable_rectangle")


def test_lot5_corpus_all_accepted_and_chain_and_rectangle_fired() -> None:
    """Garde d'integration du lot 5 : toutes les traces des trois corpus
    generes restent acceptees par l'oracle (30/30), la chaine XY et l'Unique
    Rectangle tirent, et la couverture PROGRESSE par rapport au lot 4 (mesure
    #27533 lot 5) : moyen 6/10 -> 9/10, difficile 2/10 -> 6/10."""
    fired: set[str] = set()
    for name, minimum in (("Sudoku_gen_facile.txt", 10), ("Sudoku_gen_moyen.txt", 9),
                          ("Sudoku_gen_difficile.txt", 6)):
        rows = measure_coverage(_load(name, 10), rules=_LOT5_RULES)
        assert all(row.trace_accepted for row in rows), (
            f"{name} : etape(s) invalide(s) apres le lot 5")
        assert sum(row.solved_by_inference for row in rows) >= minimum, (
            f"{name} : couverture attendue >= {minimum}/10 apres le lot 5")
        for row in rows:
            fired.update(row.rules_used)
    assert {"xy_chain", "unique_rectangle"} <= fired, (
        "la chaine XY et l'Unique Rectangle du lot 5 doivent tirer sur le corpus")


# ---------------------------------------------------------------------------
# Lot 6 (#27533) : paires distantes et chaine X
#
# Deux chaines sans hypothese d'unicite, jouees avant les trois rectangles.
# Meme discipline : motifs sculptes sur une grille vide a candidats pleins,
# puis garde d'integration sur les grilles reelles. Ces motifs ne sont pas des
# grilles satisfaisables (une valeur manque dans certaines unites) : ils
# fixent la logique locale de chaque regle. La portee du temoin que chaque
# regle retient par etat logique est bornee ici par deux proprietes semees,
# avec une reference exhaustive.
# ---------------------------------------------------------------------------

_CELL_RE = re.compile(r"\((\d),(\d)\)")
_Weak = dict[_Cell, list[_Cell]]
_Strong = dict[_Cell, set[_Cell]]


def _cells_of(premises: str) -> list[_Cell]:
    """Cases citees dans des premisses, au format ``(ligne,colonne)``."""
    return [(int(r), int(c)) for r, c in _CELL_RE.findall(premises)]


def _sees_both_ends(path: list[_Cell], cell: _Cell) -> bool:
    return cell in set(_peers(*path[0])) & set(_peers(*path[-1]))


# -- paires distantes --------------------------------------------------------


def _pair_group(cells: list[_Cell], pair: set[int]) -> _Exact:
    return [(cell, set(pair)) for cell in cells]


def test_remote_pairs_eliminate_both_values() -> None:
    # (0,0) et (4,8) sont a trois liens : valeurs opposees. (0,8) et (4,0)
    # voient l'une et l'autre ; (5,5) ne voit ni l'une ni l'autre.
    chain = [(0, 0), (0, 4), (4, 4), (4, 8)]
    solver = _lot5_motif([], _pair_group(chain, {1, 2})
                         + [((0, 8), {1, 2, 5}), ((4, 0), {1, 2, 5})])
    before = _lot5_state(solver)
    step = solver._remote_pairs()
    assert step is not None and step.rule == "remote_pairs"
    assert step.premises == "chaine (0,0) (0,4) (4,4) (4,8) valeurs [1, 2]"
    assert step.eliminations == [(0, 8, 1), (0, 8, 2), (4, 0, 1), (4, 0, 2)]
    assert solver.cands[0][8] == {5} and solver.cands[4][0] == {5}
    assert all(solver.cands[r][c] == {1, 2} for r, c in chain)
    assert {1, 2} <= solver.cands[5][5], "hors de portee des deux extremites"
    assert support(step.rule, step.premises, before) == 4


def test_remote_pairs_require_a_complete_chain() -> None:
    # deux liens seulement : (0,0) et (4,4) portent la meme valeur, (0,8) ne
    # voit pas (4,4).
    chain = [(0, 0), (0, 4), (4, 4)]
    solver = _lot5_motif([], _pair_group(chain, {1, 2}) + [((0, 8), {1, 2, 5})])
    before = _lot5_state(solver)
    assert solver._remote_pairs() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


def test_remote_pairs_require_matching_bivalue_cells() -> None:
    chain = [((0, 0), {1, 2}), ((0, 4), {1, 2}),
             ((4, 4), {1, 3}), ((4, 8), {1, 2})]
    solver = _lot5_motif([], chain + [((0, 8), {1, 2, 5})])
    assert solver._remote_pairs() is None
    assert solver.cands[0][8] == {1, 2, 5}, "aucune elimination ne doit survenir"


def test_remote_pairs_require_bivalue_intermediate_cell() -> None:
    chain = [((0, 0), {1, 2}), ((0, 4), {1, 2, 3}),
             ((4, 4), {1, 2}), ((4, 8), {1, 2})]
    solver = _lot5_motif([], chain + [((0, 8), {1, 2, 5})])
    assert solver._remote_pairs() is None
    assert solver.cands[0][8] == {1, 2, 5}, "aucune elimination ne doit survenir"


def test_remote_pairs_require_an_odd_distance() -> None:
    # Quatre cases, quatre liens : (0,0) et (4,4) portent la meme valeur, et
    # (0,4) et (4,0) aussi. (2,2) ne voit que (0,0) parmi les cases du cycle.
    ring = [(0, 0), (0, 4), (4, 4), (4, 0)]
    solver = _lot5_motif([], _pair_group(ring, {1, 2}) + [((2, 2), {1, 2, 5})])
    assert solver._remote_pairs() is None
    assert solver.cands[2][2] == {1, 2, 5}, "aucune elimination ne doit survenir"


def test_remote_pairs_leave_two_seeing_cells_to_naked_pair() -> None:
    # Deux cases bi-valeur qui se voient : une paire nue, jouee plus tot.
    solver = _lot5_motif([], [((0, 0), {1, 2}), ((0, 4), {1, 2}),
                              ((0, 8), {1, 2, 5})])
    assert solver._remote_pairs() is None
    assert solver.cands[0][8] == {1, 2, 5}
    step = solver._naked_pair()
    assert step is not None and step.rule == "naked_pair"
    assert solver.cands[0][8] == {5}


def _pair_motif(rng: random.Random, size_max: int) -> tuple[InferenceSolver, set[int]]:
    """Cases bi-valeur d'une meme paire posees au hasard ; les autres cases
    perdent la paire, perdent l'une de ses valeurs, ou gardent tout."""
    solver = _blank_solver()
    a, b = sorted(rng.sample(range(1, 10), 2))
    pair = {a, b}
    cells = [(r, c) for r in range(9) for c in range(9)]
    rng.shuffle(cells)
    n = rng.randrange(4, size_max)
    for (r, c) in cells[n:]:
        k = rng.random()
        if k < 0.35:
            solver.cands[r][c] -= pair
        elif k < 0.55:
            solver.cands[r][c].discard(rng.choice((a, b)))
    for (r, c) in cells[:n]:
        solver.cands[r][c] = set(pair)
    return solver, pair


def _distances(start: _Cell, links: dict[_Cell, list[_Cell]]) -> dict[_Cell, int]:
    """Nombre de liens de ``start`` a chaque case de sa composante."""
    dist = {start: 0}
    queue = deque([start])
    while queue:
        cur = queue.popleft()
        for nxt in links[cur]:
            if nxt not in dist:
                dist[nxt] = dist[cur] + 1
                queue.append(nxt)
    return dist


def _pair_reference(solver: InferenceSolver, pair: set[int]) -> tuple[bool, int]:
    """(graphe de la paire bipartite ?, nombre de couples de cases du groupe a
    distance impaire d'au moins trois liens, dont une case hors groupe portant
    l'une des deux valeurs voit les deux)."""
    members = {(r, c) for r in range(9) for c in range(9)
               if solver.cands[r][c] == pair}
    links = {x: sorted(set(_peers(*x)) & members) for x in members}
    carriers = {(r, c) for r in range(9) for c in range(9)
                if (r, c) not in members and solver.cands[r][c] & pair}
    bipartite = True
    done: set[_Cell] = set()
    couples = 0
    for s in sorted(members):
        dist = _distances(s, links)
        if s not in done:
            # bipartite : chaque lien joint deux cases dont les distances
            # d'une meme origine different exactement d'un
            done.update(dist)
            bipartite = bipartite and all(
                abs(dist[x] - dist[y]) == 1 for x in dist for y in links[x])
        for e, d in dist.items():
            if d >= 3 and d % 2 == 1 and set(_peers(*s)) & set(_peers(*e)) & carriers:
                couples += 1
    return bipartite, couples


def test_remote_pairs_find_each_elimination_of_a_bipartite_state() -> None:
    """Portee mesuree de ``_remote_pairs``. Sur un etat dont le graphe d'une
    paire est bipartite -- tout etat satisfaisable l'est --, la regle tire
    chaque fois qu'une elimination existe, et jamais sans. Chaque pas rendu
    est une chaine du groupe. Semence fixee, portee bornee."""
    rng = random.Random(27533)
    fired = quiet = 0
    for _ in range(400):
        solver, pair = _pair_motif(rng, size_max=24)
        bipartite, couples = _pair_reference(solver, pair)
        if not bipartite:
            continue
        step = copy.deepcopy(solver)._remote_pairs()
        assert (step is not None) == (couples > 0), (sorted(pair), couples)
        if step is None:
            quiet += 1
            continue
        fired += 1
        path = _cells_of(step.premises)
        assert len(path) >= 4 and len(set(path)) == len(path), step.premises
        assert all(solver.cands[r][c] == pair for r, c in path), step.premises
        assert all(path[i + 1] in _peers(*path[i]) for i in range(len(path) - 1))
        assert step.eliminations
        assert all(v in pair and (r, c) not in path
                   and solver.cands[r][c] != pair and _sees_both_ends(path, (r, c))
                   for (r, c, v) in step.eliminations), step.premises
    assert fired >= 10, "le controle doit rencontrer des etats ou la regle tire"
    assert quiet >= 20, "le controle doit rencontrer des etats sans elimination"


# -- chaine X ----------------------------------------------------------------


def test_x_chain_eliminates_from_common_peers() -> None:
    # (0,0) - ligne 0 - (0,4) - colonne 4 - (4,4) - ligne 4 - (4,1) : liens
    # fort, faible, fort. (1,1) voit (0,0) et (4,1) ; (8,8) porte 1 sans voir
    # aucune extremite.
    cells = [(0, 0), (1, 1), (4, 1), (4, 4), (0, 4), (8, 8)]
    solver = _lot5_motif([(1, cells)], [])
    before = _lot5_state(solver)
    step = solver._x_chain()
    assert step is not None and step.rule == "x_chain"
    assert step.premises == "chaine (0,0) (0,4) (4,4) (4,1) valeur 1"
    assert step.eliminations == [(1, 1, 1)]
    assert 1 in solver.cands[8][8], "hors de portee des deux extremites"
    assert all(1 in solver.cands[r][c] for r, c in cells if (r, c) != (1, 1))
    assert support(step.rule, step.premises, before) == 4


def test_x_chain_silent_without_strong_links() -> None:
    solver = _blank_solver()
    before = _lot5_state(solver)
    assert solver._x_chain() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


def test_x_chain_needs_a_strong_link_at_each_end() -> None:
    # (0,0) - ligne 0 - (0,4) - colonne 4 - (4,4) - ligne 4 - (4,0) ; (8,0)
    # voit les deux extremites. Une troisieme position de 1 dans la ligne 0,
    # puis dans la ligne 4, affaiblit le premier puis le dernier lien.
    cells = [(0, 0), (0, 4), (4, 4), (4, 0), (8, 0)]
    solver = _lot5_motif([(1, cells)], [])
    before = _lot5_state(solver)
    step = solver._x_chain()
    assert step is not None and step.eliminations == [(8, 0, 1)]
    assert step.premises == "chaine (0,0) (0,4) (4,4) (4,0) valeur 1"
    assert support(step.rule, step.premises, before) == 4
    for extra in ((0, 8), (4, 6)):
        solver = _lot5_motif([(1, cells + [extra])], [])
        before = _lot5_state(solver)
        assert solver._x_chain() is None, extra
        assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


def test_x_chain_leaves_a_two_cell_link_to_the_locked_candidates() -> None:
    """Un lien fort entre le depart et l'extremite donne un temoin de deux
    cases, trop court. L'elimination est celle des candidats verrouilles,
    jouee plus tot : les deux regles se partagent le travail."""
    # Bloc : la chaine (1,3) - colonne 3 - (8,3) - bloc - (7,4) - colonne 4 -
    # (1,4) justifierait de retirer 5 de (1,2), qui voit ses deux extremites.
    # Mais (1,3) et (1,4) sont les deux seules positions de 5 du bloc (0,1) :
    # leur lien fort, temoin de deux cases, est atteint le premier. La paire
    # pointante fait ce retrait (5 confinee a la ligne 1 dans le bloc).
    cells = [(1, 3), (1, 4), (1, 2), (8, 3), (7, 4)]
    solver = _lot5_motif([(5, cells)], [])
    before = _lot5_state(solver)
    assert solver._x_chain() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"
    step = solver._pointing_pair()
    assert step is not None and step.eliminations == [(1, 2, 5)]
    # Ligne : 5 n'a que (0,0) et (0,2) dans la ligne 0. La chaine
    # (0,0) - colonne 0 - (4,0) - ligne 4 - (4,2) - colonne 2 - (0,2)
    # justifierait de retirer 5 de (1,1). Les candidats verrouilles font ce
    # retrait (5 confinee au bloc (0,0) dans la ligne 0).
    cells = [(0, 0), (4, 0), (4, 2), (0, 2), (1, 1)]
    solver = _lot5_motif([(5, cells)], [])
    before = _lot5_state(solver)
    assert solver._x_chain() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"
    step = solver._locked_claiming()
    assert step is not None and step.eliminations == [(1, 1, 5)]


def _value_motif(rng: random.Random, size_max: int) -> tuple[InferenceSolver, int]:
    """Une valeur garde de quatre a ``size_max`` - 1 positions, posees au hasard."""
    solver = _blank_solver()
    value = rng.randrange(1, 10)
    cells = [(r, c) for r in range(9) for c in range(9)]
    rng.shuffle(cells)
    for (r, c) in cells:
        solver.cands[r][c].discard(value)
    for (r, c) in cells[:rng.randrange(4, size_max)]:
        solver.cands[r][c].add(value)
    return solver, value


def _value_links(solver: InferenceSolver, value: int) -> tuple[list[_Cell], _Weak, _Strong]:
    """Liens faibles (cases visibles) et forts (deux seules positions d'une
    unite) entre les cases qui portent ``value``."""
    cells = [(r, c) for r in range(9) for c in range(9) if value in solver.cands[r][c]]
    members = set(cells)
    weak = {x: sorted(set(_peers(*x)) & members) for x in cells}
    strong: _Strong = {x: set() for x in cells}
    for _, unit in solver._all_units():
        positions = [x for x in unit if x in members]
        if len(positions) == 2:
            strong[positions[0]].add(positions[1])
            strong[positions[1]].add(positions[0])
    return cells, weak, strong


def _start_is_consistent(start: _Cell, weak: _Weak, strong: _Strong) -> bool:
    """L'hypothese « le depart ne porte pas la valeur » n'aboutit a aucune
    contradiction : aucune case n'est a la fois forcee et ecartee."""
    forced, ruled_out = set(), {start}
    queue = deque([(start, False)])
    while queue:
        cur, is_forced = queue.popleft()
        for nxt in (strong[cur] if not is_forced else weak[cur]):
            if is_forced:
                if nxt not in ruled_out:
                    ruled_out.add(nxt)
                    queue.append((nxt, False))
            elif nxt not in forced:
                forced.add(nxt)
                queue.append((nxt, True))
    return not forced & ruled_out


def _assert_alternating_chain(path: list[_Cell], weak: _Weak, strong: _Strong) -> None:
    assert len(path) >= 4 and len(set(path)) == len(path), path
    for i in range(len(path) - 1):
        assert path[i + 1] in (strong if i % 2 == 0 else weak)[path[i]], path


def _simple_chain_ends(start: _Cell, weak: _Weak, strong: _Strong,
                       max_links: int) -> set[_Cell]:
    """Extremites des chaines simples alternantes partant de ``start`` : au
    moins trois liens, liens forts aux deux bouts, au plus ``max_links``
    liens (recherche exhaustive)."""
    ends: set[_Cell] = set()
    stack = [(start, (start,))]
    while stack:
        cur, path = stack.pop()
        links = len(path) - 1
        if links >= 3 and links % 2 == 1:
            ends.add(path[-1])
        if links < max_links:
            for nxt in (strong[cur] if links % 2 == 0 else weak[cur]):
                if nxt not in path:
                    stack.append((nxt, path + (nxt,)))
    return ends


_X_CHAIN_MAX_LINKS = 9


def test_x_chain_ends_match_the_simple_chains_of_a_consistent_start() -> None:
    """Portee mesuree de ``_alternating_ends``. Sous un depart qui n'aboutit a
    aucune contradiction, chaque extremite joignable par une chaine simple
    d'au plus ``_X_CHAIN_MAX_LINKS`` liens est examinee, sauf celles que
    relie au depart un lien fort (temoin de deux cases, trop court). Tout
    temoin retenu, sur un depart quelconque, est une chaine simple, liens
    forts aux deux bouts. Sur le meme etat, le pas de ``_x_chain`` a cette
    forme. Semence fixee, portee bornee."""
    rng = random.Random(27533)
    fired = consistent = linked = examined = 0
    for _ in range(100):
        solver, value = _value_motif(rng, size_max=20)
        cells, weak, strong = _value_links(solver, value)
        step = copy.deepcopy(solver)._x_chain()
        if step is not None:
            fired += 1
            path = _cells_of(step.premises)
            _assert_alternating_chain(path, weak, strong)
            assert step.eliminations
            assert all(v == value and (r, c) not in path and _sees_both_ends(path, (r, c))
                       for (r, c, v) in step.eliminations), step.premises
        for start in cells:
            ends = solver._alternating_ends(start, weak, strong)
            for end, path in ends.items():
                assert path[0] == start and path[-1] == end
                _assert_alternating_chain(path, weak, strong)
            if not _start_is_consistent(start, weak, strong):
                continue
            consistent += 1
            reference = _simple_chain_ends(start, weak, strong, _X_CHAIN_MAX_LINKS)
            missed = reference - set(ends)
            assert missed <= strong[start], (value, start, sorted(missed))
            linked += bool(missed)
            examined += len(reference & set(ends))
            for end in set(ends) - reference:
                assert len(ends[end]) - 1 > _X_CHAIN_MAX_LINKS, (value, start, end)
    assert fired >= 20, "le controle doit rencontrer des etats ou la regle tire"
    assert consistent >= 400, "le controle doit rencontrer des departs coherents"
    assert examined >= 300, "le controle doit rencontrer des extremites examinees"
    assert linked >= 20, "le controle doit rencontrer le cas du lien fort"


# -- selection des regles ----------------------------------------------------


def test_solve_plays_only_the_selected_rules() -> None:
    rules = ("hidden_single", "naked_single")
    trace = InferenceSolver(EASY).solve(rules=rules)
    assert trace.steps and all(step.rule in rules for step in trace.steps)
    only_hidden = InferenceSolver(EASY).solve(rules=("hidden_single",))
    assert only_hidden.steps and all(step.rule == "hidden_single" for step in only_hidden.steps)
    with pytest.raises(ValueError, match="regles inconnues"):
        InferenceSolver(EASY).solve(rules=("hidden_single", "no_such_rule"))


# -- garde d'integration sur les grilles reelles -----------------------------


def test_lot6_corpus_oracle_and_coverage() -> None:
    """Ordre du lot 6, les motifs des lots posterieurs (8, 10 et 11) ecartes :
    toutes les traces des trois corpus generes restent acceptees par l'oracle,
    la couverture progresse par rapport au lot 5 (mesure #27533 lot 6 :
    difficile 6/10 -> 9/10), et les deux regles du lot 6 tirent.

    Dans l'ordre par defaut, les lots 8 et 10 les precedent et reprennent leurs
    eliminations : sur les 187 grilles du pilote, ``x_chain`` passe de 69 a 14
    pas et ``remote_pairs`` de 6 a 1 sous le seul lot 8 ; sur les trois corpus
    generes du temoin, le lot 10 fait passer ``x_chain`` de 6 a 1 et
    ``remote_pairs`` de 1 a 0 (mesure du 07/12). Le rectangle vide du lot 11
    agit de meme : dans l'ordre du lot 6 ou seuls les lots 8 et 10 sont
    ecartes, il tire 14 pas sur huit grilles difficiles et fait tomber
    ``x_chain`` de 6 a 1 et ``remote_pairs`` de 1 a 0, sans changer la
    couverture. Ce temoin du lot 6 se mesure donc a ordre constant, en ecartant
    ``skyscraper``, ``two_string_kite``, ``finned_x_wing`` et
    ``finned_swordfish``, puis ``empty_rectangle``.
    """
    later = ("skyscraper", "two_string_kite",
             "finned_x_wing", "finned_swordfish", "empty_rectangle")
    rules = tuple(r for r in InferenceSolver.RULE_ORDER if r not in later)
    fired: set[str] = set()
    for name, minimum in (("Sudoku_gen_facile.txt", 10),
                          ("Sudoku_gen_moyen.txt", 9),
                          ("Sudoku_gen_difficile.txt", 9)):
        rows = measure_coverage(_load(name, 10), rules=rules)
        assert len(rows) == 10
        assert all(row.trace_accepted for row in rows), name
        assert sum(row.solved_by_inference for row in rows) >= minimum, name
        for row in rows:
            fired.update(row.rules_used)
    assert {"remote_pairs", "x_chain"} <= fired, (
        "les deux regles du lot 6 doivent tirer sur le corpus")


def test_lot6_rules_fire_on_pilot_grids_and_the_oracle_accepts() -> None:
    """Grilles reelles, ordre du lot 6 (lots 8, 10 et 11 ecartes) : la 6e grille
    du corpus difficile porte deux pas de chaine X puis un pas de paires
    distantes ; la 17e grille du Top95 porte un pas de paires distantes a deux
    cibles. Les traces sont acceptees. Dans l'ordre par defaut, les lots 8 et
    10 jouent ces eliminations avant les chaines (pilote : ``x_chain`` 69 -> 14
    et ``remote_pairs`` 6 -> 1 pour le lot 8 ; trois corpus generes :
    ``x_chain`` 6 -> 1 et ``remote_pairs`` 1 -> 0 des que le lot 10 entre dans
    l'ordre), puis le rectangle vide du lot 11 : sur la 17e du Top95, quatre
    de ses pas jouent les quatre eliminations du pas de paires distantes. Le
    temoin se mesure donc a ordre constant."""
    later = ("skyscraper", "two_string_kite",
             "finned_x_wing", "finned_swordfish", "empty_rectangle")
    rules = tuple(r for r in InferenceSolver.RULE_ORDER if r not in later)
    trace = InferenceSolver(_load("Sudoku_gen_difficile.txt", 6)[5]).solve(rules=rules)
    assert verify_trace(trace).accepted
    assert [step.rule for step in trace.steps].count("x_chain") == 2
    pairs = [step for step in trace.steps if step.rule == "remote_pairs"]
    assert len(pairs) == 1
    assert pairs[0].premises == "chaine (3,5) (4,3) (8,3) (8,8) valeurs [2, 9]"
    assert pairs[0].eliminations == [(3, 8, 2), (3, 8, 9)]
    trace = InferenceSolver(_load("Sudoku_top95.txt", 17)[16]).solve(rules=rules)
    assert verify_trace(trace).accepted
    pairs = [step for step in trace.steps if step.rule == "remote_pairs"]
    assert len(pairs) == 1
    assert pairs[0].eliminations == [(0, 2, 4), (0, 2, 6), (1, 4, 4), (1, 4, 6)]


def test_hidden_rectangle_fires_on_a_pilot_grid() -> None:
    """Le Hidden Rectangle ne tire sur aucune des trente grilles generees ; il
    tire sur des grilles du pilote (mesure : 8 pas sur le Top95). La grille 7
    en porte un, accepte par l'oracle."""
    trace = InferenceSolver(_load("Sudoku_top95.txt", 8)[7]).solve()
    steps = [step for step in trace.steps if step.rule == "hidden_rectangle"]
    assert len(steps) == 1
    assert verify_trace(trace).accepted


# ---------------------------------------------------------------------------
# Lot 7 (#27533) : coloriage simple et W-Wing
#
# Meme discipline : motifs sculptes sur une grille vide a candidats pleins,
# un positif et des temoins par etat logique, portee bornee par une propriete
# semee confrontee a une reference qui recompte unite par unite, puis garde
# d'integration sur les grilles reelles. Ces motifs ne sont pas des grilles
# satisfaisables : ils fixent la logique locale de chaque regle ; sur une
# grille reelle, chaque pas est verifie par l'oracle.
# ---------------------------------------------------------------------------

_UNITES = ([[(r, c) for c in range(9)] for r in range(9)]
           + [[(r, c) for r in range(9)] for c in range(9)]
           + [[(3 * br + i, 3 * bc + j) for i in range(3) for j in range(3)]
              for br in range(3) for bc in range(3)])
_LIEN_RE = re.compile(r"lien fort sur (\d) entre .* : (\d) elimine")


def _forts(solver: InferenceSolver, valeur: int) -> dict[_Cell, list[_Cell]]:
    """Liens forts d'une valeur, recomptes unite par unite (reference)."""
    liens: dict[_Cell, set[_Cell]] = {
        (r, c): set() for r in range(9) for c in range(9)
        if valeur in solver.cands[r][c]}
    for unite in _UNITES:
        positions = [x for x in unite if x in liens]
        if len(positions) == 2:
            a, b = positions
            liens[a].add(b)
            liens[b].add(a)
    return {x: sorted(v) for x, v in liens.items()}


def _coloriage_reference(solver: InferenceSolver, valeur: int
                         ) -> list[tuple[set[_Cell], tuple[set[_Cell], set[_Cell]], set[_Cell]]]:
    """Par composante bipartite d'au moins trois cases : (cases de la
    composante, conflits par couleur -- couleur 0 puis couleur 1 : toute la
    couleur si deux de ses cases se voient, ensemble vide sinon --, cases
    hors composante qui portent la valeur et voient une case de chaque
    couleur)."""
    liens = _forts(solver, valeur)
    vus: set[_Cell] = set()
    out: list[tuple[set[_Cell], tuple[set[_Cell], set[_Cell]], set[_Cell]]] = []
    for depart in liens:
        if depart in vus:
            continue
        distances = _distances(depart, liens)
        vus.update(distances)
        if len(distances) < 3:
            continue
        if any(abs(distances[x] - distances[y]) != 1
               for x in distances for y in liens[x]):
            continue        # cycle impair : sans solution, pas de coloriage
        membres = set(distances)
        couleurs = ({x for x, d in distances.items() if d % 2 == 0},
                    {x for x, d in distances.items() if d % 2 == 1})
        conflits: list[set[_Cell]] = []
        for groupe in couleurs:
            if any(set(_peers(*a)) & groupe - {a} for a in groupe):
                conflits.append(set(groupe))
            else:
                conflits.append(set())
        vues = [{p for x in groupe for p in _peers(*x)} for groupe in couleurs]
        cibles = {t for t in (vues[0] & vues[1]) - membres
                  if valeur in solver.cands[t[0]][t[1]]}
        out.append((membres, (conflits[0], conflits[1]), cibles))
    return out


def _w_wing_reference(solver: InferenceSolver
                      ) -> list[tuple[_Cell, _Cell, _Cell, _Cell, int, set[_Cell]]]:
    """Tous les motifs (aile 1, aile 2, extremite vue par l'aile 1, extremite
    vue par l'aile 2, valeur du lien) et les cases dont ils retirent l'autre
    valeur."""
    bivaleurs = [(r, c) for r in range(9) for c in range(9)
                 if len(solver.cands[r][c]) == 2]
    motifs: list[tuple[_Cell, _Cell, _Cell, _Cell, int, set[_Cell]]] = []
    vus: set[tuple[_Cell, _Cell, _Cell, _Cell, int]] = set()
    for w1, w2 in itertools.combinations(bivaleurs, 2):
        paire = solver.cands[w1[0]][w1[1]]
        if paire != solver.cands[w2[0]][w2[1]] or w2 in _peers(*w1):
            continue
        for lien in sorted(paire):
            autre = next(iter(paire - {lien}))
            for unite in _UNITES:
                positions = [x for x in unite if lien in solver.cands[x[0]][x[1]]]
                if len(positions) != 2 or w1 in positions or w2 in positions:
                    continue
                for a, b in (positions, positions[::-1]):
                    if a in _peers(*w1) and b in _peers(*w2):
                        # Deux orientations et plusieurs unites peuvent decrire
                        # le meme motif (les deux extremites vues des deux
                        # ailes) : la portee d'elimination est identique, on
                        # ne garde qu'une entree par motif.
                        cle = (w1, w2, a, b, lien)
                        if cle in vus:
                            continue
                        vus.add(cle)
                        cibles = {(r, c) for (r, c) in set(_peers(*w1)) & set(_peers(*w2))
                                  if autre in solver.cands[r][c]}
                        motifs.append((w1, w2, a, b, lien, cibles))
    return motifs


# -- coloriage simple --------------------------------------------------------


def test_simple_coloring_conflict_removes_the_value_from_the_whole_color() -> None:
    # (0,0) - ligne 0 - (0,1) - colonne 1 - (1,1) : deux liens. (0,0) et (1,1)
    # sont de la meme couleur et se voient (bloc 0, qui compte trois
    # positions : ce n'est pas un lien fort). Cette couleur est donc fausse.
    solver = _lot5_motif([(5, [(0, 0), (0, 1), (1, 1)])], [])
    before = _lot5_state(solver)
    step = solver._simple_coloring()
    assert step is not None and step.rule == "simple_coloring"
    assert step.premises == (
        "valeur 5, chaine (0,0) (0,1) (1,1) : couleur 0 en conflit "
        "((0,0) et (1,1) se voient) ; 5 elimine de toute la couleur")
    assert step.eliminations == [(0, 0, 5), (1, 1, 5)]
    assert 5 in solver.cands[0][1], "l'autre couleur garde la valeur"
    assert support(step.rule, step.premises, before) == 3


def test_simple_coloring_conflict_on_a_four_link_chain() -> None:
    # (0,0) - bloc 0 - (1,1) - ligne 1 - (1,4) - colonne 4 - (3,4) - ligne 3 -
    # (3,0) : quatre liens. (0,0) et (3,0) sont de la meme couleur et se
    # voient (colonne 0, trois positions avec (6,0)). (6,0) n'a aucun lien.
    cells = [(0, 0), (1, 1), (1, 4), (3, 4), (3, 0), (6, 0)]
    solver = _lot5_motif([(5, cells)], [])
    before = _lot5_state(solver)
    step = solver._simple_coloring()
    assert step is not None and step.eliminations == [(0, 0, 5), (1, 4, 5), (3, 0, 5)]
    assert set(_cells_of(step.premises)) == {(0, 0), (1, 1), (1, 4), (3, 4), (3, 0)}
    assert all(5 in solver.cands[r][c] for r, c in [(1, 1), (3, 4), (6, 0)])
    assert support(step.rule, step.premises, before) == 5


def test_simple_coloring_double_visibility_removes_the_value_from_the_seer() -> None:
    # (0,0) - bloc 0 - (1,1) - ligne 1 - (1,4) - bloc 1 - (0,5) : trois liens,
    # (0,0) et (1,4) d'une couleur, (1,1) et (0,5) de l'autre. (0,7) voit
    # (0,0) et (0,5) : elle voit la case qui vaut 5, elle ne le vaut pas.
    cells = [(0, 0), (1, 1), (1, 4), (0, 5), (0, 7)]
    solver = _lot5_motif([(5, cells)], [])
    before = _lot5_state(solver)
    step = solver._simple_coloring()
    assert step is not None and step.rule == "simple_coloring"
    assert step.premises == (
        "valeur 5, chaine (0,0) (1,1) (1,4) (0,5) : cases visibles des deux "
        "couleurs (0,0) (1,4) / (0,5) (1,1)")
    assert step.eliminations == [(0, 7, 5)]
    assert all(5 in solver.cands[r][c] for r, c in cells if (r, c) != (0, 7))
    assert support(step.rule, step.premises, before) == 4


def test_simple_coloring_ignores_a_two_cell_component() -> None:
    # Un seul lien fort : ses deux cases sont de couleurs opposees, sans
    # conflit possible, et aucune case ne peut voir l'une et l'autre.
    solver = _lot5_motif([(5, [(0, 0), (0, 4)])], [])
    before = _lot5_state(solver)
    assert solver._simple_coloring() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


def test_simple_coloring_skips_a_non_bipartite_component() -> None:
    # Pentagone de liens forts (trouve par enumeration, graine 27533) :
    # (3,4) - bloc (1,1) - (4,3) - ligne 4 - (4,8) - colonne 8 - (6,8) -
    # ligne 6 - (6,4) - colonne 4 - (3,4). Cinq liens : un etat sans solution,
    # que la regle ne colore pas.
    solver = _lot5_motif([(5, [(3, 4), (4, 3), (4, 8), (6, 4), (6, 8)])], [])
    liens = _forts(solver, 5)
    assert all(len(liens[x]) == 2 for x in liens), "chaque case porte deux liens"
    before = _lot5_state(solver)
    assert solver._simple_coloring() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


def test_simple_coloring_leaves_nothing_when_the_seer_is_out_of_sight() -> None:
    # Meme chaine que le temoin de double visibilite, sans la case (0,7) :
    # aucune case hors de la chaine ne voit les deux couleurs.
    solver = _lot5_motif([(5, [(0, 0), (1, 1), (1, 4), (0, 5)])], [])
    assert solver._simple_coloring() is None


def _coloriage_motif(rng: random.Random) -> tuple[InferenceSolver, int]:
    """Une valeur candidate dans 2 a 27 cases prises au hasard."""
    solver = _blank_solver()
    valeur = rng.randrange(1, 10)
    cells = [(r, c) for r in range(9) for c in range(9)]
    rng.shuffle(cells)
    _keep_only(solver, valeur, cells[:rng.randrange(2, 28)])
    return solver, valeur


def test_simple_coloring_find_each_elimination_of_its_scope() -> None:
    """Portee mesuree de ``_simple_coloring``. Sur chaque etat seme, la regle
    tire ssi une composante bipartite d'au moins trois cases porte un conflit
    ou une case de double visibilite ; le pas rendu elimine toute la couleur
    en conflit, ou toutes les cases de double visibilite, de sa composante.
    Semence fixee, portee bornee."""
    rng = random.Random(27533)
    fired = quiet = conflits_vus = 0
    for _ in range(400):
        solver, valeur = _coloriage_motif(rng)
        reference = _coloriage_reference(solver, valeur)
        attendu = [triplet for triplet in reference
                   if triplet[1][0] or triplet[1][1] or triplet[2]]
        step = copy.deepcopy(solver)._simple_coloring()
        assert (step is not None) == bool(attendu), (valeur, reference)
        if step is None:
            quiet += 1
            continue
        fired += 1
        assert all(v == valeur for (_, _, v) in step.eliminations), step.premises
        citees = set(_cells_of(step.premises))
        (composante, conflits, cibles), = [triplet for triplet in attendu
                                           if citees <= triplet[0]]
        eliminees = {(r, c) for (r, c, _) in step.eliminations}
        if "en conflit" in step.premises:
            k = 0 if "couleur 0 en conflit" in step.premises else 1
            conflits_vus += 1
            assert eliminees == conflits[k], step.premises
        else:
            assert eliminees == cibles, step.premises
    assert fired >= 100, "le controle doit rencontrer des etats ou la regle tire"
    assert quiet >= 40, "le controle doit rencontrer des etats sans elimination"
    assert conflits_vus >= 20, "le controle doit rencontrer des conflits de couleur"


# -- W-Wing ------------------------------------------------------------------


def _w_wing_solver(ones: list[_Cell], twos: list[_Cell],
                   wings: list[_Exact]) -> InferenceSolver:
    """1 n'est candidat que dans ``ones``, 2 que dans ``twos`` ; ``wings`` fixe
    les candidats exacts des deux ailes."""
    return _lot5_motif([(1, ones), (2, twos)], wings)


_WINGS: _Exact = [((0, 0), {1, 2}), ((1, 8), {1, 2})]


def test_w_wing_removes_the_other_value_from_cells_seeing_both_wings() -> None:
    # Ailes (0,0) et (1,8), qui ne se voient pas ; 1 n'a que deux positions en
    # ligne 3, (3,0) vue de la premiere aile et (3,8) vue de la seconde.
    # (0,8) voit les deux ailes et porte 2.
    solver = _w_wing_solver([(0, 0), (1, 8), (3, 0), (3, 8)],
                            [(0, 0), (1, 8), (0, 8)], _WINGS)
    before = _lot5_state(solver)
    step = solver._w_wing()
    assert step is not None and step.rule == "w_wing"
    assert step.premises == (
        "ailes (0,0) (1,8) portent [1, 2] ; lien fort sur 1 entre (3,0) "
        "(vu de la premiere aile) et (3,8) (vu de la seconde) : 2 elimine "
        "des cases visibles des deux ailes")
    assert step.eliminations == [(0, 8, 2)]
    assert all(solver.cands[r][c] == {1, 2} for r, c in [(0, 0), (1, 8)])
    assert 2 in solver.cands[0][0], "les ailes gardent leur paire"
    assert support(step.rule, step.premises, before) == 4


def test_w_wing_works_with_the_link_on_the_other_value() -> None:
    # Meme motif, les deux valeurs echangees : le lien porte 2, 1 sort.
    solver = _w_wing_solver([(0, 0), (1, 8), (0, 8)],
                            [(0, 0), (1, 8), (3, 0), (3, 8)], _WINGS)
    step = solver._w_wing()
    assert step is not None and step.eliminations == [(0, 8, 1)]
    assert "lien fort sur 2" in step.premises


def test_w_wing_leaves_seeing_wings_to_naked_pair() -> None:
    # Deux ailes qui se voient : le motif W-Wing est exclu ; la paire qu'elles
    # forment est nue, et c'est naked_pair (jouee plus tot) qui tire.
    solver = _w_wing_solver([(0, 0), (0, 8), (0, 4)], [(0, 0), (0, 8)],
                            [((0, 0), {1, 2}), ((0, 8), {1, 2})])
    assert solver._w_wing() is None
    step = solver._naked_pair()
    assert step is not None and step.rule == "naked_pair"
    assert step.eliminations == [(0, 4, 1)]


def test_w_wing_requires_a_link_outside_the_wings() -> None:
    # Les deux seules positions de 1 d'une unite sont une aile et une case
    # qu'elle voit : l'aile peut valoir 1, l'autre n'est pas forcee a valoir 2.
    solver = _w_wing_solver([(0, 0), (1, 8), (3, 8)],
                            [(0, 0), (1, 8), (0, 8)], _WINGS)
    before = _lot5_state(solver)
    assert solver._w_wing() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


def test_w_wing_requires_each_wing_to_see_one_end() -> None:
    # (3,4) n'est vue que de la premiere aile : (1,8) ne la voit pas.
    solver = _w_wing_solver([(0, 0), (1, 8), (3, 0), (3, 4)],
                            [(0, 0), (1, 8), (0, 8)], _WINGS)
    assert solver._w_wing() is None
    assert 2 in solver.cands[0][8], "aucune elimination ne doit survenir"


def test_w_wing_requires_a_two_position_unit() -> None:
    # Trois positions de 1 en ligne 3 : pas de lien fort.
    solver = _w_wing_solver([(0, 0), (1, 8), (3, 0), (3, 4), (3, 8)],
                            [(0, 0), (1, 8), (0, 8)], _WINGS)
    assert solver._w_wing() is None
    assert 2 in solver.cands[0][8], "aucune elimination ne doit survenir"


def test_w_wing_requires_the_same_pair_on_both_wings() -> None:
    solver = _w_wing_solver([(0, 0), (1, 8), (3, 0), (3, 8)],
                            [(0, 0), (1, 8), (0, 8)],
                            [((0, 0), {1, 2}), ((1, 8), {1, 3})])
    assert solver._w_wing() is None
    assert 2 in solver.cands[0][8], "aucune elimination ne doit survenir"


def test_w_wing_is_silent_without_a_target() -> None:
    # Motif complet, mais aucune case voyant les deux ailes ne porte 2.
    solver = _w_wing_solver([(0, 0), (1, 8), (3, 0), (3, 8)],
                            [(0, 0), (1, 8)], _WINGS)
    before = _lot5_state(solver)
    assert solver._w_wing() is None
    assert _lot5_state(solver) == before, "aucune elimination ne doit survenir"


def _w_wing_motif(rng: random.Random) -> InferenceSolver:
    """Deux a six ailes de la meme paire ; ailleurs, la premiere valeur de la
    paire est souvent absente (des unites a deux positions en decoulent)."""
    solver = _blank_solver()
    a, b = sorted(rng.sample(range(1, 10), 2))
    cells = [(r, c) for r in range(9) for c in range(9)]
    rng.shuffle(cells)
    ailes = cells[:rng.randrange(2, 7)]
    for (r, c) in ailes:
        solver.cands[r][c] = {a, b}
    for (r, c) in cells[len(ailes):]:
        if rng.random() < 0.75:
            solver.cands[r][c].discard(a)
        if rng.random() < 0.25:
            solver.cands[r][c].discard(b)
    return solver


def test_w_wing_find_each_elimination_of_its_scope() -> None:
    """Portee mesuree de ``_w_wing``. Sur chaque etat seme, la regle tire ssi
    un motif de la reference exhaustive a une cible ; le pas rendu est l'un de
    ces motifs et retire l'autre valeur de toutes ses cibles. Semence fixee,
    portee bornee."""
    rng = random.Random(27533)
    fired = quiet = 0
    for _ in range(400):
        solver = _w_wing_motif(rng)
        reference = _w_wing_reference(solver)
        attendus = [motif for motif in reference if motif[5]]
        step = copy.deepcopy(solver)._w_wing()
        assert (step is not None) == bool(attendus), reference
        if step is None:
            quiet += 1
            continue
        fired += 1
        lien, autre = (int(x) for x in _LIEN_RE.search(step.premises).groups())
        w1, w2, a, b = _cells_of(step.premises)
        eliminees = {(r, c) for (r, c, _) in step.eliminations}
        candidats = [m for m in attendus if m[:5] == (w1, w2, a, b, lien)]
        assert len(candidats) == 1, (step.premises, candidats)
        motif = candidats[0]
        assert autre != lien and next(iter(solver.cands[w1[0]][w1[1]] - {lien})) == autre
        assert all(v == autre for (_, _, v) in step.eliminations), step.premises
        assert eliminees == motif[5], step.premises
    assert fired >= 100, "le controle doit rencontrer des etats ou la regle tire"
    assert quiet >= 40, "le controle doit rencontrer des etats sans elimination"


# -- garde d'integration sur les grilles reelles -----------------------------


def test_lot7_corpus_oracle_and_coverage() -> None:
    """Ordre courant : les traces des trois corpus generes restent acceptees
    par l'oracle, la couverture ne recule pas (mesure #27533 lot 7 : 10, 9 et
    9 grilles sur dix, comme au lot 6) ; ni le coloriage ni le W-Wing n'y
    tirent."""
    fired: set[str] = set()
    for name, minimum in (("Sudoku_gen_facile.txt", 10),
                          ("Sudoku_gen_moyen.txt", 9),
                          ("Sudoku_gen_difficile.txt", 9)):
        rows = measure_coverage(_load(name, 10))
        assert len(rows) == 10
        assert all(row.trace_accepted for row in rows), name
        assert sum(row.solved_by_inference for row in rows) >= minimum, name
        for row in rows:
            fired.update(row.rules_used)
    assert not fired & {"simple_coloring", "w_wing"}, (
        "les deux regles du lot 7 ne tirent pas sur les corpus generes (mesure)")


def test_lot7_wing_fires_on_pilot_grids_and_the_oracle_accepts() -> None:
    """Grilles reelles (mesure #27533 lot 7) : sur le Top95, le W-Wing tire
    cinq pas, sur les grilles 31, 51, 64, 84 et 86, et le coloriage aucun --
    jouee apres la chaine X, chaque elimination qu'il trouverait est deja
    faite. Les traces sont acceptees."""
    wings: list[tuple[int, Step]] = []
    solved = accepted = 0
    historical_rules = tuple(rule for rule in InferenceSolver.RULE_ORDER
                             if rule not in {"aic", "als_xz", "sue_de_coq"})
    for index, puzzle in enumerate(_load("Sudoku_top95.txt")):
        trace = InferenceSolver(puzzle).solve(rules=historical_rules)
        solved += trace.solved
        accepted += verify_trace(trace).accepted
        assert not any(step.rule == "simple_coloring" for step in trace.steps)
        wings += [(index, step) for step in trace.steps if step.rule == "w_wing"]
    assert accepted == 95
    assert solved >= 48
    assert [index for index, _ in wings] == [31, 51, 64, 84, 86]
    assert wings[0][1].premises == (
        "ailes (0,8) (4,5) portent [7, 9] ; lien fort sur 9 entre (5,8) "
        "(vu de la premiere aile) et (5,3) (vu de la seconde) : 7 elimine "
        "des cases visibles des deux ailes")
    assert wings[0][1].eliminations == [(4, 8, 7)]


# ---------------------------------------------------------------------------
# 5. Document de trace (#27214 SG1) : format durable et verification de
#    derivation -- etat avant/apres par etape, fidelite de la regle nommee,
#    revendication terminale verifiee.
# ---------------------------------------------------------------------------


def _stalled_trace() -> Trace:
    """Trace terminale ``stalled`` sur une grille du corpus (solveur neuf)."""
    for corpus in ("Sudoku_gen_moyen.txt", "Sudoku_gen_difficile.txt", "Sudoku_hardest.txt"):
        for puzzle in _load(corpus):
            trace = InferenceSolver(puzzle).solve()
            if trace.stalled and not trace.solved:
                return trace
    pytest.fail("aucune grille du corpus selectionne ne produit une trace bloquee")


def _solved_document() -> dict:
    trace = InferenceSolver(EASY).solve()
    assert trace.solved
    return to_document(trace)


def _stalled_document() -> dict:
    return to_document(_stalled_trace())


def _unjustified_elimination(doc: dict) -> tuple[int, int, int] | None:
    """Candidat vivant apres les placements du dernier pas, faux selon la solution.

    L'elimination cherchee est VRAIE (le candidat n'est pas la valeur de la
    solution) mais aucune regle nommee ne la produit : l'oracle de soundness
    l'accepte, la fidelite de derivation doit la rejeter.
    """
    last = doc["steps"][-1]
    solver = InferenceSolver(last["grid_before"])
    solver.puzzle = doc["puzzle"]
    solver.cands = candidates_from_snapshot(last["candidates_before"])
    for (r, c, v) in last["placements"]:
        solver._place(r, c, v)
    sol = _solution(doc["puzzle"])
    declared = {tuple(e) for e in last["eliminations"]}
    for r in range(9):
        for c in range(9):
            if solver.grid[r][c] != 0:
                continue
            for v in sorted(solver.cands[r][c]):
                if v == sol[r * 9 + c]:
                    continue
                if (r, c, v) in declared:
                    continue
                return (r, c, v)
    return None


def test_document_roundtrip_json_and_acceptance():
    doc = _solved_document()
    reloaded = json.loads(json.dumps(doc))
    assert reloaded == doc
    assert doc["format"] == FORMAT and doc["version"] == VERSION
    assert doc["status"] == STATUS_SOLVED
    assert doc["steps"], "une trace resolue porte au moins une etape"
    verdict = verify_document(reloaded)
    assert verdict.accepted, verdict.reasons
    assert verdict.n_steps == len(doc["steps"])
    assert verdict.n_bad == 0
    # le document se relit, puis se regenerer a l'identique depuis la Trace
    assert to_document(from_document(reloaded), doc["rule_order"]) == reloaded


def test_document_stalled_claim_is_verified():
    doc = _stalled_document()
    assert doc["status"] == STATUS_STALLED
    verdict = verify_document(doc)
    assert verdict.accepted, verdict.reasons


def test_document_pins_state_before_each_step():
    doc = _stalled_document()
    first = doc["steps"][0]
    assert first["grid_before"] == doc["puzzle"]
    assert len(first["candidates_before"]) == 9
    assert all(len(row) == 9 for row in first["candidates_before"])
    # chaque etape part de l'etat que la precedente laisse derriere elle
    for previous, current in zip(doc["steps"], doc["steps"][1:]):
        assert current["grid_before"] == previous["grid_after"]


def test_unjustified_true_elimination_orphan_of_its_rule_is_rejected():
    doc = _stalled_document()
    target = _unjustified_elimination(doc)
    assert target is not None, "un candidat vivant faux doit exister en fin de trace"
    r, c, v = target
    doc["steps"][-1]["eliminations"].append([r, c, v])
    # l'oracle de soundness accepte : l'elimination est vraie
    assert verify_trace(from_document(doc)).accepted
    # la fidelite de derivation la rejette : aucune regle nommee ne la produit
    verdict = verify_document(doc)
    assert not verdict.accepted
    assert verdict.continuity_ok
    assert not verdict.fidelity_ok
    assert any("fidelite" in reason for reason in verdict.reasons)


def test_document_rejects_misnamed_rule():
    doc = _solved_document()
    # regle mesuree comme ne tirant jamais sur le corpus de #27533
    doc["steps"][0]["rule"] = "avoidable_rectangle"
    verdict = verify_document(doc)
    assert not verdict.accepted
    assert not verdict.fidelity_ok
    assert verdict.continuity_ok
    assert any("ne tire pas" in reason for reason in verdict.reasons)


def test_document_rejects_broken_state_chain():
    doc = _stalled_document()
    assert len(doc["steps"]) >= 3
    del doc["steps"][1]
    for position, item in enumerate(doc["steps"]):
        item["index"] = position
    verdict = verify_document(doc)
    assert not verdict.accepted
    assert not verdict.continuity_ok
    assert any("continuite" in reason for reason in verdict.reasons)


def test_document_rejects_incoherent_grid_after():
    doc = _solved_document()
    grid = list(doc["steps"][0]["grid_after"])
    position = next(i for i, ch in enumerate(grid) if ch != "0")
    grid[position] = str((int(grid[position]) % 9) + 1)
    doc["steps"][0]["grid_after"] = "".join(grid)
    verdict = verify_document(doc)
    assert not verdict.accepted
    assert not verdict.continuity_ok


def test_document_rejects_altered_candidates_before():
    doc = _stalled_document()
    assert len(doc["steps"]) >= 2
    step = doc["steps"][1]
    target = None
    for r in range(9):
        for c in range(9):
            if step["grid_before"][r * 9 + c] != "0":
                continue
            present = set(step["candidates_before"][r][c])
            missing = [v for v in range(1, 10) if v not in present]
            if missing:
                target = (r, c, missing[0])
                break
        if target:
            break
    assert target is not None
    r, c, v = target
    step["candidates_before"][r][c] = sorted(set(step["candidates_before"][r][c]) | {v})
    verdict = verify_document(doc)
    assert not verdict.accepted
    assert not verdict.continuity_ok


def test_document_rejects_false_stalled_claim_on_truncated_trace():
    doc = _solved_document()
    del doc["steps"][-1]
    doc["status"] = STATUS_STALLED
    verdict = verify_document(doc)
    assert not verdict.accepted
    assert not verdict.terminal_ok
    assert any("stalled" in reason for reason in verdict.reasons)


def test_document_rejects_solved_claim_on_incomplete_grid():
    doc = _stalled_document()
    doc["status"] = STATUS_SOLVED
    verdict = verify_document(doc)
    assert not verdict.accepted
    assert not verdict.terminal_ok


def test_document_rejects_bad_version_and_format():
    doc = _solved_document()
    bad_version = copy.deepcopy(doc)
    bad_version["version"] = VERSION + 1
    verdict = verify_document(bad_version)
    assert not verdict.accepted and not verdict.schema_ok
    bad_format = copy.deepcopy(doc)
    bad_format["format"] = "autre.format"
    verdict = verify_document(bad_format)
    assert not verdict.accepted and not verdict.schema_ok


def test_document_generator_refuses_impossible_effect():
    trace = InferenceSolver(EASY).solve()
    r, c = next((r, c) for r in range(9) for c in range(9)
                if trace.puzzle[r * 9 + c] != "0")
    bad = copy.deepcopy(trace)
    bad.steps[0].placements = [(r, c, 5)]
    with pytest.raises(ValueError) as excinfo:
        to_document(bad)
    assert "deja remplie" in str(excinfo.value)


def test_document_generator_refuses_non_terminal_trace():
    trace = InferenceSolver(EASY).solve(max_steps=1)
    assert not trace.solved and not trace.stalled
    with pytest.raises(ValueError) as excinfo:
        to_document(trace)
    assert "non terminale" in str(excinfo.value)


# ---------------------------------------------------------------------------
# Couverture auditable depuis les documents verifies (SG2 de #27214)
# ---------------------------------------------------------------------------


def _corpus_documents(n: int = 3) -> list[tuple[str, dict]]:
    """Documents terminaux de n grilles faciles, chacun avec sa strate."""
    out = []
    for puzzle in _load("Sudoku_gen_facile.txt", n):
        trace = InferenceSolver(puzzle).solve()
        out.append(("facile", to_document(trace)))
    return out


def test_coverage_counts_only_verified_documents():
    entries = [coverage_entry(stratum, doc)
               for stratum, doc in _corpus_documents(2)]
    report = coverage_report(entries)
    assert report["format"] == COVERAGE_FORMAT
    assert report["version"] == COVERAGE_VERSION
    assert report["totals"]["documents"] == 2
    assert report["totals"]["accepted"] == 2
    assert report["totals"]["refused"] == 0
    assert report["totals"]["steps"] == sum(e.verdict.n_steps for e in entries)
    assert report["totals"]["solved"] + report["totals"]["stalled"] == 2
    # chaque pas compte une regle : le total par regle egale les pas acceptes
    assert sum(sum(cells.values())
               for cells in report["by_rule"].values()) == report["totals"]["steps"]
    assert json.loads(json.dumps(report)) == report


def test_coverage_drops_tampered_document_fail_closed():
    # base stalled : une grille resolue n'a plus de candidat vivant a salir
    good = _stalled_document()
    bad = copy.deepcopy(good)
    target = _unjustified_elimination(bad)
    assert target is not None, "un candidat vivant faux doit exister en fin de trace"
    r, c, v = target
    bad["steps"][-1]["eliminations"].append([r, c, v])

    accepted = coverage_entry("facile", good)
    refused = coverage_entry("facile", bad)
    assert accepted.accepted and not refused.accepted
    assert refused.rules_used == {}

    report = coverage_report([accepted, refused])
    assert report["totals"]["accepted"] == 1
    assert report["totals"]["refused"] == 1
    # le document refuse ne compte AUCUN pas : le total est celui du seul accepte
    assert report["totals"]["steps"] == accepted.verdict.n_steps
    assert sum(sum(cells.values())
               for cells in report["by_rule"].values()) == accepted.verdict.n_steps
    assert len(report["refused"]) == 1
    assert any("fidelite" in reason for reason in report["refused"][0]["reasons"])


def test_coverage_names_residual_grids():
    stalled = _stalled_document()
    report = coverage_report([coverage_entry("facile", _solved_document()),
                              coverage_entry("moyen", stalled)])
    assert report["totals"]["solved"] == 1 and report["totals"]["stalled"] == 1
    assert [row["puzzle"] for row in report["residual"]] == [stalled["puzzle"]]
    assert [row["stratum"] for row in report["residual"]] == ["moyen"]
    assert report["residual"][0]["steps"] == len(stalled["steps"])


def test_coverage_lists_rules_never_fired():
    doc = _solved_document()
    report = coverage_report([coverage_entry("facile", doc)])
    used = {item["rule"] for item in doc["steps"]}
    assert set(report["rules_never_fired"]) == set(report["rule_order"]) - used
    for rule in report["rules_never_fired"]:
        assert sum(report["by_rule"][rule].values()) == 0


def test_coverage_rejects_mixed_rule_orders():
    doc = _solved_document()
    other = copy.deepcopy(doc)
    other["rule_order"] = list(reversed(doc["rule_order"]))
    entries = [coverage_entry("a", doc), coverage_entry("a", other)]
    with pytest.raises(ValueError) as excinfo:
        coverage_report(entries)
    assert "rule_order" in str(excinfo.value)


def test_coverage_rejects_step_rule_outside_reference_order():
    doc = copy.deepcopy(_solved_document())
    first_rule = doc["steps"][0]["rule"]
    narrow = [rule for rule in doc["rule_order"] if rule != first_rule]
    doc["rule_order"] = narrow
    entry = coverage_entry("a", doc)
    assert entry.accepted
    with pytest.raises(ValueError) as excinfo:
        coverage_report([entry], rule_order=narrow)
    assert first_rule in str(excinfo.value)


def test_coverage_matches_measure_coverage_on_same_puzzles():
    docs = [to_document(InferenceSolver(puzzle).solve())
            for puzzle in _load("Sudoku_gen_facile.txt", 2)]
    report = coverage_report([coverage_entry("facile", doc) for doc in docs])
    assert report["totals"]["refused"] == 0
    rows = measure_coverage([doc["puzzle"] for doc in docs])
    expected: dict[str, int] = {}
    for row in rows:
        for rule, count in row.rules_used.items():
            expected[rule] = expected.get(rule, 0) + count
    got = {rule: sum(cells.values())
           for rule, cells in report["by_rule"].items()
           if sum(cells.values())}
    assert got == expected


def test_coverage_entry_rejects_blank_stratum():
    with pytest.raises(ValueError) as excinfo:
        coverage_entry("", _solved_document())
    assert "strate" in str(excinfo.value)


def _refused_documents() -> list[dict]:
    """Deux documents que la verification refuse, par deux contrôles distincts.

    Le premier n'a même pas de grille (schéma) ; le second a un schéma valide
    mais revendique ``stalled`` sur une grille pleine (revendication terminale).
    """
    wrong_status = _solved_document()
    wrong_status["status"] = STATUS_STALLED
    return [{}, wrong_status]


def test_coverage_reports_a_fully_refused_corpus():
    entries = [coverage_entry("facile", doc) for doc in _refused_documents()]
    assert not any(entry.accepted for entry in entries)
    report = coverage_report(entries)
    assert report["totals"] == {"documents": 2, "accepted": 0, "refused": 2,
                                "solved": 0, "stalled": 0, "steps": 0}
    assert report["rule_order"] == []
    assert report["by_rule"] == {}
    assert report["rules_never_fired"] == []
    assert report["accepted_documents"] == []
    assert report["residual"] == []
    assert [row["position"] for row in report["refused"]] == [0, 1]
    assert all(row["reasons"] for row in report["refused"])
    assert json.loads(json.dumps(report)) == report
    # le tableau se lit aussi : en-tête, ligne de totaux, refusés nommés
    text = render_coverage(report)
    assert text.startswith("| Regle |")
    assert "acceptes 0 ; refuses 2" in text
    assert "<sans puzzle>" in text


def test_coverage_keeps_failing_when_an_accepted_document_contradicts_the_order():
    # le refus d'un corpus entier ne doit pas désarmer le garde fail-closed
    good = _solved_document()
    other = copy.deepcopy(good)
    other["rule_order"] = list(reversed(good["rule_order"]))
    with pytest.raises(ValueError) as excinfo:
        coverage_report([coverage_entry("facile", good),
                         coverage_entry("facile", other)])
    assert "rule_order melange" in str(excinfo.value)


def test_coverage_ignores_the_rule_order_of_a_refused_document():
    # un document refusé en tête de corpus : l'ordre vient du premier ACCEPTÉ
    good = _solved_document()
    bad = _refused_documents()[1]
    bad["rule_order"] = list(reversed(good["rule_order"]))
    refused = coverage_entry("facile", bad)
    assert not refused.accepted
    report = coverage_report([refused, coverage_entry("facile", good)])
    assert report["rule_order"] == good["rule_order"]
    assert report["totals"]["accepted"] == 1
    assert report["totals"]["refused"] == 1


def test_coverage_lists_every_document_once_at_its_position():
    entries = [coverage_entry("facile", _solved_document()),
               coverage_entry("moyen", {}),
               coverage_entry("moyen", _stalled_document())]
    report = coverage_report(entries)
    assert report["source_sha256"] is None
    assert len(report["accepted_documents"]) == report["totals"]["accepted"] == 2
    assert len(report["refused"]) == report["totals"]["refused"] == 1
    # corpus entier : chaque document une fois, à sa position d'entrée
    assert sorted(row["position"] for row in
                  report["accepted_documents"] + report["refused"]) == [0, 1, 2]
    assert [(row["position"], row["puzzle"]) for row in report["refused"]] == [
        (1, "")]
    # les grilles résiduelles sont les documents acceptés non résolus
    assert all(row in report["accepted_documents"] for row in report["residual"])
    assert [row["position"] for row in report["residual"]] == [2]


def test_coverage_cli_records_the_source_hash_and_renders_markdown(tmp_path, capsys):
    good = _solved_document()
    corpus = tmp_path / "corpus.json"
    corpus.write_text(json.dumps({"entries": [
        {"stratum": "facile", "document": good}]}), encoding="utf-8")
    expected = hashlib.sha256(corpus.read_bytes()).hexdigest()

    assert trace_document_main(["--coverage", str(corpus)]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["source_sha256"] == expected
    assert [row["puzzle"] for row in report["accepted_documents"]] == [good["puzzle"]]

    assert trace_document_main(["--render", str(corpus)]) == 0
    text = capsys.readouterr().out
    assert text.startswith("| Regle |")
    assert f"sha256 {expected}" in text

    # corpus refusé en entier : le rapport sort quand même, l'échec reste le signal
    refused = tmp_path / "refused.json"
    refused.write_text(json.dumps([{"stratum": "facile", "document": {}}]),
                       encoding="utf-8")
    assert trace_document_main(["--coverage", str(refused)]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report["totals"]["refused"] == 1
    assert report["rule_order"] == []
    assert report["source_sha256"] == hashlib.sha256(refused.read_bytes()).hexdigest()


def test_trace_document_cli_runs_as_a_script(tmp_path):
    # invocation reelle, hors pytest : ni sys.path ni cwd ne portent le module
    document = tmp_path / "trace.json"
    document.write_text(json.dumps(_solved_document()), encoding="utf-8")
    corpus = tmp_path / "corpus.json"
    corpus.write_text(json.dumps([{"stratum": "facile",
                                   "document": _solved_document()}]), encoding="utf-8")
    script = str(_SUDOKU / "scripts" / "trace_document.py")
    env = {key: value for key, value in os.environ.items()
           if key not in ("PYTHONPATH", "PYTHONHOME", "PYTHONSAFEPATH")}

    def call(*argv: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, script, *argv], cwd=tmp_path, env=env,
                              capture_output=True, text=True, encoding="utf-8",
                              errors="replace")

    verified = call("--verify", str(document))
    assert verified.returncode == 0, verified.stderr
    assert verified.stdout.startswith("ACCEPTE :")

    covered = call("--coverage", str(corpus))
    assert covered.returncode == 0, covered.stderr
    report = json.loads(covered.stdout)
    assert report["source_sha256"] == hashlib.sha256(corpus.read_bytes()).hexdigest()

    rendered = call("--render", str(corpus))
    assert rendered.returncode == 0, rendered.stderr
    assert rendered.stdout.startswith("| Regle |")


def test_coverage_render_shows_every_rule_and_the_never_fired_line():
    report = coverage_report([coverage_entry("facile", _solved_document())])
    text = render_coverage(report)
    assert text.startswith("| Regle |")
    for rule in report["rule_order"]:
        assert f"`{rule}`" in text
    assert "première applicable dans `RULE_ORDER`" in text
    if report["rules_never_fired"]:
        assert "ne tirent dans aucun document accepté" in text


# -- lot 11 (#27533) : rectangle vide -----------------------------------------


def test_empty_rectangle_removes_the_value_at_the_far_corner() -> None:
    """Cas colonne : dans le bloc (0,0), 5 n'a de places qu'en ligne 0 et en
    colonne 2, et le coin (0,2) n'en porte pas. La colonne 5 a deux places :
    le pivot (0,5) est sur la ligne du coin, l'autre extremite (7,5) est hors
    du bloc. (7,2) voit (7,5) et ferme la colonne 2 : il ne porte pas 5.
    Une troisieme place en ligne 7, (7,8), empeche le lien fort que cette
    ligne formerait sinon, lequel conclurait aussi sur (0,5) : la sculpture ne
    porte qu'un motif."""
    solver = _blank_solver()
    _keep_only(solver, 5, [(0, 0), (0, 1), (1, 2), (2, 2),   # places du bloc
                           (0, 5), (7, 5),                    # lien fort, colonne 5
                           (7, 2),                           # cible
                           (7, 8)])                          # pas de lien fort en ligne 7
    before = _lot5_state(solver)
    step = solver._empty_rectangle()
    assert step is not None and step.rule == "empty_rectangle"
    assert step.eliminations == [(7, 2, 5)]
    assert step.premises == (
        "rectangle vide de coin (0,2) et lien fort de colonne 5 entre (0,5) "
        "et (7,5) : 5 elimine en (7,2)")
    assert support(step.rule, step.premises, before) == 4
    for (r, c) in [(0, 0), (0, 1), (1, 2), (2, 2), (0, 5), (7, 5)]:
        assert 5 in solver.cands[r][c], "les cases du motif restent candidates"


def test_empty_rectangle_transposed_reads_a_strong_link_in_a_row() -> None:
    """Cas ligne, transpose du precedent : dans le bloc (0,0), 5 n'a de places
    qu'en colonne 0 et en ligne 2, coin (2,0) libre ; la ligne 5 a deux places,
    le pivot (5,0) est sur la colonne du coin, (5,7) en est l'autre extremite ;
    (2,7) ne porte pas 5. Une troisieme place en colonne 7, (8,7), empeche le
    lien fort que cette colonne formerait sinon, lequel conclurait aussi sur
    (5,0)."""
    solver = _blank_solver()
    _keep_only(solver, 5, [(0, 0), (1, 0), (2, 1), (2, 2),   # places du bloc
                           (5, 0), (5, 7),                    # lien fort, ligne 5
                           (2, 7),                           # cible
                           (8, 7)])                          # pas de lien fort en colonne 7
    before = _lot5_state(solver)
    step = solver._empty_rectangle()
    assert step is not None and step.rule == "empty_rectangle"
    assert step.eliminations == [(2, 7, 5)]
    assert step.premises == (
        "rectangle vide de coin (2,0) et lien fort de ligne 5 entre (5,0) "
        "et (5,7) : 5 elimine en (2,7)")
    assert support(step.rule, step.premises, before) == 4


def test_empty_rectangle_silent_when_the_target_lies_in_the_block() -> None:
    """Temoin negatif : l'autre extremite (2,5) est dans la bande du bloc, la
    cible (2,2) tombe donc dans le bloc -- et c'est elle-meme une place de 5.
    Vraie, elle fournit la place du bloc et rien ne se contredit ; la regle
    conclut rien, le candidat reste."""
    solver = _blank_solver()
    _keep_only(solver, 5, [(0, 0), (0, 1), (1, 2), (2, 2), (0, 5), (2, 5)])
    assert solver._empty_rectangle() is None
    assert 5 in solver.cands[2][2], "aucune elimination ne doit survenir"


def test_empty_rectangle_silent_without_a_strong_link_on_the_corner_line() -> None:
    """Temoin negatif : sans paire conjuguee sur la ligne du coin (5 n'a qu'une
    place en colonne 5), ou quand aucune extremite n'est sur cette ligne
    ((4,5) et (7,5)), le motif ne conclut rien."""
    for cells in ([(0, 0), (0, 1), (1, 2), (2, 2), (0, 5), (7, 2)],
                  [(0, 0), (0, 1), (1, 2), (2, 2), (4, 5), (7, 5), (7, 2)]):
        solver = _blank_solver()
        _keep_only(solver, 5, cells)
        assert solver._empty_rectangle() is None
        assert 5 in solver.cands[7][2], "aucune elimination ne doit survenir"


def test_lot11_fires_on_a_pilot_grid_and_the_oracle_accepts() -> None:
    """Grille reelle (mesure #27533 lot 11) : la 19e grille du Top95 porte deux
    pas du meme motif, le coin (0,8) et un lien fort en colonne 0 dont le
    pivot (0,0) est sur la ligne du coin -- la valeur sort de (5,8), pour 1
    puis pour 4. La grille se resout ensuite ; sans le rectangle vide, elle ne
    se resout pas. C'est la seule du corpus que le lot 11 ajoute au lot 10."""
    puzzle = _load("Sudoku_top95.txt", 19)[18]
    trace = InferenceSolver(puzzle).solve()
    assert trace.solved
    assert verify_trace(trace).accepted
    steps = [step for step in trace.steps if step.rule == "empty_rectangle"]
    assert len(steps) == 2
    assert [step.premises for step in steps] == [
        "rectangle vide de coin (0,8) et lien fort de colonne 0 entre (0,0) "
        "et (5,0) : 1 elimine en (5,8)",
        "rectangle vide de coin (0,8) et lien fort de colonne 0 entre (0,0) "
        "et (5,0) : 4 elimine en (5,8)"]
    assert [step.eliminations for step in steps] == [[(5, 8, 1)], [(5, 8, 4)]]
    # ALS-XZ, arrivee apres, ferme aussi cette grille : frontiere figee sans elle.
    without = tuple(r for r in InferenceSolver.RULE_ORDER
                    if r not in {"empty_rectangle", "als_xz", "sue_de_coq"})
    assert not InferenceSolver(puzzle).solve(rules=without).solved


def test_lot11_pilot_grids_oracle_and_coverage() -> None:
    """Garde d'integration du lot 11 (mesure du 07/12, lot 10 sous-jacent) :
    sur les six corpus, toutes les traces restent acceptees par l'oracle. Le
    rectangle vide tire 8 pas, sur le seul corpus ou il s'applique une fois les
    fish a ailerons en place : le Top95, grilles 18, 19, 28, 47, 64 et 88, ou
    la couverture passe de 50 a 51 grilles sur 95. Joue avant les ailes et les
    chaines, il prive ``x_chain`` d'un pas (3 -> 2) et ``remote_pairs`` de son
    dernier (1 -> 0) sur les 186 grilles distinctes du pilote (meme mesure)."""
    fired: dict[str, list[int]] = {}
    for name in ("Sudoku_gen_facile.txt", "Sudoku_gen_moyen.txt",
                 "Sudoku_gen_difficile.txt", "Sudoku_Easy51.txt",
                 "Sudoku_hardest.txt", "Sudoku_top95.txt"):
        rows = measure_coverage(_load(name))
        assert all(row.trace_accepted for row in rows), name
        fired[name] = [i for i, row in enumerate(rows)
                       if row.rules_used.get("empty_rectangle")]
    assert {name: grids for name, grids in fired.items() if grids} == {
        "Sudoku_top95.txt": [18, 19, 28, 47, 64, 88]}
    top = measure_coverage(_load("Sudoku_top95.txt"))
    assert sum(row.solved_by_inference for row in top) >= 51, (
        "couverture Top95 : >= 51/95 apres le lot 11 (50 au lot 10)")
    assert sum(row.rules_used.get("empty_rectangle", 0) for row in top) == 8
    hard = measure_coverage(_load("Sudoku_gen_difficile.txt"))
    assert sum(row.solved_by_inference for row in hard) >= 9, (
        "couverture difficile : >= 9/10 (garde du lot 6 preservee)")


def _bug_witness_state() -> InferenceSolver:
    """Grille generee sous unicite : etat avant le 39e pas historique."""
    puzzle = "058060200000021000030070500941000000000002000500010609600300000010000807400000030"
    solver = InferenceSolver(puzzle)
    assert len(solver.solve(max_steps=38).steps) == 38
    return solver


def test_bug_plus_one_generated_unique_witness() -> None:
    solver = _bug_witness_state()
    step = solver._bug_plus_one()
    assert step is not None
    assert step.placements == [(6, 8, 2)]
    trace = InferenceSolver(solver.puzzle).solve(max_steps=38)
    trace.steps.append(step)
    assert verify_trace(trace).accepted


def test_bug_plus_one_rejects_two_triples_without_mutation() -> None:
    import copy

    solver = _bug_witness_state()
    row, col = next((r, c) for r in range(9) for c in range(9)
                    if len(solver.cands[r][c]) == 2)
    solver.cands[row][col].add(next(v for v in range(1, 10)
                                   if v not in solver.cands[row][col]))
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._bug_plus_one() is None
    assert (solver.grid, solver.cands) == before


def test_bug_plus_one_rejects_wrong_unit_counts_without_mutation() -> None:
    import copy

    solver = _bug_witness_state()
    row, col = next((r, c) for r in range(9) for c in range(9)
                    if len(solver.cands[r][c]) == 2)
    solver.cands[row][col] = {8, 9} if solver.cands[row][col] != {8, 9} else {1, 2}
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._bug_plus_one() is None
    assert (solver.grid, solver.cands) == before


def test_xor_coloring_real_stalled_witness() -> None:
    """Temoin multi-chiffres : les 29 regles anterieures sont bloquees."""
    import copy

    puzzle = "...92......68.3...19..7...623..4.1....1...7....8.3..297...8..91...5.72......64..."
    solver = InferenceSolver(puzzle)
    historical_rules = tuple(rule for rule in solver.RULE_ORDER
                             if rule not in {"xor_coloring", "aic", "als_xz",
                                             "sue_de_coq"})
    trace = solver.solve(rules=historical_rules)
    assert len(trace.steps) == 31 and trace.stalled
    expected_grid, expected_cands = copy.deepcopy((solver.grid, solver.cands))
    expected_cands[3][7].remove(8)
    step = solver._xor_coloring()
    assert step is not None
    assert step.eliminations == [(3, 7, 8)]
    assert (solver.grid, solver.cands) == (expected_grid, expected_cands)
    # L'oracle controle les valeurs, pas la fidelite de la derivation ;
    # les 29 regles precedentes incluent des deductions par unicite.
    step.index = len(trace.steps)
    trace.steps.append(step)
    assert verify_trace(trace).accepted


def test_xor_coloring_odd_cycle_does_not_mutate() -> None:
    """Un cycle XOR impair ne certifie pas la dichotomie des couleurs."""
    solver = InferenceSolver("." * 81)
    solver.cands = [[set() for _ in range(9)] for _ in range(9)]
    solver.cands[0][0] = {1}
    solver.cands[0][1] = {1, 2}
    solver.cands[1][0] = {1, 2}
    solver.cands[1][2] = {1, 3, 4}
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._xor_coloring() is None
    assert (solver.grid, solver.cands) == before


def test_xor_coloring_no_links_does_not_mutate() -> None:
    import copy

    solver = InferenceSolver("." * 81)
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._xor_coloring() is None
    assert (solver.grid, solver.cands) == before


def test_xor_coloring_single_link_has_no_target() -> None:
    import copy

    solver = InferenceSolver("." * 81)
    solver.cands = [[set() for _ in range(9)] for _ in range(9)]
    solver.cands[0][0] = {1, 2}
    before = copy.deepcopy(solver.cands)
    assert solver._xor_coloring() is None
    assert solver.cands == before


@pytest.mark.parametrize("rule", [
    "naked_single", "hidden_single", "naked_pair", "naked_quad",
    "hidden_triple", "hidden_quad", "pointing_pair", "jellyfish",
    "finned_swordfish",
])
def test_full_candidates_do_not_trigger_rule(rule: str) -> None:
    solver = _blank_solver()
    before = copy.deepcopy((solver.grid, solver.cands))
    assert getattr(solver, "_" + rule)() is None
    assert (solver.grid, solver.cands) == before


def test_naked_single_isolated_placement() -> None:
    solver = _blank_solver()
    solver.cands[0][0] = {5}
    step = solver._naked_single()
    assert step is not None and step.rule == "naked_single"
    assert step.placements == [(0, 0, 5)]
    assert solver.grid[0][0] == 5
    assert 5 not in solver.cands[0][1]
    assert 5 in solver.cands[4][4]


def test_hidden_single_isolated_placement() -> None:
    solver = _blank_solver()
    for col in range(1, 9):
        solver.cands[0][col].discard(5)
    step = solver._hidden_single()
    assert step is not None and step.rule == "hidden_single"
    assert step.placements == [(0, 0, 5)]
    assert solver.grid[0][0] == 5
    assert 5 not in solver.cands[1][0]


def test_naked_single_rejects_two_candidates() -> None:
    solver = _blank_solver()
    solver.cands[0][0] = {5, 6}
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._naked_single() is None
    assert (solver.grid, solver.cands) == before


def test_hidden_single_rejects_two_positions() -> None:
    solver = _blank_solver()
    for col in range(2, 9):
        solver.cands[0][col].discard(5)
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._hidden_single() is None
    assert (solver.grid, solver.cands) == before


def test_naked_pair_rejects_different_pairs() -> None:
    solver = _blank_solver()
    solver.cands[0][0], solver.cands[0][1] = {1, 2}, {1, 3}
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._naked_pair() is None
    assert (solver.grid, solver.cands) == before


def test_naked_quad_rejects_five_value_union() -> None:
    solver = _blank_solver()
    for col, values in ((0, {1, 2, 3, 4}), (1, {1, 2}),
                        (2, {3, 4}), (3, {2, 5}), (5, {4, 9})):
        solver.cands[0][col] = values
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._naked_quad() is None
    assert (solver.grid, solver.cands) == before


@pytest.mark.parametrize(("rule", "digits"), [
    ("hidden_triple", (7, 8, 9)),
    ("hidden_quad", (6, 7, 8, 9)),
])
def test_hidden_tuple_rejects_an_extra_position(
    rule: str, digits: tuple[int, ...],
) -> None:
    solver = _blank_solver()
    for col in range(9):
        solver.cands[0][col].difference_update(digits)
    for col in range(len(digits) + 1):
        solver.cands[0][col].update(digits)
    before = copy.deepcopy((solver.grid, solver.cands))
    assert getattr(solver, "_" + rule)() is None
    assert (solver.grid, solver.cands) == before


def test_pointing_pair_rejects_non_aligned_candidates() -> None:
    solver = _blank_solver()
    _keep_only(solver, 5, [(0, 0), (1, 1), (0, 4)])
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._pointing_pair() is None
    assert (solver.grid, solver.cands) == before


def test_jellyfish_rejects_five_cover_columns() -> None:
    solver = _blank_solver()
    _keep_only(solver, 7, [(0, 1), (0, 3), (2, 3), (2, 5), (4, 5),
                            (4, 7), (6, 1), (6, 8), (1, 1)])
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._jellyfish() is None
    assert (solver.grid, solver.cands) == before


def test_finned_swordfish_rejects_unfinned_fish() -> None:
    solver = _blank_solver()
    _keep_only(solver, 5, [(0, 1), (0, 2), (0, 3), (4, 1), (4, 2),
                            (4, 3), (8, 1), (8, 2), (8, 3), (1, 3), (2, 3)])
    before = copy.deepcopy((solver.grid, solver.cands))
    assert solver._finned_swordfish() is None
    assert (solver.grid, solver.cands) == before
    ordinary = solver._swordfish()
    assert ordinary is not None and ordinary.rule == "swordfish"
    assert (1, 3, 5) in ordinary.eliminations


@pytest.mark.parametrize(("placements", "eliminations"), [
    ([(0, 1, 3)], []),
    ([], [(0, 1, 4)]),
    ([], [(0, 0, 0)]),
    ([], [(0, 0, 10)]),
])
def test_oracle_checks_solution_compatibility_not_replay(
    placements: list[tuple[int, int, int]],
    eliminations: list[tuple[int, int, int]],
) -> None:
    puzzle = "034678912672195348198342567859761423426853791713924856961537284287419635345286179"
    step = Step(0, "test", "", placements=placements, eliminations=eliminations)
    assert verify_trace(Trace(puzzle, steps=[step])).accepted
