"""Tests de l'oracle P4 identification de la trace Cartier-Miller (#19452).

Couverture :

- les deux methodes de trace independantes (comptage de points, somme de
  caracteres) coincident sur des premiers representatifs ;
- la trace de y^2 = x^3 + x vaut exactement 2u, avec u impair normalise par
  u = 1 (mod 4) ;
- (37) tient sur ses deux moities : C(2n,n) = 2u et a_n = 2u 8^-n (mod p) ;
- l'enonce CORRIGE (trace = unique entier de l'intervalle de Hasse de residu
  C(2n,n), et il est pair) tient sur tous les premiers applicables ;
- la phrase de prose du manuscrit (« the unique even integer in the Hasse
  interval with residue a_n ») est REFUTEE, y compris au premier meme du
  manuscrit (p = 97), et l'equivalence mesuree « phrase vraie ssi 8^n = 1
  (mod p) » est verifiee premier par premier ;
- l'objet que la phrase désigne (« un entier pair de l'intervalle de Hasse
  de residu a_n ») EXISTE partout, et le representent rendu respecte
  l'intervalle de Hasse (|k| <= 2 sqrt(p)) — c'est l'identification qui
  echoue, pas l'existence ;
- les quatre controles negatifs divergent (l'instrument discrimine) ;
- le script entier sort en code 0 et rend status passed.
"""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import sys
from math import isqrt
from pathlib import Path

import pytest

_SCRIPT = (
    Path(__file__).resolve().parents[1]
    / "cartier_miller"
    / "verify_trace_identification.py"
)


def _load():
    spec = importlib.util.spec_from_file_location("vt_trace_identification", _SCRIPT)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


vt = _load()

# 13 = plus petit premier 1 (mod 4) du ground truth ; 41, 97 (cas du papier) ;
# 449 = plus grand premier 1 (mod 4) du ground truth (499 = 3 mod 4).
REPRESENTATIVE = (13, 17, 41, 97, 449)


def test_two_independent_trace_methods_agree():
    for p in REPRESENTATIVE:
        by_count = vt.frobenius_trace_by_counting(p, 1)
        by_sum = vt.frobenius_trace_by_character_sum(p, 1)
        assert by_count == by_sum, f"p={p}: compte={by_count} caracteres={by_sum}"


def test_trace_is_twice_the_normalized_gauss_coordinate():
    for p in REPRESENTATIVE:
        u, q = vt.gauss_coordinate(p)
        assert p == u * u + q * q
        assert q % 2 == 0
        assert u % 2 == 1
        assert u % 4 == 1
        assert vt.frobenius_trace_by_counting(p, 1) == 2 * u


def test_eq37_holds_on_both_halves():
    for p in REPRESENTATIVE:
        res = vt.check_prime(p)
        assert res["counters"]["eq37_choose"] == 1
        assert res["counters"]["eq37_an"] == 1
        assert res["counters"]["cm_trace"] == 1
        assert res["counters"]["hasse_even"] == 1


def test_corrected_statement_holds_on_every_applicable_prime():
    for p in (13, 29, 97, 353, 449):
        res = vt.check_prime(p)
        assert res["counters"]["corrected_rule"] == 1, f"p={p}"
        assert res["corrected_candidate"] == res["trace"]
        assert res["corrected_candidate"] % 2 == 0


def test_manuscript_prose_rule_is_refuted_at_the_paper_example():
    """p = 97 : la recette du manuscrit rend -18, la trace mesuree vaut +18."""
    res = vt.check_prime(97)
    assert res["trace"] == 18
    assert res["manuscript_candidate"] == -18
    assert res["counters"]["manuscript_recipe"] == 0


def test_manuscript_rule_holds_exactly_when_eight_to_n_is_one():
    """L'equivalence annoncee est verifiee premier par premier, pas postulee."""
    primes = [p for p in vt.list_92() if p % 4 == 1 and p >= 13]
    assert len(primes) == 43
    for p in primes:
        res = vt.check_prime(p)
        holds = res["counters"]["manuscript_recipe"] == 1
        eight_to_n_is_one = res["eight_to_n"] == 1
        assert holds == eight_to_n_is_one, f"p={p}: recette={holds} 8^n=1:{eight_to_n_is_one}"


def test_the_rule_is_refuted_on_the_majority_of_the_ground_truth():
    primes = [p for p in vt.list_92() if p % 4 == 1 and p >= 13]
    holds = sum(vt.check_prime(p)["counters"]["manuscript_recipe"] for p in primes)
    assert holds == 8
    assert holds < len(primes) // 2


def test_at_p13_the_even_object_of_the_sentence_exists():
    """p = 13 : le representant de Hasse de a_n = 4 vaut 4 — l'objet existe.

    Il est pair, et il est DANS l'intervalle de Hasse (|4| <= 2 sqrt(13)).
    Une version anterieure de cet instrument prenait -9, qui est hors de
    l'intervalle : le compteur « objet pair » comptait alors 42/43.
    """
    res = vt.check_prime(13)
    assert res["manuscript_hasse_object"] == 4
    assert res["manuscript_hasse_object"] % 2 == 0
    assert res["manuscript_hasse_object"] ** 2 <= 4 * 13
    assert res["counters"]["ms_object_exists"] == 1


def test_hasse_representative_stays_inside_the_hasse_interval():
    """Le representant rendu respecte |k| <= 2 sqrt(p) — la propriete, pas une valeur.

    C'est la propriete qui est couverte : un representant hors de l'intervalle
    (comme -9 pour p = 13) faisait dire au document une chose fausse.
    """
    for p in (13, 17, 29, 41, 97, 449):
        res = vt.check_prime(p)
        for residue in (res["choose"], res["a_n"]):
            rep = vt.hasse_representative(residue, p)
            assert rep % p == residue % p
            assert rep * rep <= 4 * p, f"p={p}: representant {rep} hors intervalle"


def test_hasse_representative_is_the_smallest_in_absolute_value():
    """Aucun autre representant de la classe n'a une valeur absolue plus petite."""
    for p in (13, 17, 29, 41, 97, 449):
        res = vt.check_prime(p)
        limit = isqrt(4 * p)
        for residue in (res["choose"], res["a_n"]):
            rep = vt.hasse_representative(residue, p)
            for k in range(-limit, limit + 1):
                if k % p == residue % p:
                    assert abs(k) >= abs(rep), f"p={p}: {k} est plus petit que {rep}"


def test_hasse_representative_declares_a_class_that_misses_the_interval():
    """Une classe qui ne rencontre pas l'intervalle est signalee, pas devinee.

    Pour p = 29, l'intervalle de Hasse [-10, 10] ne contient aucun
    representant de la classe de 11 : l'instrument doit le dire, pas rendre
    un entier hors intervalle.
    """
    with pytest.raises(ValueError):
        vt.hasse_representative(11, 29)


def test_negative_controls_all_diverge():
    """Chaque mutation est refutee AU MOINS une fois (l'instrument discrimine).

    Un controle negatif se compte par « nombre de premiers ou la mutation
    survit » : il peut survivre ici et la, il doit echouer ailleurs. Ce qui
    est exige, c'est que chaque total soit strictement inferieur au corpus —
    c'est la condition que l'instrument verifie lui-meme.
    """
    primes = [p for p in vt.list_92() if p % 4 == 1 and p >= 13]
    totals = {name: 0 for name in ("nc1", "nc2", "nc3", "nc4")}
    for p in primes:
        res = vt.check_prime(p)
        for name in totals:
            totals[name] += res["counters"][name]
    for name, total in totals.items():
        assert total < len(primes), f"controle {name} non divergent ({total}/{len(primes)})"
    # Le controle « mauvaise courbe » (nc1) et « mauvais exposant » (nc2) ne
    # survivent que sur une minorite de corpus.
    assert totals["nc1"] < len(primes) // 2
    assert totals["nc2"] < len(primes) // 2


def test_cross_brick_consistency_with_p3_recurrence():
    for p in (13, 97, 449):
        res = vt.check_prime(p)
        assert res["counters"]["a_n_matches_p3"] == 1


def test_full_run_passes(tmp_path):
    out = tmp_path / "run.json"
    argv_backup = sys.argv[:]
    try:
        sys.argv = ["verify", "--json-out", str(out), "--quiet"]
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = vt.main()
    finally:
        sys.argv = argv_backup
    assert rc == 0
    report = json.loads(out.read_text(encoding="utf-8"))
    assert report["status"] == "passed"
    assert report["failures"] == []
    assert report["primes_tested"] == 43
    assert report["corrected_rule_holds"] == 43
    assert report["manuscript_recipe_holds"] == 8
    assert report["manuscript_recipe_fails"] == 35
    assert report["eight_to_n_is_one"] == 8
    assert report["equivalence_measured"] is True
    assert report["instrument_discriminates"] is True
    assert report["refutation_non_vacante"] is True
    # Totaux des controles negatifs : chacun refute au moins une fois.
    assert report["totals"]["nc1"] == 20
    assert report["totals"]["nc2"] == 20
    assert report["totals"]["nc3"] == 20
    assert report["totals"]["nc4"] == 25
    # L'objet pair de l'intervalle de Hasse existe partout (le representant
    # anterieur -9 pour p = 13 etait hors intervalle : 42/43).
    assert report["totals"]["ms_object_exists"] == 43
