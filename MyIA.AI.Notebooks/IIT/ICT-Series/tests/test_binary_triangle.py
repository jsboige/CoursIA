"""Ce que les paires permettent de dire, sans postuler de géométrie."""

from fractions import Fraction as F
from itertools import permutations, product

import numpy as np
import pytest

from ict.binary_triangle import extend_binary_triangle
from ict.cech_obstruction import affine_order_audit
from ict.proxy_contextuality import Context, EmpiricalModel, global_sections


def test_affine_order_is_not_evidence() -> None:
    x = np.linspace(-1, 1, 100)
    data = {'A': x, 'B': x**3, 'C': x**3}
    audit = affine_order_audit(data)
    assert audit['verdict_order_sensitive']
    assert audit['legacy_verdicts'] == ['NON_TRIVIAL', 'TRIVIAL']
    for order in permutations(data):
        assert affine_order_audit({k: data[k] for k in order}) == audit
    control = affine_order_audit({'A': x, 'B': 1 - x, 'C': 2 * x})
    assert control['legacy_verdicts'] == ['TRIVIAL']


def test_full_support_and_pair_entropies_do_not_decide_extension() -> None:
    # Même multiensemble de masses pour chaque paire, marges uniformes.
    # Trois désaccords de probabilité 4/5 exigeraient 12/5 désaccords
    # en moyenne, mais chaque triplet binaire en porte zéro ou deux.
    same, opposite = (4, 1, 1, 4), (1, 4, 4, 1)
    assert sorted(same) == sorted(opposite)
    support = tuple(product(range(2), repeat=2))
    model = EmpiricalModel(tuple(Context(pair, support) for pair in
                                 [('A', 'B'), ('A', 'C'), ('B', 'C')]), (0, 1))
    assert len(global_sections(model)) == 8
    for tables in permutations((same, opposite, opposite)):
        assert extend_binary_triangle(*tables).joint is not None
    impossible = extend_binary_triangle(opposite, opposite, opposite)
    assert impossible.mismatch is None and impossible.joint is None
    assert impossible.bounds == (0, F(-1, 5))
    with pytest.raises(ValueError):
        impossible.event_bounds({7})


def test_what_is_identified_depends_on_the_question() -> None:
    uniform = (1, 1, 1, 1)
    r = extend_binary_triangle(uniform, (2, 2, 2, 2), uniform)
    assert r.bounds == (0, F(1, 4))
    assert r.event_bounds({6, 7}) == (F(1, 4), F(1, 4))  # A et B
    assert r.event_bounds({1, 2, 4, 7}) == (0, 1)  # parité impaire
    assert r.event_bounds({0, 3, 5, 6}) == (0, 1)
    with pytest.raises(ValueError):
        r.event_bounds({8})


def test_exact_parity_reconstructs_but_pair_is_redundant() -> None:
    r = extend_binary_triangle(*[(1, 1, 1, 1)] * 3)
    assert r.with_probe({6, 7}, F(1, 4)) == r
    with pytest.raises(ValueError):
        r.with_probe({6, 7}, F(1, 3))
    with pytest.raises(TypeError):
        r.with_probe({7}, 0.1)
    odd = {1, 2, 4, 7}
    for q in (F(0), F(2, 7), F(1)):
        result = r.with_probe(odd, q)
        assert result.joint == tuple((q if i in odd else 1 - q) / 4 for i in range(8))
        assert result.bounds == (q / 4, q / 4)
        with pytest.raises(ValueError):
            result.with_probe(odd, 1 - q)


def test_all_event_probes_on_nonuniform_law() -> None:
    # Oracle : partir d’une loi intérieure et perdre les triples, puis
    # comparer la reconstruction aux masses initiales, sans invoquer _SIGNS.
    counts = tuple(range(1, 9))
    law = tuple(F(n, sum(counts)) for n in counts)
    r = extend_binary_triangle(*project(counts))
    assert r.bounds is not None and r.bounds[0] < law[7] < r.bounds[1]
    redundant = 0
    for mask in range(256):
        atoms = {i for i in range(8) if mask & (1 << i)}
        p = sum((law[i] for i in atoms), F(0))
        result = r.with_probe(atoms, p)
        if sum(bin(i).count("1") % 2 for i in atoms) * 2 == len(atoms):
            assert result == r
            redundant += 1
        else:
            assert result.joint == law
    assert redundant == 70


def test_marginal_mismatch_is_not_a_global_obstruction() -> None:
    r = extend_binary_triangle((1, 0, 0, 0), (0, 0, 1, 0), (1, 0, 0, 0))
    assert r.mismatch == ('A', 0, 1)
    assert r.joint is None and r.bounds is None


@pytest.mark.parametrize('bad', [(0, 0, 0, 0), (-1, 1, 1, 1), (1,),
                                 (1.2, 1, 1, 1), (True, 1, 1, 1)])
def test_invalid_table(bad: tuple) -> None:
    with pytest.raises(ValueError):
        extend_binary_triangle(bad, (1, 1, 1, 1), (1, 1, 1, 1))


def project(law: tuple) -> tuple:
    cube = np.array(law, dtype=object).reshape(2, 2, 2)
    return tuple(tuple(cube.sum(axis=i).ravel()) for i in (2, 1, 0))


def test_all_two_sample_tables_against_enumeration() -> None:
    # Bornes entières en unités de comptage : un témoin rationnel implique
    # ici un témoin à deux observations. Oracle par énumération, sans fits.
    laws = [tuple(int(i == a) + int(i == b) for i in range(8))
            for a, b in product(range(8), repeat=2)]
    possible = {project(law) for law in laws}
    tables = {p[0] for p in possible}
    assert len(tables) == 10
    for triple in product(tables, repeat=3):
        result = extend_binary_triangle(*triple)
        assert (result.joint is not None) == (triple in possible)
        if result.joint is not None:
            assert min(result.joint) >= 0 and sum(result.joint) == 1
            assert project(tuple(2 * p for p in result.joint)) == triple
