"""Témoins exhaustifs du contrôle causal et de son miroir."""

from collections import Counter
from itertools import product
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ict_wheeler_bits import monde, releve  # noqa: E402


def test_traces_identiques_et_independance_par_paires():
    expected = {(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)}
    for world in (1, 2):
        rows = [monde(world, a, x) for a, x in product((0, 1), repeat=2)]
        assert set(rows) == expected
        for i, j in ((0, 1), (0, 2), (1, 2)):
            assert Counter((row[i], row[j]) for row in rows) == {
                (0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): 1
            }


def test_interventions_appariees_et_miroir():
    result = releve()
    assert result[1]["traces"] == result[2]["traces"]
    assert result[1]["changements"] == {"B": 0, "D": 4}
    assert result[2]["changements"] == {"B": 4, "D": 0}
    for world, a, x in product((1, 2), repeat=3):
        # Bornes explicites : les paramètres a et x sont des bits.
        a, x = a - 1, x - 1
        base = monde(world, a, x)
        for bit, index in (("B", 1), ("D", 2)):
            treated = monde(world, a, x, intervention=bit)
            assert treated[0] == base[0]
            assert treated[index] == 1 - base[index]


def test_refuse_les_entrees_invalides():
    with pytest.raises(ValueError):
        monde(3, 0, 0)
    with pytest.raises(ValueError):
        monde(1, 2, 0)
    with pytest.raises(ValueError):
        monde(1, 0, 0, intervention="A")
