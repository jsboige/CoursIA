"""Tests du cliquet advisory de nommage strict (#31801)."""
from __future__ import annotations

import pytest

from scripts.notebook_tools.check_naming_canon_ratchet import (
    compare_counts,
    extract_off_canon_count,
)


@pytest.mark.parametrize(
    ("base_count", "head_count", "delta", "regression"),
    [
        (1110, 1110, 0, False),
        (1110, 1108, -2, False),
        (1110, 1111, 1, True),
    ],
)
def test_compare_counts_detects_only_an_increase(
    base_count: int, head_count: int, delta: int, regression: bool
) -> None:
    verdict = compare_counts(base_count, head_count)
    assert verdict == {
        "base_off_canon": base_count,
        "head_off_canon": head_count,
        "delta": delta,
        "regression": regression,
    }


def test_extract_off_canon_count_from_strict_inventory() -> None:
    assert extract_off_canon_count({"strict": {"off_canon": 1039}}) == 1039


@pytest.mark.parametrize(
    "inventory",
    [
        None,
        {},
        {"strict": {}},
        {"strict": {"off_canon": True}},
        {"strict": {"off_canon": -1}},
        {"strict": {"off_canon": "1039"}},
    ],
)
def test_extract_off_canon_count_rejects_unmeasured_or_invalid_values(
    inventory: object,
) -> None:
    with pytest.raises(ValueError):
        extract_off_canon_count(inventory)


def test_compare_counts_rejects_negative_or_boolean_values() -> None:
    with pytest.raises(ValueError):
        compare_counts(-1, 0)
    with pytest.raises(ValueError):
        compare_counts(0, True)
