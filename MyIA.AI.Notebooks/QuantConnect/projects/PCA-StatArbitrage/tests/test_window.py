"""Tests de la fenetre de backtest de ``residuals.py`` (issue #31791, tranche 2c).

Sans parametre, la fenetre doit rester celle d'origine (2015-01-01 -> 2024-01-01),
pour que le run par defaut reproduise les tranches 2a et 2b. Une date mal formee
ou une fenetre vide doit lever une erreur plutot que lancer un backtest faux.

Lancer depuis la racine du depot ::

    python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage/tests -v
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from residuals import (  # noqa: E402
    DEFAULT_END,
    DEFAULT_START,
    backtest_window,
    parse_backtest_date,
)


def test_default_window_is_the_original_one():
    assert backtest_window() == ((2015, 1, 1), (2024, 1, 1))
    assert backtest_window(DEFAULT_START, DEFAULT_END) == ((2015, 1, 1), (2024, 1, 1))


def test_out_of_sample_window_of_the_preregistration():
    assert backtest_window("2024-01-01", "2026-12-01") == ((2024, 1, 1), (2026, 12, 1))


def test_parse_returns_plain_integers():
    year, month, day = parse_backtest_date(" 2026-12-01 ")
    assert (year, month, day) == (2026, 12, 1)
    assert all(isinstance(part, int) for part in (year, month, day))


@pytest.mark.parametrize(
    "text",
    ["2024/01/01", "01-01-2024", "2024-13-01", "2023-02-30", "", "demain"],
)
def test_malformed_dates_are_refused(text):
    with pytest.raises(ValueError):
        parse_backtest_date(text)


@pytest.mark.parametrize(
    ("start", "end"),
    [("2024-01-01", "2024-01-01"), ("2024-06-01", "2024-01-01")],
)
def test_empty_window_is_refused(start, end):
    with pytest.raises(ValueError):
        backtest_window(start, end)
