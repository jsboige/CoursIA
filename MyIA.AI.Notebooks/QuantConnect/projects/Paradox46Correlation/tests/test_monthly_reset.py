# -*- coding: utf-8 -*-
"""Rééquilibrage mensuel des paniers de Paradox46Correlation (#34552).

Les méthodes de production ``_reset_baskets``, ``_basket_value`` et
``_sample_week`` de ``main.py`` tournent sur une instance dont les prix sont
donnés par le test. ``AlgorithmImports`` est maquetté le temps de l'import.
Aucune dépendance QC/Lean, aucun réseau.
"""
from __future__ import annotations

import importlib.util
import os
import sys
import types
from datetime import datetime
from types import SimpleNamespace
from unittest.mock import patch

import pytest

_PROJ_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _load_main():
    stub = types.ModuleType("AlgorithmImports")
    stub.QCAlgorithm = object
    stub.FeeModel = object
    with patch.dict(sys.modules, {"AlgorithmImports": stub}):
        spec = importlib.util.spec_from_file_location(
            "paradox46_correlation_main", os.path.join(_PROJ_ROOT, "main.py"))
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
    return module


_main = _load_main()

AW = {"SPY": 0.30, "IEF": 0.30, "GLD": 0.30, "XLP": 0.10}
FLAT = {ticker: 100.0 for ticker in AW}
FRIDAY_1 = datetime(2024, 1, 19, 15, 59)
FRIDAY_2 = datetime(2024, 1, 26, 15, 59)
FRIDAY_3 = datetime(2024, 2, 2, 15, 59)


@pytest.fixture
def algo():
    instance = _main.Paradox46Correlation.__new__(_main.Paradox46Correlation)
    instance.baskets = {"AW": dict(AW)}
    instance.basket_notional = 1_000_000.0
    instance.etf_symbols = {ticker: ticker for ticker in AW}
    instance._basket_qty = {}
    instance._basket_prev = {}
    instance._last_equity = None
    instance._weekly = []
    instance.portfolio = SimpleNamespace(total_portfolio_value=100_000.0)
    instance.plotted = []
    instance.plot = lambda chart, name, value: instance.plotted.append((name, value))
    return instance


def _set_prices(algo, prices):
    algo.securities = {t: SimpleNamespace(price=p) for t, p in prices.items()}


def _friday(algo, when, prices):
    _set_prices(algo, prices)
    algo.time = when
    algo._sample_week()
    return algo._weekly[-1]


def _month_start(algo, prices):
    _set_prices(algo, prices)
    algo._reset_baskets()


def test_flat_prices_across_a_reset_give_a_zero_return(algo):
    """SPY gagne 10 %, le mois change, plus rien ne bouge : 0 %, pas -2,91 %."""
    after_rise = dict(FLAT, SPY=110.0)
    _month_start(algo, FLAT)
    _friday(algo, FRIDAY_1, FLAT)
    assert _friday(algo, FRIDAY_2, after_rise)["AW"] == pytest.approx(0.03)
    _month_start(algo, after_rise)
    assert _friday(algo, FRIDAY_3, after_rise)["AW"] == pytest.approx(0.0, abs=1e-12)


def test_reset_restores_target_weights_without_changing_the_value(algo):
    prices = dict(FLAT, SPY=150.0, GLD=80.0)
    _month_start(algo, FLAT)
    before = algo._basket_value(prices, algo._basket_qty["AW"])
    _month_start(algo, prices)
    quantities = algo._basket_qty["AW"]
    assert algo._basket_value(prices, quantities) == pytest.approx(before)
    for ticker, weight in AW.items():
        assert quantities[ticker] * prices[ticker] / before == pytest.approx(weight)


def test_week_straddling_a_month_chains_both_segments(algo):
    """+10 % sur SPY avant le rééquilibrage, +10 % sur GLD après."""
    _month_start(algo, FLAT)
    _friday(algo, FRIDAY_2, FLAT)
    at_reset = dict(FLAT, SPY=110.0)
    _month_start(algo, at_reset)
    row = _friday(algo, FRIDAY_3, dict(at_reset, GLD=110.0))
    assert row["AW"] == pytest.approx(1.03 * 1.03 - 1.0)


def test_missing_price_keeps_the_previous_quantities(algo):
    _month_start(algo, FLAT)
    before = dict(algo._basket_qty["AW"])
    _month_start(algo, dict(FLAT, GLD=0.0, SPY=120.0))
    assert algo._basket_qty["AW"] == before


def test_weekly_rows_are_plotted_without_the_date(algo):
    _month_start(algo, FLAT)
    _friday(algo, FRIDAY_1, FLAT)
    _friday(algo, FRIDAY_2, dict(FLAT, SPY=110.0))
    assert [name for name, _ in algo.plotted] == ["AW", "P46"]
