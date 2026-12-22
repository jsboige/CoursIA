"""Le taux de frais d'un reequilibrage L2 reste entre les deux couts unitaires.

Le taux est la moyenne des couts des lignes MODIFIEES. Compter les cryptos
detenues, modifiees ou non, le faisait sortir de l'intervalle : trois cryptos
gardees et un ETF remplace par un autre donnaient plus que le cout crypto.
"""

import sys
from pathlib import Path

import numpy as np
import pandas as pd
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import L2_dual_momentum as L2  # noqa: E402

CRYPTOS = ["BTC-USD", "ETH-USD", "LTC-USD"]
EQUITY_RATE = L2.EQUITY_COST.cost_per_trade(100)
CRYPTO_RATE = L2.CRYPTO_COST.cost_per_trade(100)


def panel() -> pd.DataFrame:
    """Trois cryptos toujours en tete ; SPY et GLD se relaient a la 4e place."""
    n_days = 700
    index = pd.bdate_range("2015-01-01", periods=n_days)
    spy_leads = (np.arange(n_days) // 100) % 2 == 0
    daily = {symbol: np.full(n_days, 0.01) for symbol in CRYPTOS}
    daily["SPY"] = np.where(spy_leads, 0.008, -0.001)
    daily["GLD"] = np.where(spy_leads, -0.001, 0.008)
    daily["TLT"] = np.full(n_days, -0.002)
    daily["SHY"] = np.full(n_days, 0.0001)
    return 100 * (1 + pd.DataFrame(daily, index=index)).cumprod()


def charged_rates(monkeypatch, run) -> np.ndarray:
    """Frais retires chaque jour (brut moins net) par une variante L2."""
    series = []

    def capture(returns):
        series.append(returns.to_numpy())
        return 0.0

    monkeypatch.setattr(L2, "sharpe_from_returns", capture)
    run()
    gross, net = series[0], series[1]
    costs = gross - net
    return costs[np.abs(costs) > 1e-9]


@pytest.mark.parametrize("variant", ["cross_sectional", "dual", "outlier"])
def test_taux_entre_les_deux_couts_unitaires(monkeypatch, variant):
    closes = panel()
    runs = {
        "cross_sectional": lambda: L2.run_cross_sectional(closes, 20, 4, [0]),
        "dual": lambda: L2.run_dual_momentum(closes, 20, 4, "SHY", [0]),
        "outlier": lambda: L2.run_outlier_selection(
            closes, 20, n_sigma=0.0, seeds=[0]),
    }
    rates = charged_rates(monkeypatch, runs[variant])
    assert len(rates) > 2, "le panneau doit provoquer des reequilibrages"
    assert rates.min() >= EQUITY_RATE - 1e-12
    assert rates.max() <= CRYPTO_RATE + 1e-12


def test_crypto_detenue_mais_inchangee_ne_compte_pas():
    changed = np.array([False, True, True])
    is_crypto = np.array([True, False, False])
    assert L2.rebalance_cost_rate(changed, is_crypto) == pytest.approx(EQUITY_RATE)


def test_ligne_de_liquidites_au_tarif_etf():
    changed = np.array([True])
    is_crypto = np.array([True])
    rate = L2.rebalance_cost_rate(changed, is_crypto, cash_changed=True)
    assert rate == pytest.approx((EQUITY_RATE + CRYPTO_RATE) / 2)
