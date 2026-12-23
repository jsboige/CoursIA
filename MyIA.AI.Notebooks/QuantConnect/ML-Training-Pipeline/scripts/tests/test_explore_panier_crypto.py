"""Tests du contrôle exploratoire du groupe crypto (#33800)."""

from __future__ import annotations

import numpy as np
import pandas as pd
import pytest

import explore_panier_crypto as explore

DATES = pd.date_range("2020-01-01", periods=400, freq="D")


def test_reversal_rule_reads_today_only():
    raw = pd.DataFrame({"Close": [100.0, 101.0, 101.05, 99.0]}, index=DATES[:4])
    # +1 % : hausse, donc 0 demain ; +0,05 % reste sous le seuil ; -2 % : 1 demain.
    assert explore.reversal_rule(raw, DATES[1:4]).tolist() == [0, 1, 1]


def test_daily_losses_skip_the_fictitious_last_target():
    y = np.random.default_rng(0).integers(0, 2, 400)
    test = np.concatenate([t for _, t in explore.replay.current_windows(400)])
    frame = explore.daily_losses(y, DATES, {"parfait": y[test]})
    assert len(frame) == len(test) - (400 - 1 in test)
    assert frame["parfait"].sum() == 0
    assert frame["jamais_hausse"].mean() == pytest.approx(y[test][: len(frame)].mean())


def test_compare_signs_the_gain_of_the_first_method():
    rng = np.random.default_rng(1)
    better = pd.DataFrame(
        {"regle": rng.random(400) < 0.3, "constante": rng.random(400) < 0.5}, index=DATES
    ).astype(float)
    assert explore.compare([better], "regle", "constante")["gain"] > 0
    assert explore.compare([better], "constante", "regle")["gain"] < 0
