"""Tests for league_persistence.py — persistence of league sleeve scores (#31210).

Synthetic panels only, no network. The decisive tests are the witnesses of the
pre-registration: a ranking that persists by construction gives PERSISTANCE, a ranking that
flips every quarter gives ANTI-PERSISTANCE, pure noise gives few non-null verdicts over many
seeds (`test_witness_noise_calibration`, the check that led to the t-test amendment of
#31210), and `test_scores_read_only_the_past` (no look-ahead in the score).
"""

from __future__ import annotations

import datetime as dt
import json

import numpy as np
import pytest

import league_correlation as lc
import league_persistence as lp
import league_relegation as lr

START = "2010-01-01"  # un vendredi
WEEKS = 520
DRAWS = 1_000


def _weeks(n: int, start: str = START) -> list[str]:
    d = dt.date.fromisoformat(start)
    return [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n)]


def _returns(n_sleeves: int, mean_fn, sd: float = 0.01, n_weeks: int = WEEKS,
             seed: int = 0) -> dict[str, dict[str, float]]:
    rng = np.random.default_rng(seed)
    weeks = _weeks(n_weeks)
    return {f"s{i:02d}": {w: mean_fn(i, t) + sd * float(rng.standard_normal())
                          for t, w in enumerate(weeks)}
            for i in range(n_sleeves)}


def _panel(returns: dict[str, dict[str, float]]) -> lr.Panel:
    start, end, pool = lr.common_window(returns)
    return lr.build_panel(returns, pool, start, end)


def _quarter(t: int) -> int:
    d = dt.date.fromisoformat(START) + dt.timedelta(days=7 * t)
    return d.year * 4 + (d.month - 1) // 3


def _persistent(i: int, t: int) -> float:
    return 0.0005 * i - 0.003


def _flipping(i: int, t: int) -> float:
    """Le groupe gagnant s'inverse à chaque trimestre civil."""
    return 0.004 if (i + _quarter(t)) % 2 == 0 else -0.004


def _noise(i: int, t: int) -> float:
    return 0.0


# --- briques ---------------------------------------------------------------------------

def test_spearman_monotone_reversed_and_constant():
    x = [1.0, 2.0, 3.0, 4.0]
    assert lp.spearman(x, [10.0, 20.0, 30.0, 40.0]) == pytest.approx(1.0)
    assert lp.spearman(x, [4.0, 3.0, 2.0, 1.0]) == pytest.approx(-1.0)
    assert lp.spearman(x, [5.0, 5.0, 5.0, 5.0]) == 0.0
    # rang de Spearman, pas Pearson : une transformation monotone ne change rien
    assert lp.spearman(x, np.exp(np.array(x) * 5)) == pytest.approx(1.0)


def test_bootstrap_mean_signs_and_determinism():
    pos = lp.bootstrap_mean(np.full(20, 0.3), draws=DRAWS)
    assert pos["mean"] == pytest.approx(0.3)
    assert pos["p_pos"] == 0.0 and pos["p_neg"] == 1.0
    neg = lp.bootstrap_mean(np.full(20, -0.2), draws=DRAWS)
    assert neg["p_pos"] == 1.0 and neg["p_neg"] == 0.0
    x = np.random.default_rng(3).normal(size=20)
    assert lp.bootstrap_mean(x, draws=DRAWS) == lp.bootstrap_mean(x, draws=DRAWS)
    with pytest.raises(ValueError):
        lp.bootstrap_mean([0.1, 0.2], block=4)


def test_t_test_mean_signs_and_degenerate_series():
    x = np.array([0.1, 0.2, 0.15, 0.25, 0.05])
    r = lp.t_test_mean(x)
    assert r["mean"] == pytest.approx(0.15) and r["t"] > 0
    assert r["p_pos"] + r["p_neg"] == pytest.approx(1.0)
    assert r["p_pos"] < 0.05 < r["p_neg"]
    assert lp.t_test_mean(-x)["p_neg"] == pytest.approx(r["p_pos"])
    const = lp.t_test_mean(np.full(6, 0.5))  # 0,5 exact en binaire : écart-type nul
    assert const["p_pos"] == 0.0 and const["p_neg"] == 1.0
    near = lp.t_test_mean(np.full(6, 0.2))  # arrondi : écart-type infime, pas nul
    assert near["p_pos"] < 1e-12 and near["p_neg"] == pytest.approx(1.0)
    zero = lp.t_test_mean(np.zeros(6))
    assert zero["p_pos"] == pytest.approx(0.5)
    with pytest.raises(ValueError):
        lp.t_test_mean([0.1, 0.2])


def test_verdict_grid_reading_order():
    def e(mean, pp, pn):
        return {"mean": mean, "p_pos_holm": pp, "p_neg_holm": pn}
    assert lp.verdict({13: e(0.2, 0.01, 1.0), 52: e(-0.1, 1.0, 0.01)}) == "MIXTE"
    assert lp.verdict({13: e(0.2, 0.01, 1.0), 52: e(0.0, 0.5, 0.5)}) == "PERSISTANCE"
    assert lp.verdict({13: e(-0.2, 1.0, 0.04), 52: e(0.1, 0.2, 0.8)}) == "ANTI-PERSISTANCE"
    assert lp.verdict({13: e(0.2, 0.06, 1.0), 52: e(-0.2, 1.0, 0.06)}) == \
        "SANS PERSISTANCE MESUREE"
    # le signe de la moyenne doit accompagner la p-valeur
    assert lp.verdict({13: e(-0.2, 0.01, 1.0)}) == "SANS PERSISTANCE MESUREE"


def test_decisions_share_one_set_with_full_history_and_future():
    panel = _panel(_returns(8, _noise))
    decs = lp.decisions(panel)
    assert decs, "no decision"
    last = len(panel.weeks) - 1
    for d in decs:
        assert d - panel.window_start + 1 >= max(lp.HORIZONS)
        assert d + lp.FORWARD <= last
        nxt = dt.date.fromisoformat(panel.weeks[d]) + dt.timedelta(days=7)
        cur = dt.date.fromisoformat(panel.weeks[d])
        assert (nxt.month - 1) // 3 != (cur.month - 1) // 3 or nxt.year != cur.year
    # chaque horizon se calcule sur le même jeu de décisions
    for h in lp.HORIZONS:
        assert lp.ic_series(panel, decs, h).shape == (len(decs),)


def test_scores_read_only_the_past():
    panel = _panel(_returns(8, _noise))
    d = lp.decisions(panel)[3]
    before = {h: lp.trailing_sharpe(panel, d, h).copy() for h in lp.HORIZONS}
    panel.returns[d + 1:] = panel.returns[d + 1:] * 5.0 + 0.01
    for h in lp.HORIZONS:
        np.testing.assert_array_equal(lp.trailing_sharpe(panel, d, h), before[h])


def test_forward_window_refuses_a_short_future():
    panel = _panel(_returns(4, _noise))
    with pytest.raises(ValueError):
        lp.forward_window(panel, len(panel.weeks) - 5, lp.FORWARD)
    with pytest.raises(ValueError):
        lp.trailing_sharpe(panel, 10, 52)


def test_ic_series_rejects_unknown_target():
    panel = _panel(_returns(4, _noise))
    with pytest.raises(ValueError):
        lp.ic_series(panel, lp.decisions(panel), 13, target="cagr")


# --- témoins de la pré-inscription -------------------------------------------------------

def test_witness_persistent_ranking_gives_persistance():
    res = lp.measure_panel(_panel(_returns(16, _persistent)), boot_draws=DRAWS)
    assert res["verdict"] == "PERSISTANCE"
    for h in lp.HORIZONS:
        assert res["primary"][h]["mean"] > 0.3
        assert res["descriptive"][h]["tercile_spread"] > 0
    # plus l'horizon est long, plus le score estime le vrai classement
    assert res["primary"][156]["mean"] > res["primary"][13]["mean"]


def test_witness_noise_calibration():
    """Sur du bruit pur, la grille rend rarement un verdict non nul : Holm par sens borne
    chaque sens à 5 %, soit au plus ~10 % pour les deux ; seuil de test 20 % sur 40 graines
    (mesuré pour l'amendement : 14 sur 200, 7 %)."""
    verdicts = []
    for seed in range(40):
        panel = _panel(_returns(16, _noise, seed=seed))
        fam = lp.primary_family(panel, lp.decisions(panel))
        verdicts.append(lp.verdict(fam))
        assert all(abs(v["mean"]) < 0.25 for v in fam.values())
    non_null = sum(v != "SANS PERSISTANCE MESUREE" for v in verdicts)
    assert non_null <= 8


def test_witness_quarterly_flip_gives_anti_persistance():
    res = lp.measure_panel(_panel(_returns(16, _flipping, sd=0.005)), boot_draws=DRAWS)
    assert res["verdict"] == "ANTI-PERSISTANCE"
    assert res["primary"][13]["mean"] < -0.5
    assert res["primary"][13]["p_neg_holm"] < lp.ALPHA


def test_holm_is_applied_per_direction():
    res = lp.measure_panel(_panel(_returns(16, _persistent)), boot_draws=DRAWS)
    raw = {h: v["p_pos"] for h, v in res["primary"].items()}
    assert {h: v["p_pos_holm"] for h, v in res["primary"].items()} == lr.holm(raw)


# --- CLI ---------------------------------------------------------------------------------

def test_main_writes_json_with_string_keys(tmp_path, monkeypatch, capsys):
    returns = _returns(6, _persistent)
    members = [{"id": k, "role": "candidate", "kind": "qc"} for k in returns]
    members.append({"id": "bench", "role": "benchmark", "kind": "qc"})
    monkeypatch.setattr(lc, "load_members", lambda path: members)
    monkeypatch.setattr(lc, "member_returns", lambda root, m: returns[m["id"]])
    out = tmp_path / "m.json"
    assert lp.main(["--traces-root", str(tmp_path), "--json", str(out),
                    "--boot-draws", "200"]) == 0
    data = json.loads(out.read_text(encoding="utf-8"))
    assert set(data["primary"]) == {str(h) for h in lp.HORIZONS}
    assert data["verdict"] in lp.VERDICTS
    assert "bench" not in data["pool"]
    assert "Verdict :" in capsys.readouterr().out
