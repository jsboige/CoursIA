"""Tests for league_variety.py — variety-based rotation of league sleeves (#31253).

Synthetic panels only, no network. The decisive tests are the witnesses of the
pre-registration: in a basket made of one correlated block, the rule picks the decorrelated
entrant (`test_greedy_picks_the_decorrelated_entrant`); changing the future changes no
correlation read at a decision (`test_corr_reads_only_the_past`); on pure noise the measure
does not return VARIETE UTILE (`test_witness_noise_is_not_utile`). The `entry` and `initial`
hooks of `league_relegation.simulate` reproduce the default rule exactly when they make the
default choice (`test_entry_hook_reproduces_the_default_rule`).
"""

from __future__ import annotations

import datetime as dt
import json

import numpy as np
import pytest

import league_correlation as lc
import league_relegation as lr
import league_variety as lv

START = "2010-01-01"  # un vendredi


def _weeks(n: int, start: str = START) -> list[str]:
    d = dt.date.fromisoformat(start)
    return [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n)]


def _returns(n_sleeves: int, n_weeks: int, mean_fn, sd: float = 0.02,
             seed: int = 0) -> dict[str, dict[str, float]]:
    rng = np.random.default_rng(seed)
    weeks = _weeks(n_weeks)
    return {f"s{i:02d}": {w: mean_fn(i, t) + sd * float(rng.standard_normal())
                          for t, w in enumerate(weeks)}
            for i in range(n_sleeves)}


def _ctx(returns: dict[str, dict[str, float]]) -> lr.Context:
    start, end, pool = lr.common_window(returns)
    return lr.make_context(lr.build_panel(returns, pool, start, end))


def _crashing(i: int, t: int) -> float:
    """Dérive positive, et un krach de six mois par poche à une date propre à la poche."""
    lo = 200 + 13 * i
    return -0.04 if lo <= t < lo + 26 else 0.002


# --- corrélations ----------------------------------------------------------------------
def test_corr_matrix_values_and_guards():
    rng = np.random.default_rng(0)
    f = rng.standard_normal(200)
    values = np.column_stack([f, 2 * f + 1, -f, np.zeros(200), rng.standard_normal(200)])
    values[:150, 4] = np.nan  # 50 semaines communes seulement
    c = lv.corr_matrix(values, 199, window=104, min_obs=52)
    assert c[0, 1] == pytest.approx(1.0)
    assert c[0, 2] == pytest.approx(-1.0)
    assert c[0, 3] == 0.0  # série plate : covariance nulle
    assert np.isnan(c[0, 4])  # moins de 52 semaines communes
    assert np.allclose(np.diag(c), 1.0)
    assert np.allclose(np.nan_to_num(c), np.nan_to_num(c.T))


def test_corr_reads_only_the_past():
    rng = np.random.default_rng(1)
    values = rng.standard_normal((300, 4))
    before = lv.corr_matrix(values, 200)
    changed = values.copy()
    changed[201:] = rng.standard_normal((99, 4)) * 10 + 5
    assert np.allclose(lv.corr_matrix(changed, 200), before)
    changed[150, 0] += 3.0  # une semaine de la fenêtre : la corrélation bouge
    assert not np.allclose(lv.corr_matrix(changed, 200), before)


# --- choix des entrantes ---------------------------------------------------------------
def test_greedy_picks_the_decorrelated_entrant():
    rng = np.random.default_rng(2)
    f = rng.standard_normal(104)
    noise = lambda: 0.3 * rng.standard_normal(104)  # noqa: E731
    cols = {"a": f + noise(), "b": f + noise(), "c": f + noise(),     # panier corrélé
            "x": f + noise(), "y": rng.standard_normal(104),          # banc
            "z": rng.standard_normal(104)}
    ids = sorted(cols)
    corr = lv.corr_matrix(np.column_stack([cols[m] for m in ids]), 103)
    col = {m: j for j, m in enumerate(ids)}
    first = lv.greedy_entrants(corr, col, ["a", "b", "c"], ["x", "y", "z"], 1)
    assert first[0] in ("y", "z")
    both = lv.greedy_entrants(corr, col, ["a", "b", "c"], ["x", "y", "z"], 2)
    assert set(both) == {"y", "z"}  # x, corrélée au bloc, reste sur le banc


def test_greedy_is_sequential_and_breaks_ties_by_identifier():
    rng = np.random.default_rng(3)
    f, g = rng.standard_normal(104), rng.standard_normal(104)
    cols = {"a": f, "p": g + 0.01 * rng.standard_normal(104),
            "q": g + 0.01 * rng.standard_normal(104), "r": rng.standard_normal(104)}
    ids = sorted(cols)
    corr = lv.corr_matrix(np.column_stack([cols[m] for m in ids]), 103)
    col = {m: j for j, m in enumerate(ids)}
    picked = lv.greedy_entrants(corr, col, ["a"], ["p", "q", "r"], 2)
    # p et q sont quasi jumelles : la seconde entrante n'est pas la jumelle de la première
    assert not {"p", "q"} <= set(picked)
    flat = np.eye(3)
    assert lv.greedy_entrants(flat, {"m": 0, "n": 1, "o": 2}, [], ["o", "n", "m"], 2) == ["m", "n"]


def test_greedy_fails_closed():
    corr = np.array([[1.0, np.nan], [np.nan, 1.0]])
    with pytest.raises(ValueError):
        lv.greedy_entrants(corr, {"a": 0, "b": 1}, ["a"], ["b"], 1)
    with pytest.raises(ValueError):
        lv.greedy_entrants(np.eye(2), {"a": 0, "b": 1}, ["a"], ["b"], 2)


# --- crochets de simulate --------------------------------------------------------------
def test_entry_hook_reproduces_the_default_rule():
    ctx = _ctx(_returns(16, 420, _crashing, sd=0.01))
    default = lr.simulate(ctx, "enveloppe", 6, 2, 1)
    assert default.swaps > 0

    def by_score(d, present, bench, n):
        return sorted(bench, key=lambda m: (-ctx.scores[d][m], m))[:n]

    def top_score(size):
        first = ctx.scores[ctx.decisions[0]]
        return sorted(ctx.panel.ids, key=lambda m: (-first[m], m))[:size]

    hooked = lr.simulate(ctx, "enveloppe", 6, 2, 1, entry=by_score, initial=top_score)
    assert hooked.events == default.events
    assert np.array_equal(hooked.net, default.net)


def test_hooks_are_validated():
    ctx = _ctx(_returns(16, 420, _crashing, sd=0.01))
    with pytest.raises(ValueError):
        lr.simulate(ctx, "releg", 6, 2, 1, entry=lambda d, p, b, n: b[:n])
    with pytest.raises(ValueError):
        lr.simulate(ctx, "tout", initial=lambda size: ctx.panel.ids[:size])
    with pytest.raises(ValueError):
        lr.simulate(ctx, "enveloppe", 6, 2, 1, entry=lambda d, p, b, n: p[:n])
    with pytest.raises(ValueError):
        lr.simulate(ctx, "fixe", 6, initial=lambda size: ctx.panel.ids[:size - 1])


def test_variety_entry_lowers_the_basket_correlation():
    """Deux blocs : une majorité corrélée, une minorité indépendante. Après les krachs, la
    règle variete fait entrer la minorité et son panier est moins corrélé que celui au score."""
    rng = np.random.default_rng(4)
    weeks = _weeks(420)
    f = rng.standard_normal(420)
    returns = {}
    for i in range(16):
        base = f if i < 12 else rng.standard_normal(420)
        returns[f"s{i:02d}"] = {w: _crashing(i, t) + 0.01 * (base[t] + 0.5 * rng.standard_normal())
                                for t, w in enumerate(weeks)}
    ctx = _ctx(returns)
    var = lv.Variety(ctx)
    env = lr.simulate(ctx, "enveloppe", 6, 2, 1)
    vrt = lr.simulate(ctx, "enveloppe", 6, 2, 1, entry=var.entry())
    vin = lr.simulate(ctx, "enveloppe", 6, 2, 1, entry=var.entry(), initial=var.initial())
    assert vrt.swaps > 0
    assert var.basket_corr(vrt) < var.basket_corr(env)
    assert var.basket_corr(vin) <= var.basket_corr(vrt) + 1e-9


def test_random_entry_draws_from_the_bench_only():
    choose = lv.random_entry(np.random.default_rng(0))
    for _ in range(20):
        got = choose(0, ["a"], ["b", "c", "d"], 2)
        assert len(set(got)) == 2 and set(got) <= {"b", "c", "d"}


# --- grille et témoins -----------------------------------------------------------------
def test_verdict_grid_reading_order():
    def v(diff, lo, hi, p_holm, rank):
        return {"diff": diff, "ci95": [lo, hi], "p_holm": p_holm, "rank": rank}
    useful = {1: v(0.3, 0.05, 0.6, 0.01, 0.97), 2: v(-0.2, -0.5, -0.01, 0.9, 0.1),
              4: v(-0.2, -0.5, -0.01, 0.9, 0.1)}
    assert lv.verdict(useful) == "VARIETE UTILE"
    harmful = {t: v(-0.2, -0.5, 0.1, 0.9, 0.1) for t in (1, 2, 4)}
    assert lv.verdict(harmful) == "VARIETE NUISIBLE"
    flat = {t: v(0.05, -0.3, 0.4, 0.5, 0.6) for t in (1, 2, 4)}
    assert lv.verdict(flat) == "SANS EFFET MESURE"
    mixed = {1: v(0.2, -0.1, 0.5, 0.2, 0.9), 2: v(0.0, -0.3, 0.3, 0.5, 0.5),
             4: v(0.0, -0.3, 0.3, 0.5, 0.5)}
    assert lv.verdict(mixed) == "HORS GRILLE"


def test_witness_noise_is_not_utile():
    returns = _returns(16, 420, lambda i, t: 0.001, sd=0.02, seed=5)
    res = lv.measure(returns, random_draws=40, boot_draws=400)
    assert res["verdict"] != "VARIETE UTILE"
    assert all(v["p_holm"] > lv.UTILE_P for v in res["primary"].values())


def test_main_writes_json_with_string_keys(tmp_path, monkeypatch, capsys):
    returns = _returns(14, 420, _crashing, sd=0.01, seed=6)
    members = [{"id": k, "role": "candidate", "kind": "qc"} for k in returns]
    members.append({"id": "bench", "role": "benchmark", "kind": "qc"})
    monkeypatch.setattr(lc, "load_members", lambda path: members)
    monkeypatch.setattr(lc, "member_returns", lambda root, m: returns[m["id"]])
    out = tmp_path / "m.json"
    assert lv.main(["--traces-root", str(tmp_path), "--json", str(out),
                    "--random-draws", "10", "--boot-draws", "200"]) == 0
    data = json.loads(out.read_text(encoding="utf-8"))
    assert set(data["primary"]) == {str(t) for t in lr.TENURES}
    assert data["verdict"] in ("VARIETE UTILE", "VARIETE NUISIBLE", "SANS EFFET MESURE",
                               "HORS GRILLE")
    assert "bench" not in data["pool"]
    assert "Verdict :" in capsys.readouterr().out
