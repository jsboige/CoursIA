"""Tests for league_relegation.py — quarterly relegation of league sleeves (#30403).

Synthetic panels only, no network. The decisive tests are the two witnesses of the
pre-registration: `test_persistence_releg_beats_tout_and_fixe` (when rankings persist,
relegation follows the leaders) and `test_noise_releg_does_not_beat_hasard` (on pure noise,
the ranking carries no information, so `releg` sits inside the random draws), plus
`test_decisions_read_only_the_past` (no look-ahead in the replay).
"""

from __future__ import annotations

import datetime as dt
import json

import numpy as np
import pytest

import league_correlation as lc
import league_relegation as lr

START = "2010-01-01"  # un vendredi


def _weeks(n: int, start: str = START) -> list[str]:
    d = dt.date.fromisoformat(start)
    return [(d + dt.timedelta(days=7 * i)).isoformat() for i in range(n)]


def _returns(n_sleeves: int, n_weeks: int, mean_fn, sd: float = 0.01,
             seed: int = 0) -> dict[str, dict[str, float]]:
    rng = np.random.default_rng(seed)
    weeks = _weeks(n_weeks)
    return {f"s{i:02d}": {w: mean_fn(i, t) + sd * float(rng.standard_normal())
                          for t, w in enumerate(weeks)}
            for i in range(n_sleeves)}


def _rotating(i: int, t: int, n: int = 16, hot: int = 5, block: int = 104) -> float:
    """Groupe de `hot` poches gagnantes qui change en bloc toutes les `block` semaines."""
    return 0.004 if (i - hot * (t // block)) % n < hot else -0.001


def _ctx(returns: dict[str, dict[str, float]]) -> lr.Context:
    start, end, pool = lr.common_window(returns)
    return lr.make_context(lr.build_panel(returns, pool, start, end))


def test_fridays_follow_week_key():
    weeks = lr.fridays("2026-10-09", "2026-10-30")
    assert weeks == ["2026-10-09", "2026-10-16", "2026-10-23", "2026-10-30"]
    assert all(lc.week_key(w) == w for w in weeks)


def test_common_window_uses_long_series_and_drops_partial_ones():
    long_a = {w: 0.0 for w in _weeks(400)}
    long_b = {w: 0.0 for w in _weeks(380, "2010-03-05")}
    short = {w: 0.0 for w in _weeks(100, "2015-01-02")}
    start, end, pool = lr.common_window({"a": long_a, "b": long_b, "short": short})
    assert start == "2010-03-05"
    assert end == max(long_b)  # b finit avant a
    assert pool == ["a", "b"]


def test_missing_week_inside_window_is_zero_and_counted():
    returns = {"a": {w: 0.01 for w in _weeks(400)}, "b": {w: 0.02 for w in _weeks(400)}}
    hole = _weeks(400)[200]
    del returns["b"][hole]
    returns["a"]["2009-12-18"] = 0.05  # a commence deux semaines avant la fenêtre,
    # avec un trou le 2009-12-25 : avant la fenêtre, il n'est pas compté
    start, end, pool = lr.common_window(returns)
    panel = lr.build_panel(returns, pool, start, end)
    t = panel.weeks.index(hole)
    assert panel.returns[t, pool.index("b")] == 0.0
    assert panel.missing == {"a": 0, "b": 1}
    assert np.isnan(panel.returns[0, pool.index("b")])  # avant le début de b


def test_quarter_decisions_are_last_fridays_after_formation():
    weeks = _weeks(200)
    decisions = lr.quarter_decisions(weeks, 0)
    assert decisions[0] >= 51
    for t in decisions:
        d, nxt = dt.date.fromisoformat(weeks[t]), dt.date.fromisoformat(weeks[t + 1])
        assert d.month in (3, 6, 9, 12) and nxt.month != d.month
    assert weeks[decisions[0]] == "2010-12-31"
    assert len(weeks) - 1 not in decisions


def test_first_decision_of_the_preregistered_window():
    weeks = lr.fridays("2017-01-06", "2024-12-27")
    first = lr.quarter_decisions(weeks, weeks.index("2018-05-11"))[0]
    assert weeks[first] == "2019-06-28"


def test_persistence_releg_beats_tout_and_fixe():
    ctx = _ctx(_returns(16, 400, _rotating))
    tout = lr.simulate(ctx, "tout")
    fixe = lr.simulate(ctx, "fixe", 6)
    rel = lr.simulate(ctx, "releg", 6, 2, 1)
    assert rel.swaps > 0
    assert lr.sharpe(rel.net) > lr.sharpe(tout.net) + 0.5
    assert lr.sharpe(rel.net) > lr.sharpe(fixe.net) + 0.5


def test_noise_releg_does_not_beat_hasard():
    ctx = _ctx(_returns(16, 400, lambda i, t: 0.001, sd=0.02, seed=3))
    rel = lr.simulate(ctx, "releg", 6, 2, 1)
    draws = np.array([lr.sharpe(lr.simulate(ctx, "hasard", 6, 2, 1,
                                            rng=np.random.default_rng(s),
                                            forced_swaps=rel.swaps_by_decision).net)
                      for s in range(200)])
    assert rel.swaps > 0
    assert np.mean(draws < lr.sharpe(rel.net)) < lr.UTILE_RANK


def test_hasard_matches_the_swap_count_of_releg():
    ctx = _ctx(_returns(16, 400, _rotating))
    rel = lr.simulate(ctx, "releg", 6, 2, 1)
    rnd = lr.simulate(ctx, "hasard", 6, 2, 1, rng=np.random.default_rng(0),
                      forced_swaps=rel.swaps_by_decision)
    assert rnd.swaps_by_decision == rel.swaps_by_decision
    with pytest.raises(ValueError):
        lr.simulate(ctx, "hasard", 6, 2, 1)


def test_tenure_blocks_swaps():
    ctx = _ctx(_returns(16, 400, _rotating))
    short = lr.simulate(ctx, "releg", 6, 2, 1)
    long_ = lr.simulate(ctx, "releg", 6, 2, 4)
    never = lr.simulate(ctx, "releg", 6, 2, 1000)
    assert long_.swaps_by_decision[:4] == [0, 0, 0, 0]
    assert short.swaps > long_.swaps > 0
    assert never.swaps == 0
    assert np.allclose(never.net, lr.simulate(ctx, "fixe", 6).net)


def test_envelope_reads_only_the_past():
    col = np.full(300, 0.002)
    assert not lr.envelope_breach(col, 250)
    crash = col.copy()
    crash[225:251] = -0.02
    assert lr.envelope_breach(crash, 250)
    future = crash.copy()
    future[251:] = 0.5
    assert lr.envelope_breach(future, 250)
    calm_then_future_crash = col.copy()
    calm_then_future_crash[251:] = -0.5
    assert not lr.envelope_breach(calm_then_future_crash, 250)


def test_envelope_needs_104_reference_values():
    young = np.full(300, np.nan)
    young[150:] = 0.002
    young[225:251] = -0.02
    assert lr.envelope_breach(young, 250) is False  # 101 semaines de vie : 50 références
    young[97:150] = 0.002
    assert lr.envelope_breach(young, 250) is False  # 154 semaines : 103 références
    young[96] = 0.002
    assert lr.envelope_breach(young, 250)           # 155 semaines : 104 références


def test_decisions_read_only_the_past():
    returns = _returns(16, 400, _rotating)
    ctx = _ctx(returns)
    q = 6
    cut = ctx.decisions[q]
    perturbed = lr.Panel(ctx.panel.ids, ctx.panel.weeks, ctx.panel.returns.copy(),
                         ctx.panel.window_start, ctx.panel.missing)
    rng = np.random.default_rng(99)
    perturbed.returns[cut + 1:] = rng.normal(0.0, 0.05, perturbed.returns[cut + 1:].shape)
    ctx2 = lr.make_context(perturbed)
    for rule in ("releg", "enveloppe"):
        a = lr.simulate(ctx, rule, 6, 2, 1)
        b = lr.simulate(ctx2, rule, 6, 2, 1)
        assert a.swaps_by_decision[: q + 1] == b.swaps_by_decision[: q + 1]
        assert [e for e in a.events if e[0] <= ctx.panel.weeks[cut]] == \
               [e for e in b.events if e[0] <= ctx.panel.weeks[cut]]
        n = cut - ctx.decisions[0]
        assert np.allclose(a.net[:n], b.net[:n])


def test_cost_is_counted():
    ctx = _ctx(_returns(16, 400, _rotating))
    free = lr.simulate(ctx, "tout", fee=0.0)
    paid = lr.simulate(ctx, "tout", fee=0.0025)
    assert 1.0 + paid.net[0] == pytest.approx((1.0 - 0.0025) * (1.0 + free.net[0]))
    assert paid.cost == pytest.approx(0.0025 * 2.0 * paid.turnover)
    assert lr.metrics(paid)["cagr"] < lr.metrics(free)["cagr"]
    rel = lr.simulate(ctx, "releg", 6, 2, 1, fee=0.0025)
    fixe = lr.simulate(ctx, "fixe", 6, fee=0.0025)
    assert rel.swaps > 0 and rel.turnover > fixe.turnover


def test_bootstrap_is_reproducible():
    rng = np.random.default_rng(1)
    x, y = rng.normal(0.002, 0.01, 300), rng.normal(0.001, 0.01, 300)
    a = lr.bootstrap_sharpe_diff(x, y, draws=2000, seed=0)
    b = lr.bootstrap_sharpe_diff(x, y, draws=2000, seed=0)
    c = lr.bootstrap_sharpe_diff(x, y, draws=2000, seed=1)
    assert a == b
    assert a["p_one_sided"] != c["p_one_sided"]
    assert a["observed"] == pytest.approx(lr.sharpe(x) - lr.sharpe(y))
    same = lr.bootstrap_sharpe_diff(x, x, draws=500)
    assert same["observed"] == 0.0 and same["p_one_sided"] == 1.0


def test_holm_step_down():
    adj = lr.holm({1: 0.004, 2: 0.04, 4: 0.025})
    assert adj == pytest.approx({1: 0.012, 4: 0.05, 2: 0.05})


def _entry(sharpe=1.0, diff=0.0, ci=(-0.3, 0.3), p_holm=0.5, rank=0.6, above=True):
    return {"sharpe": sharpe, "diff": diff, "ci95": list(ci), "p_holm": p_holm,
            "rank": rank, "above_median": above}


def test_verdicts_follow_the_preregistration():
    assert lr.verdict({1: _entry(p_holm=0.01, rank=0.97), 2: _entry(), 4: _entry()}) \
        == "ROTATION UTILE"
    assert lr.verdict({1: _entry(p_holm=0.01, rank=0.90), 2: _entry(), 4: _entry()}) \
        == "ROTATION SANS COUT MESURE"
    harmful = {t: _entry(diff=-0.2, ci=(-0.5, 0.1)) for t in (1, 2, 4)}
    assert lr.verdict(harmful) == "ROTATION NUISIBLE"
    mixed = {1: _entry(diff=-0.2), 2: _entry(diff=-0.05, ci=(-0.1, -0.01)),
             4: _entry(diff=-0.3)}
    assert lr.verdict(mixed) == "ROTATION NUISIBLE"
    below_median = {t: _entry(above=False) for t in (1, 2, 4)}
    assert lr.verdict(below_median) == "HORS GRILLE"


def test_retained_tenure_prefers_the_longer_within_tolerance():
    primary = {1: _entry(sharpe=1.00), 2: _entry(sharpe=0.97), 4: _entry(sharpe=0.80)}
    assert lr.retained_tenure(primary) == 2
    primary[4] = _entry(sharpe=0.99)
    assert lr.retained_tenure(primary) == 4
    primary[4] = _entry(sharpe=2.0, diff=-0.2)  # nuisible : écartée
    assert lr.retained_tenure(primary) == 2
    assert lr.retained_tenure({1: _entry(diff=-0.2)}) is None


def test_main_keeps_qc_candidates_only(tmp_path, monkeypatch):
    synthetic = _returns(14, 400, _rotating)
    members = [{"id": k, "role": "candidate", "kind": "qc", "trace": k} for k in synthetic]
    members += [{"id": "core", "role": "core", "kind": "qc", "trace": "core"},
                {"id": "local", "role": "candidate", "kind": "local", "trace": "local"}]
    path = tmp_path / "members.json"
    path.write_text(json.dumps({"members": members}), encoding="utf-8")

    def fake_returns(root, member):
        if member["id"] not in synthetic:
            raise AssertionError(f"{member['id']} should not be read")
        return synthetic[member["id"]]

    monkeypatch.setattr(lc, "member_returns", fake_returns)
    out = tmp_path / "mesure.json"
    assert lr.main(["--traces-root", str(tmp_path), "--members", str(path), "--json", str(out),
                    "--random-draws", "5", "--boot-draws", "200"]) == 0
    res = json.loads(out.read_text(encoding="utf-8"))
    assert res["pool"] == sorted(synthetic)
    assert res["verdict"] in ("ROTATION UTILE", "ROTATION SANS COUT MESURE",
                              "ROTATION NUISIBLE", "HORS GRILLE")
    assert {c["size"] for c in res["configs"]} == set(lr.SIZES)
    assert set(res["primary"]) == {"1", "2", "4"}
    assert "Verdict" in lr.report(lr.measure(synthetic, random_draws=5, boot_draws=200))


def test_releg_swaps_needs_a_strictly_better_challenger():
    scores = {"a": 1.0, "b": 0.5, "c": 0.8, "d": 0.5}
    tenure = {"a": 1, "b": 1}
    # (b, c) passe ; (a, d) : d ne bat pas a, l'appariement s'arrête
    assert lr.releg_swaps(["a", "b"], tenure, scores, 2, 1) == [("b", "c")]
    # un challenger à égalité de score n'entre pas
    assert lr.releg_swaps(["a", "b"], tenure, {**scores, "c": 0.5}, 2, 1) == []


def test_releg_swaps_respects_tenure_and_k():
    scores = {"a": 0.1, "b": 0.2, "c": 0.9, "d": 0.8}
    assert lr.releg_swaps(["a", "b"], {"a": 0, "b": 1}, scores, 2, 1) == [("b", "c")]
    assert lr.releg_swaps(["a", "b"], {"a": 1, "b": 1}, scores, 1, 1) == [("a", "c")]
    assert lr.releg_swaps(["a", "b"], {"a": 1, "b": 1}, scores, 2, 2) == []


def test_releg_swaps_breaks_ties_by_identifier():
    scores = {"y": 0.1, "x": 0.1, "q": 0.5, "p": 0.5}
    assert lr.releg_swaps(["y", "x"], {"x": 1, "y": 1}, scores, 1, 1) == [("x", "p")]


@pytest.mark.parametrize("size,k,tenure_min", [(6, 2, 1), (6, 2, 2), (3, 1, 1)])
def test_decide_replays_simulate_step_by_step(size, k, tenure_min):
    ctx = _ctx(_returns(16, 400, _rotating))
    sim = lr.simulate(ctx, "releg", size, k, tenure_min)
    state, events = None, []
    for q, d in enumerate(ctx.decisions):
        res = lr.decide(ctx.panel, state, d, size=size, k=k, tenure_min=tenure_min)
        assert res["initial"] is (q == 0)
        assert len(res["holdings"]) == size
        assert sum(res["weights"].values()) == pytest.approx(1.0)
        events += [(res["week"], s["out"], s["in"]) for s in res["swaps"]]
        state = res
    assert sim.swaps > 0
    assert events == sim.events


def test_decide_initial_selection_is_the_first_roster_of_simulate():
    ctx = _ctx(_returns(16, 400, _rotating))
    d = ctx.decisions[0]
    res = lr.decide(ctx.panel, None, d, size=6)
    first = ctx.scores[d]
    assert set(res["holdings"]) == set(sorted(first, key=lambda m: (-first[m], m))[:6])
    assert set(res["holdings"].values()) == {0}
    assert res["swaps"] == [] and res["k"] == lr.swaps_for(6)


def test_decide_fails_closed():
    ctx = _ctx(_returns(16, 400, _rotating))
    d0, d1 = ctx.decisions[0], ctx.decisions[1]
    state = lr.decide(ctx.panel, None, d0, size=6)
    with pytest.raises(ValueError, match="not before"):
        lr.decide(ctx.panel, state, d0, size=6)
    with pytest.raises(ValueError, match="outside the pool"):
        lr.decide(ctx.panel, {"holdings": {**state["holdings"], "zz": 0}}, d1, size=7)
    with pytest.raises(ValueError, match="size is"):
        lr.decide(ctx.panel, state, d1, size=5)
    bad = {"holdings": {m: -1 for m in state["holdings"]}}
    with pytest.raises(ValueError, match="non-negative"):
        lr.decide(ctx.panel, bad, d1, size=6)
    with pytest.raises(ValueError, match="holdings"):
        lr.decide(ctx.panel, {"week": state["week"]}, d1, size=6)


def test_main_decide_chains_states(tmp_path, monkeypatch, capsys):
    synthetic = _returns(14, 400, _rotating)
    members = [{"id": k, "role": "candidate", "kind": "qc", "trace": k} for k in synthetic]
    path = tmp_path / "members.json"
    path.write_text(json.dumps({"members": members}), encoding="utf-8")
    monkeypatch.setattr(lc, "member_returns", lambda root, member: synthetic[member["id"]])
    start, end, pool = lr.common_window(synthetic)
    panel = lr.build_panel(synthetic, pool, start, end)
    week = panel.weeks[lr.quarter_decisions(panel.weeks, panel.window_start)[0]]
    base = ["--traces-root", str(tmp_path), "--members", str(path), "--decide", "--size", "6"]
    first, second = tmp_path / "etat.json", tmp_path / "suivant.json"
    assert lr.main(base + ["--week", week, "--json", str(first)]) == 0
    res1 = json.loads(first.read_text(encoding="utf-8"))
    assert res1["week"] == week and res1["initial"] and len(res1["holdings"]) == 6
    assert lr.main(base + ["--state", str(first), "--json", str(second)]) == 0
    res2 = json.loads(second.read_text(encoding="utf-8"))
    assert res2["week"] == end and not res2["initial"]
    assert "Décision `releg`" in capsys.readouterr().out
    # la même décision rejouée sur les mêmes traces est refusée
    assert lr.main(base + ["--state", str(second)]) == 2
    assert lr.main(base + ["--week", "2010-01-02"]) == 2
