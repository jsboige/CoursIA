"""Tests for league_local_series.py (#28992, #29376, #34206) on synthetic series, without network."""

from __future__ import annotations

import json

import pandas as pd
import pytest

import league_correlation as lc
import league_local_series as lls


def _fx(values, start="2025-01-06"):
    return pd.Series(values, index=pd.bdate_range(start, periods=len(values)))


def test_eur_account_is_identity():
    assert lls.to_account(["2025-01-06", "2025-01-07"], [0.01, -0.02], None, "EUR") == [0.01, -0.02]


def test_usd_conversion_compounds_fx_and_keeps_first_session():
    dates = ["2025-01-06", "2025-01-07", "2025-01-08"]
    fx = _fx([1.00, 1.01, 1.01])
    out = lls.to_account(dates, [0.005, 0.0, 0.02], fx, "USD")
    assert out[0] == pytest.approx(0.005)          # the account opens that day
    assert out[1] == pytest.approx(0.01)           # flat in EUR, +1 % on EURUSD
    assert out[2] == pytest.approx(0.02)           # EURUSD unchanged


def test_usd_conversion_carries_last_fx_close_over_a_missing_day():
    dates = ["2025-01-06", "2025-01-07", "2025-01-08"]
    fx = pd.Series([1.00, 1.02], index=pd.to_datetime(["2025-01-03", "2025-01-08"]))
    out = lls.to_account(dates, [0.0, 0.0, 0.0], fx, "USD")
    assert out[1] == pytest.approx(0.0)            # no close on the 7th: the 3rd carries over
    assert out[2] == pytest.approx(0.02)


def test_usd_conversion_refuses_a_first_session_without_fx():
    fx = _fx([1.0, 1.0], start="2025-01-07")
    with pytest.raises(ValueError, match="no EURUSD"):
        lls.to_account(["2025-01-06", "2025-01-07"], [0.0, 0.0], fx, "USD")


def test_unknown_account_is_refused():
    with pytest.raises(ValueError, match="EUR or USD"):
        lls.to_account(["2025-01-06"], [0.0], None, "GBP")


@pytest.mark.parametrize("candidate", sorted(lls.CANDIDATES))
def test_main_writes_a_series_league_correlation_reads(candidate, monkeypatch, tmp_path, capsys):
    mod = lls.CANDIDATES[candidate]["module"]
    dates = [d.strftime("%Y-%m-%d") for d in pd.bdate_range("2025-03-03", periods=30)]
    calls = []

    def fake_fetch(start, end, folder, *a, **kw):
        calls.append((start, end))
        (folder / "MMS.PA_x.csv").write_text("Date,Close\n", encoding="utf-8")
        return {}

    def fake_replay(closes, start, end, *a, **kw):
        print("chatty replay")                     # must not reach stdout
        return {"dates": dates, "net_returns": [0.001] * len(dates), "turnover": [0.0] * len(dates)}

    monkeypatch.setattr(mod, "fetch_closes", fake_fetch)
    monkeypatch.setattr(mod, "replay", fake_replay)
    monkeypatch.setattr(lls, "fetch_fx", lambda s, e, f: _fx([1.1] * 40, start="2025-02-24"))
    out_dir, closes_dir = tmp_path / "member", tmp_path / "closes"
    assert lls.main([candidate, "--out", str(out_dir), "--closes-dir", str(closes_dir),
                     "--end", "2025-05-01"]) == 0
    assert calls == [(lls.CANDIDATES[candidate]["start"], "2025-05-01")]
    assert "chatty" not in capsys.readouterr().out
    got_dates, equity = lc.local_daily_equity(out_dir / "series.csv")
    assert got_dates == dates
    assert equity[-1] == pytest.approx(1.001 ** len(dates))   # constant EURUSD: same returns
    prov = json.loads((out_dir / "provenance.json").read_text(encoding="utf-8"))
    assert prov["issue"] == lls.CANDIDATES[candidate]["issue"]
    assert prov["account"] == "USD" and prov["candidate"] == candidate
    assert "MMS.PA_x.csv" in prov["closes"] and len(prov["series_sha256"]) == 64


def test_league_members_hold_both_rotations_as_local_series():
    # The published measures read the series of `etf-rotation` on its first universe (#28992).
    # `etf-rotation-v2` (#34206) joins the matrix when its own series is deposited.
    members = {m["id"]: m for m in lc.load_members()}
    for candidate, issue in (("etf-rotation", 28992), ("canary-rotation", 29376)):
        m = members[candidate]
        assert m["kind"] == "local" and m["role"] == "candidate"
        assert m["issue"] == issue and m["trace"].startswith(f"{issue}-")
    for candidate in set(lls.CANDIDATES) & set(members):
        assert members[candidate]["issue"] == lls.CANDIDATES[candidate]["issue"]
    assert "etf-rotation" not in lls.CANDIDATES    # its old universe is no longer computable
