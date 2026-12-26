"""Tests for shadow_replay.py — frozen candidates, append-only CSV, local and QC replay (#18923).

The decisive tests are `test_replay_uses_frozen_code` and `test_plan_qc_extracts_frozen_files`:
after freezing, the strategy is edited and committed again; the replay must still use the frozen
version.
"""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import subprocess
from pathlib import Path
from zoneinfo import ZoneInfo

import numpy as np
import pytest

import shadow_replay
from shadow_replay import (
    _before_launch,
    append_retired,
    append_row,
    dead_lines,
    due,
    fingerprint,
    freeze,
    ingest_qc,
    load_registry,
    load_retired,
    load_rows,
    main,
    metrics,
    plan_qc,
    qc_benchmark_absent,
    qc_control_name,
    qc_freeze_control,
    QC_FROZEN_SESSIONS,
    QC_MAX_END_GAP_DAYS,
    qc_daily_equity,
    qc_entrypoint,
    qc_frozen_sessions,
    qc_project_file,
    qc_publication_witness,
    replay_local,
    save_registry,
    save_retired,
    us_equity_closures,
    validate,
    validate_retired,
)

SHA = "a" * 40


def _frozen(**overrides) -> list[dict]:
    kw = dict(id="demo-v1", kind="local", sha=SHA, frozen_on="2026-10-01",
              entrypoint="strat.py:run", params={"level": 1}, fee_model="5bps notional")
    kw.update(overrides)
    candidates: list[dict] = []
    freeze(candidates, **kw)
    return candidates


def _row(candidate="demo-v1", pass_date="2026-11-02", sha=SHA, frozen_on="2026-10-01") -> dict:
    return {"candidate": candidate, "sha": sha, "frozen_on": frozen_on, "pass_date": pass_date,
            "period_end": pass_date, "n_days": 22, "sharpe_net": 0.5, "cagr": 0.01,
            "max_drawdown": -0.02, "turnover": 0.001, "fees": 0.0002,
            "fee_model": "5bps notional"}


# ---------------------------------------------------------------- registre

def test_freeze_records_fingerprint_and_refuses_duplicate_id():
    candidates = _frozen()
    assert candidates[0]["fingerprint"] == fingerprint(candidates[0])
    with pytest.raises(ValueError, match="new id"):
        freeze(candidates, id="demo-v1", kind="local", sha=SHA, frozen_on="2026-10-02",
               entrypoint="strat.py:run", params={}, fee_model="5bps notional")


def test_freeze_rejects_unknown_kind_and_bad_date():
    with pytest.raises(ValueError, match="kind"):
        _frozen(kind="paper")
    with pytest.raises(ValueError):
        _frozen(frozen_on="01/10/2026")


def test_validate_detects_edit_after_freezing():
    candidates = _frozen()
    assert validate(candidates, []) == []
    candidates[0]["params"]["level"] = 2
    problems = validate(candidates, [])
    assert len(problems) == 1 and "fingerprint mismatch" in problems[0]


def test_validate_detects_removed_candidate_and_wrong_sha():
    candidates = _frozen()
    rows = [_row(), _row(candidate="gone-v1", pass_date="2026-11-03"),
            _row(pass_date="2026-12-01", sha="b" * 40)]
    problems = validate(candidates, rows)
    assert any("gone-v1" in p and "missing from the registry" in p for p in problems)
    assert any("2026-12-01" in p and "frozen sha/D" in p for p in problems)


def test_registry_round_trip(tmp_path):
    path = tmp_path / "shadow" / "registry.json"
    candidates = _frozen()
    save_registry(path, candidates)
    assert load_registry(path) == candidates
    assert load_registry(tmp_path / "absent.json") == []


# ---------------------------------------------------------------- CSV et echeances

def test_append_row_is_append_only_one_pass_per_month(tmp_path):
    path = tmp_path / "passes.csv"
    append_row(path, _row(pass_date="2026-11-02"))
    append_row(path, _row(pass_date="2026-12-01"))
    with pytest.raises(ValueError, match="already replayed in 2026-11"):
        append_row(path, _row(pass_date="2026-11-30"))
    rows = load_rows(path)
    assert [r["pass_date"] for r in rows] == ["2026-11-02", "2026-12-01"]
    assert path.read_text(encoding="utf-8").count("candidate,sha,") == 1


def test_due_skips_done_month_and_not_yet_frozen():
    candidates = _frozen()
    freeze(candidates, id="late-v1", kind="qc", sha=SHA, frozen_on="2026-11-15",
           entrypoint="qcproj:4242", params={}, fee_model="5bps notional")
    rows = load_rows(Path("absent.csv"))
    assert [c["id"] for c in due(candidates, rows, "2026-11-02")] == ["demo-v1"]
    assert [c["id"] for c in due(candidates, [_row()], "2026-11-20")] == ["late-v1"]
    assert [c["id"] for c in due(candidates, [_row()], "2026-12-01")] == ["demo-v1", "late-v1"]


# ---------------------------------------------------------------- candidates retirees

def _retired_entry(cid: str, **overrides) -> dict:
    entry = {"id": cid, "reason": "projet QC dans l'espace sponsorise", "issue": "#28997",
             "date": "2026-12-15"}
    entry.update(overrides)
    return entry


def test_due_exclut_les_candidates_retirees():
    # La candidate retiree reste au registre et reste gelee : seule la liste l'exclut du plan.
    candidates = _frozen()
    freeze(candidates, id="qc-v1", kind="qc", sha=SHA, frozen_on="2026-10-02",
           entrypoint="qcproj:4242", params={}, fee_model="5bps notional")
    retired = [_retired_entry("demo-v1")]
    assert [c["id"] for c in due(candidates, [], "2026-12-01", retired)] == ["qc-v1"]
    assert [c["id"] for c in due(candidates, [], "2026-12-01")] == ["demo-v1", "qc-v1"]


def test_validate_retired_refuse_une_candidate_absente_du_registre():
    candidates = _frozen()
    problems = validate_retired([_retired_entry("absent-v1")], candidates)
    assert any("absente du registre" in p for p in problems)
    assert validate_retired([_retired_entry("demo-v1")], candidates) == []


def test_validate_retired_refuse_un_champ_manquant_et_un_double():
    candidates = _frozen()
    incomplete = _retired_entry("demo-v1")
    del incomplete["issue"]
    problems = validate_retired([incomplete, _retired_entry("demo-v1")], candidates)
    assert any("champ manquant" in p for p in problems)
    assert any("deux fois" in p for p in problems)


def test_append_retired_est_en_ajout_seul(tmp_path):
    path = tmp_path / "retired.json"
    candidates = _frozen()
    freeze(candidates, id="qc-v1", kind="qc", sha=SHA, frozen_on="2026-10-02",
           entrypoint="qcproj:4242", params={}, fee_model="5bps notional")
    append_retired(path, _retired_entry("demo-v1"), candidates)
    first = path.read_text(encoding="utf-8")
    append_retired(path, _retired_entry("qc-v1", issue="#31996"), candidates)
    second = path.read_text(encoding="utf-8")
    # Ce qui etait deja ecrit ne bouge pas : la liste ne s'ecrit qu'en ajout.
    assert second.startswith(first[:first.index("}") + 1])
    entries = load_retired(path)
    assert entries[0] == _retired_entry("demo-v1")
    assert [e["id"] for e in entries] == ["demo-v1", "qc-v1"]


def test_append_retired_refuse_un_id_absent_du_registre_ou_deja_retire(tmp_path):
    path = tmp_path / "retired.json"
    candidates = _frozen()
    with pytest.raises(ValueError, match="absente du registre"):
        append_retired(path, _retired_entry("absent-v1"), candidates)
    append_retired(path, _retired_entry("demo-v1"), candidates)
    with pytest.raises(ValueError, match="already retired"):
        append_retired(path, _retired_entry("demo-v1"), candidates)


def test_le_cli_exclut_les_candidates_retirees_du_rejeu(tmp_path, capsys):
    reg = tmp_path / "registry.json"
    save_registry(reg, _frozen())
    save_retired(tmp_path / "retired.json", [_retired_entry("demo-v1")])
    rc = main(["--registry", str(reg), "--csv", str(tmp_path / "passes.csv"),
               "due", "--pass-date", "2026-12-01"])
    assert rc == 0
    assert capsys.readouterr().out.strip() == ""


def test_le_cli_refuse_une_liste_de_retirees_invalide(tmp_path, capsys):
    reg = tmp_path / "registry.json"
    save_registry(reg, _frozen())
    save_retired(tmp_path / "retired.json", [_retired_entry("absent-v1")])
    rc = main(["--registry", str(reg), "--csv", str(tmp_path / "passes.csv"),
               "due", "--pass-date", "2026-12-01"])
    assert rc == 1
    assert "absente du registre" in capsys.readouterr().out


# ---------------------------------------------------------------- metriques

DATES3 = ["2026-10-01", "2026-10-02", "2026-10-05"]


def test_metrics_match_definitions():
    rng = np.random.default_rng(18923)
    r = rng.normal(0.0004, 0.01, 504)
    days = np.busday_offset("2024-01-02", np.arange(504), roll="forward")
    dates = [str(d) for d in days]
    m = metrics(dates, r, np.full(504, 0.002), 0.0015)
    equity = np.cumprod(1 + r)
    years = (days[-1] - days[0]).astype(int) / 365.25
    assert m["n_days"] == 504
    assert m["sharpe_net"] == round(r.mean() / r.std(ddof=1) * np.sqrt(252), 4)
    assert m["cagr"] == round(equity[-1] ** (1 / years) - 1, 4)
    assert m["max_drawdown"] == round((equity / np.maximum.accumulate(equity) - 1).min(), 4)
    assert m["turnover"] == 0.002 and m["fees"] == 0.0015


def test_metrics_drawdown_on_known_path():
    m = metrics(DATES3, [0.10, -0.20, 0.05], [0, 0, 0], 0.0)
    assert m["max_drawdown"] == -0.2


def test_metrics_constant_returns_leave_sharpe_empty(tmp_path):
    m = metrics(DATES3, [0.001, 0.001, 0.001], [0, 0, 0], 0.0)
    assert m["sharpe_net"] is None and m["cagr"] > 0
    path = tmp_path / "passes.csv"
    append_row(path, {**_row(), **m})
    assert load_rows(path)[0]["sharpe_net"] == ""


def test_metrics_need_two_returns():
    with pytest.raises(ValueError):
        metrics(DATES3[:1], [0.01], [0.0], 0.0)
    with pytest.raises(ValueError, match="calendar day"):
        metrics(["2026-10-01", "2026-10-01"], [0.01, 0.02], [0.0, 0.0], 0.0)


# ---------------------------------------------------------------- rejeu local

STRATEGY = '''
from helper import daily_return

def run(start, end, level):
    import numpy as np
    dates = ["2026-10-01", "2026-10-02", "2026-10-05"]
    r = np.array([daily_return(level)] * 3)
    return {"dates": dates, "net_returns": r, "turnover": [0.01, 0.0, 0.0],
            "fees": 0.0005, "echo": [start, end]}
'''


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True,
                          capture_output=True, text=True,
                          encoding="utf-8", errors="replace").stdout.strip()


@pytest.fixture
def repo(tmp_path) -> Path:
    root = tmp_path / "repo"
    (root / "strats").mkdir(parents=True)
    _git(root.parent, "init", "-q", str(root))
    _git(root, "config", "user.email", "test@example.invalid")
    _git(root, "config", "user.name", "test")
    (root / "strats" / "strat.py").write_text(STRATEGY, encoding="utf-8")
    (root / "strats" / "helper.py").write_text(
        "def daily_return(level):\n    return 0.001 * level\n", encoding="utf-8")
    _git(root, "add", "strats")
    _git(root, "commit", "-q", "-m", "frozen version")
    return root


def test_replay_uses_frozen_code(repo, tmp_path):
    frozen_sha = _git(repo, "rev-parse", "HEAD")
    # The helper changes after freezing: the replay must ignore it.
    (repo / "strats" / "helper.py").write_text(
        "def daily_return(level):\n    return -0.05\n", encoding="utf-8")
    _git(repo, "commit", "-q", "-am", "later edit")

    candidates = _frozen(sha=frozen_sha, entrypoint="strats/strat.py:run")
    series = tmp_path / "series"
    row = replay_local(repo, candidates[0], "2026-11-02", series_dir=series)

    assert row["sha"] == frozen_sha and row["period_end"] == "2026-10-05"
    assert row["n_days"] == 3 and row["fees"] == 0.0005
    assert row["cagr"] > 0 and row["max_drawdown"] == 0.0
    assert (series / "demo-v1_2026-11-02.csv").read_text(encoding="utf-8").startswith(
        "date,net_return,turnover\n2026-10-01,0.001,0.01\n")
    # The temporary worktree is gone.
    assert len(_git(repo, "worktree", "list").splitlines()) == 1


def test_replay_reports_entrypoint_failure(repo):
    candidates = _frozen(sha=_git(repo, "rev-parse", "HEAD"), entrypoint="strats/strat.py:nope")
    with pytest.raises(RuntimeError, match="frozen entrypoint failed"):
        replay_local(repo, candidates[0], "2026-11-02")
    assert len(_git(repo, "worktree", "list").splitlines()) == 1


@pytest.mark.parametrize("args", [["validate"], ["due"], ["replay-local"],
                                  ["plan-qc", "--out-dir", "plans"]])
def test_le_cli_refuse_un_registre_absent(tmp_path, capsys, args):
    rc = main(["--registry", str(tmp_path / "absent.json"), "--csv", str(tmp_path / "passes.csv"),
               *args])
    assert rc == 1
    assert "registre absent" in capsys.readouterr().out


def test_une_candidate_locale_en_echec_n_arrete_pas_la_passe(repo, tmp_path, capsys):
    reg, out = tmp_path / "registry.json", tmp_path / "passes.csv"
    base = ["--registry", str(reg), "--csv", str(out)]
    for cid, func in (("a-panne", "absente"), ("b-saine", "run")):
        assert main(base + ["freeze", "--id", cid, "--kind", "local", "--sha", "HEAD",
                            "--entrypoint", f"strats/strat.py:{func}", "--params", '{"level": 2}',
                            "--fee-model", "5bps notional", "--frozen-on", "2026-10-01",
                            "--repo", str(repo)]) == 0
    capsys.readouterr()
    replay = base + ["replay-local", "--pass-date", "2026-11-02", "--repo", str(repo)]
    assert main(replay) == 1
    captured = capsys.readouterr()
    assert "FAILED a-panne: AttributeError" in captured.out
    assert "a-panne: frozen entrypoint failed" in captured.err
    assert [r["candidate"] for r in load_rows(out)] == ["b-saine"]

    # L'echec laisse une trace lisible par une machine, une ligne par tentative (#34206).
    assert main(replay) == 1
    rows = load_rows(tmp_path / "failures.csv")
    assert list(rows[0]) == shadow_replay.FAILURE_COLUMNS
    assert [(r["candidate"], r["pass_date"]) for r in rows] == [("a-panne", "2026-11-02")] * 2
    assert rows[0]["sha"] == load_registry(reg)[0]["sha"]
    assert rows[0]["cause"].startswith("AttributeError")
    capsys.readouterr()

    # La candidate en echec n'a pas de ligne : elle reste due, la saine ne l'est plus.
    assert main(base + ["due", "--pass-date", "2026-11-20"]) == 0
    assert [line.split()[0] for line in capsys.readouterr().out.splitlines()] == ["a-panne"]


# ---------------------------------------------------------------- lignes qui ne cotent plus

def _quotes(days, dead_from=None, volume=1000.0):
    """Une ligne qui monte de 0,1 % par seance, puis repete sa cloture sans volume."""
    rows, close = [], 100.0
    for i, day in enumerate(days):
        dead = dead_from is not None and i >= dead_from
        close = close if dead else close * 1.001
        rows.append((day, close, 0.0 if dead else volume))
    return rows


NOVEMBER = [str(d) for d in np.busday_offset("2026-11-02", np.arange(21), roll="forward")]


def test_dead_lines_refuse_un_fonds_ferme_dont_yahoo_repete_la_cloture():
    # La forme d'EQUA.PA au gel du 2026-12-01 : des lignes jusqu'au 30/11, plus aucune seance
    # vivante depuis le 23/11.
    quotes = {"VIVE": _quotes(NOVEMBER), "FERMEE": _quotes(NOVEMBER, dead_from=16)}
    assert NOVEMBER[15] == "2026-11-23" and NOVEMBER[-1] == "2026-11-30"
    assert dead_lines(quotes, "2026-12-01") == [
        "FERMEE (dernière séance vivante le 2026-11-23)"]


def test_dead_lines_refuse_une_serie_qui_s_arrete_ou_vide():
    quotes = {"VIVE": _quotes(NOVEMBER), "COUPEE": _quotes(NOVEMBER[:16]), "VIDE": []}
    assert dead_lines(quotes, "2026-12-01") == [
        "COUPEE (dernière séance vivante le 2026-11-23)", "VIDE (aucune séance vivante lue)"]


def test_dead_lines_accepte_une_ligne_peu_traitee():
    # Quatre seances sans echange a la fin : la cinquieme en partant de la fin suffit.
    quotes = {"VIVE": _quotes(NOVEMBER), "CREUSE": _quotes(NOVEMBER, dead_from=17)}
    assert dead_lines(quotes, "2026-12-01") == []
    # Une paire de change n'a jamais de volume : ses clotures qui bougent la disent vivante.
    assert dead_lines({"EURUSD": _quotes(NOVEMBER, volume=0.0)}, "2026-12-01") == []


def test_dead_lines_ne_lit_rien_a_partir_de_d():
    # Une reprise des echanges a D ou apres ne rachete pas la ligne.
    days = NOVEMBER + ["2026-12-01", "2026-12-02"]
    ferme = _quotes(NOVEMBER, dead_from=16) + [("2026-12-01", 50.0, 9.0), ("2026-12-02", 60.0, 9.0)]
    assert dead_lines({"VIVE": _quotes(days), "FERMEE": ferme}, "2026-12-01") == [
        "FERMEE (dernière séance vivante le 2026-11-23)"]


@pytest.mark.parametrize("quotes, message", [
    ({"A": []}, "aucune cotation lue avant"),
    ({"A": _quotes(NOVEMBER[:10])}, "18 jours avant"),
])
def test_dead_lines_refuse_un_calendrier_absent_ou_perime(quotes, message):
    # Toutes les lignes arretees ensemble : l'union des seances s'arrete avec elles.
    with pytest.raises(ValueError, match=message):
        dead_lines(quotes, "2026-12-01")


def test_cli_freeze_refuse_une_candidate_dont_une_ligne_ne_cote_plus(repo, tmp_path, capsys,
                                                                     monkeypatch):
    module = repo / "strats" / "lines.py"
    module.write_text("def symbols(extra=(), **_):\n    return ['VIVE', 'FONDS'] + list(extra)\n"
                      "def run(start, end, **params):\n    raise SystemExit('jamais appele')\n",
                      encoding="utf-8")
    _git(repo, "add", "strats/lines.py")
    _git(repo, "commit", "-m", "lines")
    sha = _git(repo, "rev-parse", "HEAD")
    # Le SHA gele fait foi : la version du disque, differente, n'est pas lue.
    module.write_text("def symbols(**_):\n    return []\n", encoding="utf-8")

    asked = []
    state = {"dead_from": 16}

    def fake_quotes(symbols, frozen_on):
        asked.append((symbols, frozen_on))
        return {s: _quotes(NOVEMBER, dead_from=state["dead_from"] if s == "FONDS" else None)
                for s in symbols}

    monkeypatch.setattr(shadow_replay, "fetch_quotes", fake_quotes)
    reg = tmp_path / "registry.json"
    cmd = ["--registry", str(reg), "--csv", str(tmp_path / "passes.csv"), "freeze", "--id", "l-v1",
           "--kind", "local", "--sha", sha, "--entrypoint", "strats/lines.py:run",
           "--params", '{"extra": ["PLUS"], "level": 1}', "--fee-model", "5bps notional",
           "--frozen-on", "2026-12-01", "--repo", str(repo)]
    assert main(cmd) == 1
    assert "INVALID l-v1: ligne qui ne cote plus : FONDS (dernière séance vivante le 2026-11-23)" \
        in capsys.readouterr().out
    assert not reg.exists()
    assert asked == [(["VIVE", "FONDS", "PLUS"], "2026-12-01")]

    # Controle positif : la meme candidate, une fois sa ligne vivante, se gele sans avertissement.
    state["dead_from"] = None
    assert main(cmd) == 0
    assert "WARNING" not in capsys.readouterr().err
    assert [c["id"] for c in load_registry(reg)] == ["l-v1"]


def test_cli_freeze_refuse_quand_les_cotations_ne_se_lisent_pas(repo, tmp_path, capsys,
                                                                monkeypatch):
    (repo / "strats" / "lines.py").write_text(
        "def symbols(**_):\n    return ['VIVE']\n", encoding="utf-8")
    _git(repo, "add", "strats/lines.py")
    _git(repo, "commit", "-m", "lines")
    monkeypatch.setattr(shadow_replay, "fetch_quotes", lambda symbols, d: {s: [] for s in symbols})
    reg = tmp_path / "registry.json"
    assert main(["--registry", str(reg), "--csv", str(tmp_path / "p.csv"), "freeze", "--id", "l-v1",
                 "--kind", "local", "--sha", "HEAD", "--entrypoint", "strats/lines.py:run",
                 "--fee-model", "5bps notional", "--frozen-on", "2026-12-01",
                 "--repo", str(repo)]) == 1
    assert "aucune cotation lue avant 2026-12-01" in capsys.readouterr().out
    assert not reg.exists()


def test_cli_freeze_avertit_quand_les_lignes_ne_sont_pas_declarees(repo, tmp_path, capsys):
    assert main(["--registry", str(tmp_path / "r.json"), "--csv", str(tmp_path / "p.csv"), "freeze",
                 "--id", "demo-v1", "--kind", "local", "--sha", "HEAD",
                 "--entrypoint", "strats/strat.py:run", "--fee-model", "5bps notional",
                 "--frozen-on", "2026-10-01", "--repo", str(repo)]) == 0
    assert "WARNING demo-v1: le module ne déclare pas symbols()" in capsys.readouterr().err


def test_cli_freeze_validate_replay(repo, tmp_path, capsys):
    reg, out = tmp_path / "registry.json", tmp_path / "passes.csv"
    base = ["--registry", str(reg), "--csv", str(out)]
    assert main(base + ["freeze", "--id", "demo-v1", "--kind", "local", "--sha", "HEAD",
                        "--entrypoint", "strats/strat.py:run", "--params", '{"level": 2}',
                        "--fee-model", "5bps notional", "--frozen-on", "2026-10-01",
                        "--repo", str(repo)]) == 0
    assert load_registry(reg)[0]["sha"] == _git(repo, "rev-parse", "HEAD")
    assert main(base + ["replay-local", "--pass-date", "2026-11-02", "--repo", str(repo)]) == 0
    assert main(base + ["due", "--pass-date", "2026-11-20"]) == 0
    assert main(base + ["validate"]) == 0
    printed = capsys.readouterr().out
    assert "OK 1 candidates, 1 passes" in printed
    assert json.loads(printed.splitlines()[1])["candidate"] == "demo-v1"

    # Editing the registry by hand makes every command refuse to run.
    data = json.loads(reg.read_text(encoding="utf-8"))
    data["candidates"][0]["params"]["level"] = 3
    reg.write_text(json.dumps(data), encoding="utf-8")
    assert main(base + ["replay-local", "--pass-date", "2026-12-01", "--repo", str(repo)]) == 1
    assert main(base + ["freeze", "--id", "demo-v2", "--kind", "local", "--sha", "HEAD",
                        "--entrypoint", "strats/strat.py:run", "--fee-model", "5bps notional",
                        "--repo", str(repo)]) == 1
    assert len(load_rows(out)) == 1 and len(load_registry(reg)) == 1


# ---------------------------------------------------------------- rejeu QuantConnect

NY = ZoneInfo("America/New_York")
QC_V1 = "VERSION = 1\n"


def _close_ts(day: str) -> int:
    """16:00 New York: the time QC stamps on a daily close."""
    return int(dt.datetime.combine(dt.date.fromisoformat(day), dt.time(16), tzinfo=NY).timestamp())


def _sessions(start: str, n: int) -> list[str]:
    return [str(d) for d in np.busday_offset(start, np.arange(n), roll="forward")]


def _calendar_sessions(start: str, n: int) -> list[str]:
    # Jours calendaires consecutifs -- une candidate crypto cote 7/7 et peut geler un
    # samedi, jour qu'aucun `np.busday_offset` ne produit (revue Hermes #24288 : les
    # fixtures en jours ouvrés ne peuvent PAS pinner l'ancrage calendaire du garde).
    d0 = dt.date.fromisoformat(start)
    return [str(d0 + dt.timedelta(days=i)) for i in range(n)]


def _chart(days: list[str], equity, fees: float = 0.0012, turnover: float = 1.6,
           shift: int = 0) -> dict:
    """Chart `shadow` as the candidate contract plots it: equity in e0..e4 in turn, cumulative
    costs at every close. `shift` décale le cycle d'un cran constant (cas
    `btc-voltarget-base`, #24153, où le premier point tombe dans e1)."""
    series = {f"e{k}": {"values": []} for k in range(5)}
    for i, (d, v) in enumerate(zip(days, equity)):
        series[f"e{(i + shift) % 5}"]["values"].append([_close_ts(d), float(v)])
    n = len(days)
    series["fees"] = {"values": [{"x": _close_ts(d), "y": fees * (i + 1) / n}
                                 for i, d in enumerate(days)]}
    series["turnover"] = {"values": [[_close_ts(d), turnover * (i + 1) / n]
                                     for i, d in enumerate(days)]}
    return {"name": "shadow", "series": series}


def _midnight_ts(day: str) -> int:
    """00:00 New York: the time QC stamps on a benchmark point, one per calendar day."""
    return int(dt.datetime.combine(dt.date.fromisoformat(day), dt.time(0), tzinfo=NY).timestamp())


def _benchmark(closes: list[float], start: str) -> dict:
    """Chart `Benchmark` as QC returns it: one point per calendar day, weekends included,
    where a closed market repeats the last close."""
    day0 = dt.date.fromisoformat(start)
    return {"name": "Benchmark", "series": {"Benchmark": {"values": [
        [_midnight_ts(str(day0 + dt.timedelta(days=i))), float(close)]
        for i, close in enumerate(closes)]}}}


def _live_benchmark(start: str, n_days: int) -> dict:
    """A published market: the close changes every day, so no session repeats."""
    return _benchmark([700.0 + i for i in range(n_days)], start)


def _benchmark_days(points: list[tuple[str, float]]) -> dict:
    """Chart `Benchmark` point by point, for a chart without one point per calendar day."""
    return {"name": "Benchmark", "series": {"Benchmark": {"values": [
        [_midnight_ts(day), float(close)] for day, close in points]}}}


# Graphique `Benchmark` du backtest 273d04de (projet 39243884), lu le 2026-11-25 : neuf
# points, un par jour de calendrier, du jeudi 12 au vendredi 20 novembre. Chaque point porte
# la cloture de la veille : celui du samedi 14 porte celle du vendredi 13 (754,37 differe de
# 757,12), le dimanche et le lundi la repetent (marche ferme). Le point du jeudi 19 et celui
# du vendredi 20 repetent aussi celui de la veille alors que le marche etait ouvert : les
# barres du mercredi 18 et du jeudi 19 n'etaient pas publiees au passage du vendredi 20.
BENCHMARK_273D04DE = [759.81, 757.12, 754.37, 754.37, 754.37, 739.95, 732.44, 732.44, 732.44]


def _qc_candidate(sha: str = SHA) -> dict:
    return _frozen(id="qc-demo", kind="qc", sha=sha, frozen_on="2025-10-01",
                   entrypoint="qcproj:4242", params={"weight": 0.6})[0]


def _qc_plan(candidate: dict, pass_date: str = "2025-11-14") -> dict:
    return {"candidate": candidate["id"], "sha": candidate["sha"],
            "frozen_on": candidate["frozen_on"], "pass_date": pass_date,
            "backtest_name": f"shadow-{candidate['id']}-{pass_date}"}


def _backtest(plan: dict, **overrides) -> dict:
    return {"name": plan["backtest_name"], "completed": True, "error": "", **overrides}


def _equity(n: int, seed: int = 18923) -> np.ndarray:
    return 100000 * np.cumprod(1 + np.random.default_rng(seed).normal(0.0004, 0.008, n))


@pytest.fixture
def qc_repo(tmp_path) -> Path:
    root = tmp_path / "qcrepo"
    (root / "qcproj" / "lib").mkdir(parents=True)
    _git(root.parent, "init", "-q", str(root))
    _git(root, "config", "user.email", "test@example.invalid")
    _git(root, "config", "user.name", "test")
    (root / "qcproj" / "main.py").write_bytes(QC_V1.encode())
    (root / "qcproj" / "lib" / "signals.py").write_text("LOOKBACK = 21\n", encoding="utf-8")
    (root / "qcproj" / "notes.md").write_text("not a project file\n", encoding="utf-8")
    _git(root, "add", "qcproj")
    _git(root, "commit", "-q", "-m", "frozen version")
    return root


def test_qc_entrypoint_parsing():
    assert qc_entrypoint(_qc_candidate()) == ("qcproj", 4242)
    assert qc_entrypoint({**_qc_candidate(), "entrypoint": "a/b/proj/:17"}) == ("a/b/proj", 17)
    for bad in ("4242", "qcproj:", "qcproj:abc"):
        with pytest.raises(ValueError, match="qc entrypoint"):
            qc_entrypoint({**_qc_candidate(), "entrypoint": bad})
    with pytest.raises(ValueError, match="not qc"):
        qc_entrypoint(_frozen()[0])


def test_plan_qc_extracts_frozen_files(qc_repo, tmp_path):
    frozen_sha = _git(qc_repo, "rev-parse", "HEAD")
    (qc_repo / "qcproj" / "main.py").write_text("VERSION = 2\n", encoding="utf-8")
    _git(qc_repo, "commit", "-q", "-am", "later edit")

    candidate = _qc_candidate(sha=frozen_sha)
    plan = plan_qc(qc_repo, candidate, "2025-11-14", tmp_path / "plans")
    target = tmp_path / "plans" / "qc-demo"

    assert (target / "files" / "main.py").read_text(encoding="utf-8") == QC_V1
    assert (target / "files" / "lib" / "signals.py").exists()
    assert not (target / "files" / "notes.md").exists()
    assert sorted(f["name"] for f in plan["files"]) == ["lib/signals.py", "main.py"]
    main_entry = next(f for f in plan["files"] if f["name"] == "main.py")
    assert main_entry["sha256"] == hashlib.sha256(QC_V1.encode()).hexdigest()
    assert plan["qc_project_id"] == 4242 and plan["sha"] == frozen_sha
    assert plan["parameters"] == {"start": "2025-10-01", "end": "2025-11-14", "weight": "0.6"}
    assert plan["backtest_name"] == "shadow-qc-demo-2025-11-14"
    assert plan["chart_start"] <= _close_ts("2025-10-01")
    assert plan["chart_end"] > _close_ts("2025-11-14")
    assert plan["benchmark_chart"] == "Benchmark"
    assert json.loads((target / "plan.json").read_text(encoding="utf-8")) == plan


def test_plan_qc_resolves_the_entrypoint_from_the_repo_root(qc_repo, tmp_path):
    # Le README lance la commande depuis un sous-dossier, avec --repo a sa valeur par defaut.
    candidate = _qc_candidate(sha=_git(qc_repo, "rev-parse", "HEAD"))
    plan = plan_qc(qc_repo / "qcproj" / "lib", candidate, "2025-11-14", tmp_path / "plans")
    assert sorted(f["name"] for f in plan["files"]) == ["lib/signals.py", "main.py"]
    assert (tmp_path / "plans" / "qc-demo" / "files" / "main.py").read_text(encoding="utf-8") == QC_V1

def test_plan_qc_rejects_reserved_params_and_empty_project(qc_repo, tmp_path):
    sha = _git(qc_repo, "rev-parse", "HEAD")
    reserved = _frozen(id="qc-demo", kind="qc", sha=sha, frozen_on="2025-10-01",
                       entrypoint="qcproj:4242", params={"start": "2020-01-01"})[0]
    with pytest.raises(ValueError, match="reserved"):
        plan_qc(qc_repo, reserved, "2025-11-14", tmp_path)
    empty = {**_qc_candidate(sha=sha), "entrypoint": "absent:4242"}
    with pytest.raises(ValueError, match="no .py file"):
        plan_qc(qc_repo, empty, "2025-11-14", tmp_path)


def test_qc_project_file_keeps_modules_and_drops_repo_tests():
    for kept in ("main.py", "lib/signals.py", "significance.py", "testing_utils.py",
                 "contest.py"):
        assert qc_project_file(kept), kept
    for dropped in ("tests/test_x.py", "tests/helpers.py", "lib/tests/x.py", "test_main.py",
                    "lib/signals_test.py", "conftest.py", "notes.md", "data.csv"):
        assert not qc_project_file(dropped), dropped


def test_plan_qc_leaves_the_repo_tests_out(qc_repo, tmp_path):
    # Cas btc-gate-settled (passe du 2026-12-01) : le projet QC gele ne porte pas les tests
    # du depot ; les mettre au plan rendait le passage impossible sans ecrire sur le projet.
    (qc_repo / "qcproj" / "tests").mkdir()
    (qc_repo / "qcproj" / "tests" / "test_execution.py").write_text("import pytest\n",
                                                                    encoding="utf-8")
    (qc_repo / "qcproj" / "conftest.py").write_text("", encoding="utf-8")
    (qc_repo / "qcproj" / "lib" / "signals_test.py").write_text("", encoding="utf-8")
    _git(qc_repo, "add", "qcproj")
    _git(qc_repo, "commit", "-q", "-m", "repo tests")
    candidate = _qc_candidate(sha=_git(qc_repo, "rev-parse", "HEAD"))
    plan = plan_qc(qc_repo, candidate, "2025-11-14", tmp_path / "plans")
    assert sorted(f["name"] for f in plan["files"]) == ["lib/signals.py", "main.py"]
    assert not (tmp_path / "plans" / "qc-demo" / "files" / "tests").exists()


def test_qc_daily_equity_merges_series_in_session_order():
    days = _sessions("2025-10-01", 12)
    equity = _equity(12)
    dates, values = qc_daily_equity(_chart(days, equity))
    assert dates == days
    assert values == pytest.approx(list(equity))


def test_qc_daily_equity_detects_lost_point():
    days = _sessions("2025-10-01", 12)
    chart = _chart(days, _equity(12))
    del chart["series"]["e2"]["values"][1]      # session 7 never reached the chart
    with pytest.raises(ValueError, match="interleaving broken at point 7"):
        qc_daily_equity(chart)


def test_qc_daily_equity_detects_two_points_on_one_session():
    days = _sessions("2025-10-01", 10)
    chart = _chart(days, _equity(10))
    # Point 5 (e0) lands one hour after point 4 (e4), on the same session: the cycle holds.
    chart["series"]["e0"]["values"][1][0] = _close_ts(days[4]) + 3600
    with pytest.raises(ValueError, match="same session"):
        qc_daily_equity(chart)


def test_qc_daily_equity_accepts_short_window():
    days = _sessions("2025-10-01", 3)           # e3 and e4 stay empty: cycle open, not broken
    dates, values = qc_daily_equity(_chart(days, _equity(3)))
    assert dates == days
    assert len(values) == 3


def test_qc_daily_equity_refuses_series_gap():
    days = _sessions("2025-10-01", 12)
    chart = _chart(days, _equity(12))
    chart["series"]["e3"]["values"] = []        # a hole inside the cycle
    with pytest.raises(ValueError, match="contiguous prefix"):
        qc_daily_equity(chart)


def test_qc_daily_equity_admits_a_constant_shift_anchored_on_the_window():
    # Cas btc-voltarget-base (#24153) : la candidate incremente son compteur avant le
    # modulo, donc la premiere seance tombe dans e1 et le cycle est decale d'un cran sans
    # qu'aucun point ne manque. Admis parce que le premier point EST la premiere seance de
    # la fenetre : rien n'a pu etre perdu avant lui.
    days = _sessions("2025-10-01", 7)
    equity = _equity(7)
    dates, values = qc_daily_equity(_chart(days, equity, shift=1), window_start=days[0])
    assert dates == days
    assert values == pytest.approx(list(equity))


def test_qc_daily_equity_refuses_a_shift_not_anchored_on_the_window():
    # Meme decalage, mais le premier point tombe le deuxieme jour de la fenetre : la
    # premiere seance a disparu avant le premier point, et le decalage ne l'explique pas.
    days = _sessions("2025-10-01", 7)
    chart = _chart(days[1:], _equity(6), shift=1)
    with pytest.raises(ValueError, match="not the first session of the window"):
        qc_daily_equity(chart, window_start=days[0])


def test_qc_daily_equity_refuses_a_shift_without_window_start():
    # Appel direct sans fenetre (`league_correlation`) : le cycle doit partir de e0,
    # faute de reference pour distinguer un decalage d'un point perdu -> fail-CLOSED.
    days = _sessions("2025-10-01", 7)
    with pytest.raises(ValueError, match="starts at e1"):
        qc_daily_equity(_chart(days, _equity(7), shift=1))


def test_qc_daily_equity_accepts_a_saturday_freeze_shifted_cycle():
    # Le cas REEL de #24153 : `btc-voltarget-base` a gele le samedi 2026-10-17 (Bitfinex
    # cote 7/7) et le cycle part de e1. Un ancrage en jours ouvrés roulerait la premiere
    # seance au lundi 19 et refuserait sous un autre message le cas meme que le garde
    # doit admettre. En jours calendaires : premiere seance = date de gel -> admis.
    days = _calendar_sessions("2026-10-17", 6)  # samedi -> jeudi
    assert dt.date.fromisoformat(days[0]).weekday() == 5  # samedi, pinné
    dates, _ = qc_daily_equity(_chart(days, _equity(6), shift=1),
                               window_start=days[0])
    assert dates == days


def test_qc_daily_equity_refuses_a_lost_first_session_on_calendar_days():
    # Contre-epreuve sur les memes jours calendaires : la premiere seance (samedi) est
    # reellement perdue -- le premier point tombe au dimanche. Refuse, alors que
    # l'ancrage en jours ouvrés l'admettait (samedi roule au lundi = lundi observe).
    days = _calendar_sessions("2026-10-17", 6)
    with pytest.raises(ValueError, match="not the first session of the window"):
        qc_daily_equity(_chart(days[1:], _equity(5), shift=1),
                        window_start=days[0])


def test_ingest_qc_accepts_the_btc_voltarget_shift():
    # Le passage lui-meme : `ingest_qc` ancre le decalage sur la date de gel du plan, et la
    # ligne produite couvre la fenetre entiere. Candidate gelee le premier jour des
    # seances, comme dans le cas reel (`frozen_on` = premiere seance de la fenetre).
    days = _sessions("2025-11-10", 5)
    candidate = _frozen(id="qc-shift", kind="qc", sha=SHA, frozen_on=days[0],
                        entrypoint="qcproj:4242", params={"weight": 0.6})[0]
    plan = _qc_plan(candidate, pass_date=days[-1])
    row = ingest_qc(candidate, plan, _backtest(plan),
                    _chart(days, _equity(5), shift=1), _live_benchmark(days[0], 12))
    assert row["period_end"] == days[-1]
    assert row["n_days"] == 4


def test_ingest_qc_refuses_a_shifted_chart_whose_first_session_is_missing():
    # Contre-epreuve au niveau du passage : decale ET ampute de sa premiere seance, le
    # graphique ne passe pas, meme avec la fenetre du plan.
    days = _sessions("2025-11-10", 5)
    candidate = _frozen(id="qc-shift", kind="qc", sha=SHA, frozen_on=days[0],
                        entrypoint="qcproj:4242", params={"weight": 0.6})[0]
    plan = _qc_plan(candidate, pass_date=days[-1])
    with pytest.raises(ValueError, match="not the first session of the window"):
        ingest_qc(candidate, plan, _backtest(plan),
                  _chart(days[1:], _equity(4), shift=1), _live_benchmark(days[0], 12))


def _crypto_passage():
    """Candidate 7/7 gelee un vendredi, passee le samedi de la semaine suivante (16 seances)."""
    days = _calendar_sessions("2025-10-31", 16)
    candidate = _frozen(id="qc-crypto", kind="qc", sha=SHA, frozen_on=days[0],
                        entrypoint="qcproj:4242", params={})[0]
    plan = _qc_plan(candidate, pass_date=days[-1])
    return days, candidate, plan, _chart(days, _equity(16)), _live_benchmark(days[0], 17)


def test_ingest_qc_drops_the_unclosed_session_of_a_7_7_candidate():
    # Cas btc-voltarget-base (passe du 2026-12-01) : le backtest lance le matin de D trace un
    # point pour la seance D, qui n'est pas close. Ce point -- equite et couts -- sort avant
    # le compte : 15 dates de cotation, 15 clotures gardees, la derniere celle de D-1.
    days, candidate, plan, chart, benchmark = _crypto_passage()
    backtest = _backtest(plan, tradeableDates=15, created=f"{days[-1]} 07:23:51")
    row = ingest_qc(candidate, plan, backtest, chart, benchmark)
    assert row["period_end"] == days[-2]
    assert row["n_days"] == 14


def test_ingest_qc_counts_every_point_traced_before_the_launch():
    # Contre-epreuve : la coupe ne touche que les points posterieurs au lancement. Lance le
    # lendemain du passage, le meme graphique garde ses 16 clotures et la borne
    # `tradeableDates` refuse toujours le point de trop ; sans heure de lancement, rien
    # n'est coupe.
    days, candidate, plan, chart, benchmark = _crypto_passage()
    day_after = str(dt.date.fromisoformat(days[-1]) + dt.timedelta(days=1))
    for backtest in (_backtest(plan, tradeableDates=15, created=f"{day_after} 07:23:51"),
                     _backtest(plan, tradeableDates=15)):
        with pytest.raises(ValueError, match="16 equity points exceed 15 tradeable dates"):
            ingest_qc(candidate, plan, backtest, chart, benchmark)


def test_before_launch_keeps_the_point_traced_at_the_launch_instant():
    # Charniere de la coupe : un point horodate a l'instant exact du lancement est garde
    # (borne inclusive), le point suivant d'une seconde sort. Les deux formes de point du
    # graphique QC (dict `x`/`y` et liste `[x, y]`) suivent la meme borne.
    launch = dt.datetime(2026, 12, 1, 7, 23, 51, tzinfo=dt.timezone.utc)
    t = int(launch.timestamp())
    chart = {"name": "Strategy Equity", "series": {
        "Equity": {"values": [{"x": t - 86400, "y": 1.0}, {"x": t, "y": 2.0},
                              {"x": t + 1, "y": 3.0}]},
        "Return": {"values": [[t - 86400, 0.1], [t, 0.2], [t + 1, 0.3]]},
    }}
    cut = _before_launch(chart, launch)
    assert [v["x"] for v in cut["series"]["Equity"]["values"]] == [t - 86400, t]
    assert [v[0] for v in cut["series"]["Return"]["values"]] == [t - 86400, t]
    assert cut["name"] == "Strategy Equity"
    # Une heure de lancement naive se lit en UTC.
    naive = _before_launch(chart, launch.replace(tzinfo=None))
    assert naive["series"] == cut["series"]


def test_ingest_qc_accepts_short_window_ending_near_the_pass_date():
    # Fenetre courte (trois seances) dont la derniere cloture est proche de la date de
    # passage : les comptes n'ont pas besoin d'etre egaux, la complétude se lit au
    # calendrier.
    candidate = _qc_candidate()
    plan = _qc_plan(candidate)
    days = _sessions("2025-11-10", 3)
    row = ingest_qc(candidate, plan, _backtest(plan, tradeableDates=9),
                    _chart(days, _equity(3)), _live_benchmark(days[0], 10))
    assert row["period_end"] == days[-1]


def test_ingest_qc_accepts_universe_dates_beyond_the_traced_closes():
    # Cas fs774 (passe du 2026-10-27) : la candidate declare un `add_universe` de 500
    # titres et une donnee CBOE, donc `tradeableDates` (22) depasse les clotures SPY
    # tracees (15). L'ancienne garde d'egalite refusait ce graphique complet ; la
    # derniere cloture (vendredi 23) reste recente au regard du passage (mardi 27).
    candidate = _qc_candidate()
    plan = _qc_plan(candidate, pass_date="2026-10-27")
    days = _sessions("2026-10-05", 15)
    assert days[-1] == "2026-10-23"
    row = ingest_qc(candidate, plan, _backtest(plan, tradeableDates=22),
                    _chart(days, _equity(15)), _live_benchmark(days[0], 24))
    assert row["period_end"] == "2026-10-23" and row["n_days"] == 14


def test_ingest_qc_refuses_trailing_truncation():
    # Chart ampute de ses dix dernieres seances : le cycle e0..e4 reste intact, seule
    # la derniere cloture (2025-10-30, quinze jours avant le passage) trahit la coupe.
    candidate = _qc_candidate()
    plan = _qc_plan(candidate)
    days = _sessions("2025-10-01", 32)
    equity = _equity(32)
    chart = _chart(days[:22], equity[:22])
    with pytest.raises(ValueError, match="chart truncated or incomplete"):
        ingest_qc(candidate, plan, _backtest(plan, tradeableDates=32), chart,
                  _live_benchmark(days[0], 40))


def test_ingest_qc_matches_direct_metrics(tmp_path):
    candidate = _qc_candidate()
    plan = _qc_plan(candidate)
    days = _sessions("2025-10-01", 32)
    equity = _equity(32)
    row = ingest_qc(candidate, plan, _backtest(plan), _chart(days, equity),
                    _live_benchmark(days[0], 48), series_dir=tmp_path / "series")

    returns = equity[1:] / equity[:-1] - 1
    expected = metrics(days, returns, np.full(31, 1.6 / 31), 0.0012)
    assert row == {"candidate": "qc-demo", "sha": SHA, "frozen_on": "2025-10-01",
                   "pass_date": "2025-11-14", "period_end": days[-1],
                   "fee_model": "5bps notional", **expected}
    assert row["n_days"] == 31 and row["turnover"] == round(1.6 / 31, 6)
    series = (tmp_path / "series" / "qc-demo_2025-11-14.csv").read_text(encoding="utf-8")
    assert series.startswith(f"date,equity\n{days[0]},{float(equity[0])}\n")
    assert len(series.splitlines()) == 33


@pytest.mark.parametrize("change, exc, message", [
    (lambda bt, plan, chart: bt.update(completed=False), ValueError, "not completed"),
    (lambda bt, plan, chart: bt.update(completed=""), ValueError, "not completed"),
    (lambda bt, plan, chart: bt.update(name="other"), ValueError, "is not 'shadow-qc-demo"),
    (lambda bt, plan, chart: bt.update(error="Runtime Error"), RuntimeError, "backtest failed"),
    (lambda bt, plan, chart: plan.update(sha="b" * 40), ValueError, "plan does not match"),
    (lambda bt, plan, chart: plan.update(pass_date="2025-11-05"), ValueError, "outside"),
    (lambda bt, plan, chart: chart["series"]["fees"]["values"].pop(), ValueError, "last fees"),
    (lambda bt, plan, chart: chart["series"].pop("turnover"), ValueError, "missing series"),
    (lambda bt, plan, chart: bt.update(tradeableDates=9), ValueError, "9 tradeable dates"),
])
def test_ingest_qc_refuses(change, exc, message):
    candidate = _qc_candidate()
    plan = _qc_plan(candidate)
    bt = _backtest(plan)
    chart = _chart(_sessions("2025-10-01", 32), _equity(32))
    change(bt, plan, chart)
    with pytest.raises(exc, match=message):
        ingest_qc(candidate, plan, bt, chart, _live_benchmark("2025-10-01", 48))


def test_ingest_qc_refuses_equity_before_freezing():
    candidate = _qc_candidate()
    plan = _qc_plan(candidate)
    chart = _chart(_sessions("2025-09-29", 20), _equity(20))
    with pytest.raises(ValueError, match="outside 2025-10-01"):
        ingest_qc(candidate, plan, _backtest(plan), chart, _live_benchmark("2025-09-29", 32))


def _passage_273d04de():
    """Le passage de `short-intl-v2` du 2026-11-20 (backtest 273d04de), tel que la plateforme
    l'a rendu : six seances, l'equite figee du 17 au 19 novembre (100 112,3408 trois fois),
    les frais et la rotation figes avec elle."""
    days = ["2026-11-12", "2026-11-13", "2026-11-16", "2026-11-17", "2026-11-18", "2026-11-19"]
    chart = _chart(days, [100437.8878, 100261.0932, 100112.3193, 100112.3408, 100112.3408,
                          100112.3408], fees=0.0007117, turnover=0.9904392)
    candidate = _frozen(id="short-intl-v2", kind="qc", sha=SHA, frozen_on=days[0],
                        entrypoint="qcproj:4242", params={"weight": 0.6})[0]
    plan = _qc_plan(candidate, pass_date="2026-11-20")
    return candidate, plan, _backtest(plan), chart


def test_qc_frozen_sessions_reads_the_measured_tail():
    # Les points du jeudi 19 et du vendredi 20 repetent celui de la veille : les barres du
    # mercredi 18 et du jeudi 19 n'etaient pas publiees. Le dimanche 15 et le lundi 16
    # repetent aussi le vendredi 13 : le marche etait ferme, rien ne compte.
    benchmark = _benchmark(BENCHMARK_273D04DE, "2026-11-12")
    assert qc_frozen_sessions(benchmark, "2026-11-20") == ["2026-11-18", "2026-11-19"]


def test_qc_frozen_sessions_ignores_closed_days():
    # Un passage le lundi 16 lit deux points qui repetent celui du vendredi 13 : le marche
    # etait ferme samedi 14 et dimanche 15.
    assert qc_frozen_sessions(_benchmark([759.81, 757.12, 754.37, 754.37, 754.37],
                                         "2026-11-12"), "2026-11-16") == []


def test_qc_frozen_sessions_does_not_reset_the_run_over_a_weekend():
    # Barres du jeudi 19 et du vendredi 20 non publiees, passage le lundi 23 : les points
    # du samedi et du dimanche repetent aussi, sans interrompre la suite.
    benchmark = _benchmark([701.0, 700.0, 700.0, 700.0, 700.0, 700.0], "2026-11-18")
    assert qc_frozen_sessions(benchmark, "2026-11-23") == ["2026-11-19", "2026-11-20"]


def test_qc_frozen_sessions_stops_at_the_pass_date():
    # Le point du passage (jeudi 19) porte la barre du mercredi 18 : sa repetition est
    # comptee. Un point d'apres porterait la seance du passage, hors fenetre.
    assert qc_frozen_sessions(_benchmark([700.0, 701.0, 701.0, 701.0], "2026-11-17"),
                              "2026-11-19") == ["2026-11-18"]


def test_qc_frozen_sessions_skips_a_market_holiday():
    # Jeudi de Thanksgiving 2026 (26/11) : le marche est ferme, le point du vendredi 27
    # repete celui du jeudi. Le calendrier le dit ferme : rien ne compte, une seule seance
    # recopiee suffisant desormais au refus (#30061).
    assert QC_FROZEN_SESSIONS == 1
    assert qc_frozen_sessions(_benchmark([700.0, 701.0, 702.0, 702.0], "2026-11-24"),
                              "2026-11-27") == []
    # La seance du mercredi 25 se lit a travers le jeudi ferme, avec ou sans son point.
    assert qc_frozen_sessions(_benchmark([700.0, 701.0, 701.0, 701.0], "2026-11-24"),
                              "2026-11-27") == ["2026-11-25"]
    assert qc_frozen_sessions(_benchmark_days([("2026-11-24", 700.0), ("2026-11-25", 701.0),
                                               ("2026-11-27", 701.0)]),
                              "2026-11-27") == ["2026-11-25"]


def test_qc_frozen_sessions_refuses_one_late_session():
    # Cas nominal du 02/12 (#30061) : le passage est lance avant la publication de la
    # seance du 01/12, le point du 02 repete celui du 01. Une seule seance recopiee : le
    # seuil de deux l'admettait, le seuil d'une seance la rend.
    assert qc_frozen_sessions(_benchmark([700.0, 701.0, 701.0], "2026-11-30"),
                              "2026-12-02") == ["2026-12-01"]


def test_us_equity_closures_follows_the_nyse_calendar():
    assert sorted(us_equity_closures(2026)) == [
        "2026-01-01", "2026-01-19", "2026-02-16", "2026-04-03", "2026-05-25",
        "2026-06-19", "2026-07-03", "2026-09-07", "2026-11-26", "2026-12-25"]
    # Noel 2027 tombe un samedi : la bourse ferme le vendredi 24. Le 1er janvier 2028 tombe
    # aussi un samedi, mais la bourse cote le vendredi 31 decembre 2027 (regle 7.2).
    assert "2027-12-24" in us_equity_closures(2027)
    assert "2027-12-31" not in us_equity_closures(2027)
    assert not any(d.startswith("2028-01-") and d < "2028-01-03"
                   for d in us_equity_closures(2028))
    # Juneteenth observe depuis 2022 (dimanche 19 juin 2022 -> lundi 20) ; deuil national
    # du 09/01/2025.
    assert "2022-06-20" in us_equity_closures(2022)
    assert "2025-01-09" in us_equity_closures(2025)


def test_qc_frozen_sessions_keeps_only_the_trailing_run():
    # Une repetition isolee en cours de fenetre (point du mercredi 25) n'affecte pas la fin.
    assert qc_frozen_sessions(_benchmark([700.0, 701.0, 701.0, 702.0, 703.0, 704.0],
                                         "2026-11-23"), "2026-11-28") == []


def test_qc_frozen_sessions_reads_the_stop_sample_of_the_last_day():
    # Un backtest qui s'arrete en cours de jour ajoute un point a son heure d'arret (cas
    # mesure sur `controle-v2-sans-defaut`, 2026-11-10 a 19:00). Pris apres la cloture du
    # 10, il la lit : publiee s'il differe du point de minuit, recopiee s'il l'egale (regle
    # de `_check_last_close_published`). La date se lit, elle, par son point de minuit.
    def stopped(last: float) -> dict:
        return {"name": "Benchmark", "series": {"Benchmark": {"values": [
            [_midnight_ts("2026-11-09"), 74825.0], [_midnight_ts("2026-11-10"), 74780.0],
            [_midnight_ts("2026-11-10") + 19 * 3600, last]]}}}

    assert qc_frozen_sessions(stopped(73797.0), "2026-11-11") == []
    assert qc_frozen_sessions(stopped(74780.0), "2026-11-11") == ["2026-11-10"]


def test_qc_frozen_sessions_keeps_the_run_over_a_weekend_without_points():
    # Meme week-end que le test precedent, sans ses deux points : l'ecart du vendredi 20
    # au lundi 23 ne laisse passer qu'un samedi et un dimanche, et le point du lundi
    # porte toujours la cloture du vendredi. La seance du vendredi se lit.
    benchmark = _benchmark_days([("2026-11-17", 100.0), ("2026-11-18", 100.0),
                                 ("2026-11-19", 100.0), ("2026-11-20", 100.0),
                                 ("2026-11-23", 100.0)])
    assert qc_frozen_sessions(benchmark, "2026-11-23") == [
        "2026-11-17", "2026-11-18", "2026-11-19", "2026-11-20"]


def test_qc_frozen_sessions_refuses_a_coverage_break_in_the_tail():
    # Lundi 16 et mardi 17 a 100, puis vendredi 20 a 101 : aucun point le mercredi 18 ni
    # le jeudi 19. Le graphique dit qu'une cloture au moins est arrivee dans le trou, sans
    # dire laquelle : la derniere seance avant le passage peut etre recopiee. Le temoin
    # est incomplet, il ne fonde ni un refus ni une admission.
    benchmark = _benchmark_days([("2026-11-16", 100.0), ("2026-11-17", 100.0),
                                 ("2026-11-20", 101.0)])
    with pytest.raises(ValueError, match=r"no point on 2026-11-18, 2026-11-19.*no trailing run"):
        qc_frozen_sessions(benchmark, "2026-11-20")


def test_qc_frozen_sessions_returns_a_run_established_after_a_coverage_break():
    # Aucun point le mercredi 18, mais le jeudi 19 et le vendredi 20 se suivent et se
    # repetent : la seance du jeudi est recopiee, etablie, et suffit au refus. Le trou plus
    # tot n'a plus a etre tranche.
    benchmark = _benchmark_days([("2026-11-16", 100.0), ("2026-11-17", 100.0),
                                 ("2026-11-19", 101.0), ("2026-11-20", 101.0)])
    assert qc_frozen_sessions(benchmark, "2026-11-20") == ["2026-11-19"]


def test_qc_frozen_sessions_refuses_a_chart_that_stops_before_the_pass_date():
    # Meme graphique, passage lu le samedi 21 : le point du vendredi 20 est la derniere
    # date lue, et la seance du vendredi n'a pas de point suivant qui la tranche. La
    # repetition du jeudi plaide pour une suite figee qui pourrait l'inclure : la
    # couverture s'arrete avant le passage, le temoin est incomplet.
    benchmark = _benchmark_days([("2026-11-19", 101.0), ("2026-11-20", 101.0)])
    with pytest.raises(ValueError,
                       match=r"the chart stops on 2026-11-20, before the pass date 2026-11-21"):
        qc_frozen_sessions(benchmark, "2026-11-21")
    # Le meme graphique lu au vendredi 20 ne cache rien : la repetition du jeudi est
    # etablie, rendue, et suffit au refus.
    assert qc_frozen_sessions(benchmark, "2026-11-20") == ["2026-11-19"]


def test_qc_frozen_sessions_closes_a_coverage_break_on_a_published_session():
    # Meme trou, mais le point du samedi 21 ne repete pas celui du vendredi 20 : la
    # seance du vendredi a ete publiee, aucune suite figee ne termine le graphique. Le
    # trou ne porte plus sur la fin, il ne refuse rien.
    benchmark = _benchmark_days([("2026-11-16", 100.0), ("2026-11-17", 100.0),
                                 ("2026-11-19", 101.0), ("2026-11-20", 101.0),
                                 ("2026-11-21", 102.0)])
    assert qc_frozen_sessions(benchmark, "2026-11-21") == []


def test_qc_frozen_sessions_counts_what_follows_a_coverage_break():
    # Apres le trou du mardi 17, trois seances de suite repetees (mercredi 18, jeudi 19,
    # vendredi 20, lues aux points du lendemain) : le refus se fonde sur elles seules.
    benchmark = _benchmark_days([("2026-11-16", 100.0), ("2026-11-18", 101.0),
                                 ("2026-11-19", 101.0), ("2026-11-20", 101.0),
                                 ("2026-11-21", 101.0)])
    assert qc_frozen_sessions(benchmark, "2026-11-21") == [
        "2026-11-18", "2026-11-19", "2026-11-20"]


def test_ingest_qc_refuses_the_passage_that_measured_flat_sessions():
    # Accepte le 2026-11-20 par la version d'alors, ce passage a ete retire de #27480. La
    # date de sa derniere cloture (la veille) est recente : la fraicheur des seances se lit
    # sur le benchmark, pas au calendrier.
    candidate, plan, backtest, chart = _passage_273d04de()
    with pytest.raises(ValueError, match=r"last 2 sessions.*\(2026-11-18, 2026-11-19\)"):
        ingest_qc(candidate, plan, backtest, chart,
                  _benchmark(BENCHMARK_273D04DE, "2026-11-12"))


def test_ingest_qc_names_the_candidate_of_an_incomplete_witness():
    # Un jour de semaine sans point autour des dernieres seances : le passage est refuse
    # comme temoin incomplet, au nom de la candidate, pas comme deux seances de suite
    # que le graphique n'etablit pas.
    candidate, plan, backtest, chart = _passage_273d04de()
    benchmark = _benchmark_days([("2026-11-16", 100.0), ("2026-11-17", 100.0),
                                 ("2026-11-20", 101.0)])
    with pytest.raises(ValueError,
                       match=r"^short-intl-v2: chart 'Benchmark': no point on 2026-11-18"):
        ingest_qc(candidate, plan, backtest, chart, benchmark)


def test_ingest_qc_refuses_one_unpublished_session():
    # Une seule seance recopiee, la derniere avant le passage : refusee au seuil d'une
    # seance (#30061), au singulier.
    candidate, plan, backtest, chart = _passage_273d04de()
    benchmark = _benchmark([700.0 + i for i in range(8)] + [707.0], "2026-11-12")
    with pytest.raises(ValueError, match=r"of the last session were not published.*"
                                         r"\(2026-11-19\)"):
        ingest_qc(candidate, plan, backtest, chart, benchmark)


def test_ingest_qc_accepts_a_flat_candidate_on_a_published_market():
    # Contre-epreuve : l'equite figee n'est pas ce que le garde refuse. Un portefeuille en
    # liquidites trace une equite constante ; si le marche, lui, cote, le passage est sain.
    # Neuf points comme le backtest 273d04de : celui du vendredi 20 porte la cloture du 19.
    candidate, plan, backtest, chart = _passage_273d04de()
    row = ingest_qc(candidate, plan, backtest, chart, _live_benchmark("2026-11-12", 9))
    assert row["period_end"] == "2026-11-19" and row["n_days"] == 5
    assert row["turnover"] == pytest.approx(0.9904392 / 5, abs=1e-6)


def test_ingest_qc_refuses_a_benchmark_that_stops_before_the_last_close():
    # Temoin ampute de sa fin : la publication des dernieres seances ne se lit plus.
    candidate, plan, backtest, chart = _passage_273d04de()
    with pytest.raises(ValueError,
                       match=r"'Benchmark' ends on 2026-11-17, before the last close 2026-11-19"):
        ingest_qc(candidate, plan, backtest, chart, _live_benchmark("2026-11-12", 6))


def _late_passage():
    """Passage du 2026-11-20 rejoue apres la cloture du 20 (#30061) : l'equite trace la
    seance du passage, dont la cloture tombe apres le point de minuit du 20."""
    days = ["2026-11-12", "2026-11-13", "2026-11-16", "2026-11-17", "2026-11-18",
            "2026-11-19", "2026-11-20"]
    chart = _chart(days, [100000.0 + 10 * i for i in range(len(days))])
    candidate = _frozen(id="tw-pit", kind="qc", sha=SHA, frozen_on=days[0],
                        entrypoint="qcproj:4242", params={"weight": 0.6})[0]
    plan = _qc_plan(candidate, pass_date="2026-11-20")
    return candidate, plan, _backtest(plan), chart


def _with_end_sample(benchmark: dict, day: str, close: float) -> dict:
    """Echantillon final du benchmark a l'heure d'arret du backtest, apres la cloture."""
    benchmark["series"]["Benchmark"]["values"].append([_close_ts(day), close])
    return benchmark


def test_ingest_qc_refuses_a_late_passage_whose_last_close_has_no_witness():
    # Cas tw-pit du 03/12 : le dernier point du benchmark (minuit du 20) porte la cloture du
    # 19 et precede celle du 20. La comparaison par jours le comptait comme couvrant le 20.
    candidate, plan, backtest, chart = _late_passage()
    with pytest.raises(ValueError, match=r"^tw-pit: chart 'Benchmark' has no point after "
                                         r"the last close 2026-11-20"):
        ingest_qc(candidate, plan, backtest, chart, _live_benchmark("2026-11-12", 9))


def test_ingest_qc_refuses_an_end_sample_that_repeats_the_previous_point():
    # Cas mhm676 du 03/12 : l'echantillon d'arret du 20 vaut le point de minuit du 20, qui
    # porte la cloture du 19. La barre du 20 n'etait pas publiee.
    candidate, plan, backtest, chart = _late_passage()
    benchmark = _with_end_sample(_live_benchmark("2026-11-12", 9), "2026-11-20", 708.0)
    with pytest.raises(ValueError, match=r"last session 2026-11-20 repeats the previous point"):
        ingest_qc(candidate, plan, backtest, chart, benchmark)


def test_ingest_qc_accepts_an_end_sample_that_carries_a_new_close():
    # Contre-epreuve : la barre du 20 publiee, l'echantillon d'arret porte une cloture neuve.
    candidate, plan, backtest, chart = _late_passage()
    benchmark = _with_end_sample(_live_benchmark("2026-11-12", 9), "2026-11-20", 709.5)
    row = ingest_qc(candidate, plan, backtest, chart, benchmark)
    assert row["period_end"] == "2026-11-20" and row["n_days"] == 6


def _traced_one_minute_late(chart: dict) -> dict:
    """La derniere cloture de l'equite tracee a 16:01, une minute apres l'arret du benchmark."""
    for key in ("e0", "e1", "e2", "e3", "e4"):
        values = chart["series"][key]["values"]
        if values and values[-1][0] == max(v[0] for k in ("e0", "e1", "e2", "e3", "e4")
                                           for v in chart["series"][k]["values"]):
            values[-1][0] += 60
    return chart


def test_ingest_qc_reads_the_last_close_by_session_not_by_minute():
    # Cas splits-lo du passage du 01/12 : equite tracee a 16:01, echantillon d'arret du
    # benchmark a 16:00, meme seance. La comparaison a l'instant le refusait a tort.
    candidate, plan, backtest, chart = _late_passage()
    chart = _traced_one_minute_late(chart)
    benchmark = _with_end_sample(_live_benchmark("2026-11-12", 9), "2026-11-20", 709.5)
    row = ingest_qc(candidate, plan, backtest, chart, benchmark)
    assert row["period_end"] == "2026-11-20" and row["n_days"] == 6


def test_ingest_qc_still_refuses_a_repeated_end_sample_a_minute_early():
    # Contre-epreuve du decalage : l'echantillon recopie reste refuse, a la minute pres.
    candidate, plan, backtest, chart = _late_passage()
    chart = _traced_one_minute_late(chart)
    benchmark = _with_end_sample(_live_benchmark("2026-11-12", 9), "2026-11-20", 708.0)
    with pytest.raises(ValueError, match=r"last session 2026-11-20 repeats the previous point"):
        ingest_qc(candidate, plan, backtest, chart, benchmark)


def _late_witness(created: str, close: float = 709.5) -> dict:
    """Une autre candidate du passage du 20, dont le benchmark porte la cloture du 20."""
    benchmark = _with_end_sample(_live_benchmark("2026-11-12", 9), "2026-11-20", close)
    return _witness(pass_date="2026-11-20", created=created, benchmark=benchmark)


def test_ingest_qc_reads_a_witness_when_its_own_benchmark_cannot_read_the_last_close():
    # Cas tw-pit du passage du 01/12 : son benchmark cote le marche mais s'arrete au minuit
    # de la derniere seance. Un temoin du meme passage, lance avant, porte la cloture.
    candidate, plan, _, chart = _late_passage()
    backtest = _backtest(plan, created="2026-11-20 22:00:00")
    witness = _late_witness(created="2026-11-20 21:30:00")
    row = ingest_qc(candidate, plan, backtest, chart, _live_benchmark("2026-11-12", 9),
                    witness=witness)
    assert row == ingest_qc(candidate, plan, backtest, chart, witness["benchmark"])
    assert row["period_end"] == "2026-11-20"


def test_ingest_qc_refuses_a_witness_launched_after_a_benchmark_that_cannot_read():
    # Le temoin lance apres la candidate ne dit rien de ce qu'elle a lu a son lancement.
    candidate, plan, _, chart = _late_passage()
    backtest = _backtest(plan, created="2026-11-20 22:00:00")
    with pytest.raises(ValueError, match="was launched after the candidate"):
        ingest_qc(candidate, plan, backtest, chart, _live_benchmark("2026-11-12", 9),
                  witness=_late_witness(created="2026-11-20 22:30:00"))


def test_ingest_qc_keeps_its_own_reading_of_a_repeated_last_close():
    # La candidate qui lit la seance et la trouve recopiee a mesure une seance non publiee :
    # un temoin ne la rachete pas.
    candidate, plan, _, chart = _late_passage()
    backtest = _backtest(plan, created="2026-11-20 22:00:00")
    own = _with_end_sample(_live_benchmark("2026-11-12", 9), "2026-11-20", 708.0)
    with pytest.raises(ValueError, match="quotes a market, it is its own witness"):
        ingest_qc(candidate, plan, backtest, chart, own,
                  witness=_late_witness(created="2026-11-20 21:30:00"))


def test_ingest_qc_refuses_a_passage_without_its_benchmark():
    # Sans temoin, la fraicheur des seances ne se mesure pas : le passage ne s'accepte pas.
    candidate, plan, backtest, chart = _passage_273d04de()
    with pytest.raises(ValueError, match="'Benchmark': missing series 'Benchmark'"):
        ingest_qc(candidate, plan, backtest, chart, {"name": "Benchmark", "series": {}})


def test_cli_ingest_qc_refuses_a_plan_dir_without_the_benchmark(tmp_path, capsys):
    reg, out = tmp_path / "registry.json", tmp_path / "passes.csv"
    candidate, plan, backtest, chart = _passage_273d04de()
    save_registry(reg, [candidate])
    plan_dir = tmp_path / "short-intl-v2"
    plan_dir.mkdir()
    (plan_dir / "plan.json").write_text(json.dumps(plan), encoding="utf-8")
    (plan_dir / "backtest.json").write_text(json.dumps(backtest), encoding="utf-8")
    (plan_dir / "chart.json").write_text(json.dumps(chart), encoding="utf-8")
    cmd = ["--registry", str(reg), "--csv", str(out), "ingest-qc", "--plan-dir", str(plan_dir)]

    assert main(cmd) == 1
    printed = capsys.readouterr().out
    assert "benchmark.json is missing" in printed and "'Benchmark'" in printed

    (plan_dir / "benchmark.json").write_text(
        json.dumps(_benchmark(BENCHMARK_273D04DE, "2026-11-12")), encoding="utf-8")
    with pytest.raises(ValueError, match="not published"):
        main(cmd)
    assert not out.exists()


def test_cli_plan_qc_then_ingest_qc(qc_repo, tmp_path, capsys):
    reg, out, plans = tmp_path / "registry.json", tmp_path / "passes.csv", tmp_path / "plans"
    base = ["--registry", str(reg), "--csv", str(out)]
    assert main(base + ["freeze", "--id", "qc-demo", "--kind", "qc", "--sha", "HEAD",
                        "--entrypoint", "qcproj:4242", "--params", '{"weight": 0.6}',
                        "--fee-model", "QC default", "--frozen-on", "2025-10-01",
                        "--repo", str(qc_repo), "--control-dir",
                        str(_control_dir(tmp_path, "qc-demo", "2025-10-01"))]) == 0
    capsys.readouterr()

    # The local replay leaves QC candidates to plan-qc / ingest-qc.
    assert main(base + ["replay-local", "--pass-date", "2025-11-14", "--repo", str(qc_repo)]) == 0
    assert "SKIPPED (qc candidates, replay with plan-qc then ingest-qc): qc-demo" in \
        capsys.readouterr().out

    assert main(base + ["plan-qc", "--pass-date", "2025-11-14", "--repo", str(qc_repo),
                        "--out-dir", str(plans)]) == 0
    printed = json.loads(capsys.readouterr().out.splitlines()[0])
    assert printed["qc_project_id"] == 4242
    assert printed["backtest_name"] == "shadow-qc-demo-2025-11-14"

    # What the operator saves after the MCP run.
    plan_dir = plans / "qc-demo"
    plan = json.loads((plan_dir / "plan.json").read_text(encoding="utf-8"))
    days = _sessions("2025-10-01", 32)
    (plan_dir / "backtest.json").write_text(json.dumps(_backtest(plan)), encoding="utf-8")
    (plan_dir / "chart.json").write_text(json.dumps(_chart(days, _equity(32))), encoding="utf-8")
    (plan_dir / "benchmark.json").write_text(
        json.dumps(_live_benchmark("2025-10-01", 50)), encoding="utf-8")

    assert main(base + ["ingest-qc", "--plan-dir", str(plan_dir)]) == 0
    rows = load_rows(out)
    assert len(rows) == 1 and rows[0]["candidate"] == "qc-demo"
    assert rows[0]["period_end"] == days[-1] and rows[0]["fee_model"] == "QC default"
    assert main(base + ["validate"]) == 0

    # Once ingested, the month is done: plan-qc has nothing left to prepare.
    capsys.readouterr()
    assert main(base + ["plan-qc", "--pass-date", "2025-11-20", "--repo", str(qc_repo),
                        "--out-dir", str(tmp_path / "plans2")]) == 0
    assert capsys.readouterr().out == "" and not (tmp_path / "plans2").exists()


# Graphique `Benchmark` d'un projet qui fixe le modele de courtage IB sans `set_benchmark` :
# 0.0 sur tous ses points (mesure sur fs774, splits-lo, levetf-base et levetf-postfix le
# 2026-11-27). Le temoin de publication vient alors d'un autre backtest de la meme passe.

def _zero_benchmark(start: str, n_days: int) -> dict:
    return _benchmark([0.0] * n_days, start)


def _witness(pass_date: str = "2025-11-14", created: str = "2025-11-14 09:00:00",
             benchmark: dict | None = None, **backtest) -> dict:
    """Ce que l'operateur passe en `--witness-dir` : une autre candidate de la meme passe."""
    plan = _qc_plan({"id": "other-v1", "sha": "b" * 40, "frozen_on": "2025-10-01"}, pass_date)
    return {"plan": plan, "backtest": _backtest(plan, created=created, **backtest),
            "benchmark": benchmark if benchmark is not None else _live_benchmark("2025-10-01", 48)}


def _absent_passage():
    """Le passage standard de `qc-demo`, lance a 10:00, sans benchmark."""
    candidate = _qc_candidate()
    plan = _qc_plan(candidate)
    days = _sessions("2025-10-01", 32)
    return (candidate, plan, _backtest(plan, created="2025-11-14 10:00:00"),
            _chart(days, _equity(32)), _zero_benchmark("2025-10-01", 48))


def test_qc_benchmark_absent_reads_zero_on_every_point():
    assert qc_benchmark_absent(_zero_benchmark("2025-10-01", 48))
    assert not qc_benchmark_absent(_live_benchmark("2025-10-01", 48))
    # Un seul point cote suffit : le graphique n'est plus absent, il se lit tel quel.
    assert not qc_benchmark_absent(_benchmark([0.0, 0.0, 700.0], "2025-10-01"))


def test_ingest_qc_refuses_a_benchmark_at_zero_without_witness():
    # Sans temoin, chaque seance se lirait figee : le refus dit la cause, pas "figee".
    candidate, plan, backtest, chart, benchmark = _absent_passage()
    with pytest.raises(ValueError, match=r"^qc-demo: chart 'Benchmark' is 0\.0 on its 48 "
                                         r"points -- the project sets no benchmark"):
        ingest_qc(candidate, plan, backtest, chart, benchmark)


def test_ingest_qc_reads_the_publication_on_a_witness():
    # Le temoin ne change que la lecture de la publication : la ligne est celle du passage
    # dont le graphique `Benchmark` aurait cote le meme marche.
    candidate, plan, backtest, chart, benchmark = _absent_passage()
    witness = _witness()
    row = ingest_qc(candidate, plan, backtest, chart, benchmark, witness=witness)
    assert row == ingest_qc(candidate, plan, backtest, chart, witness["benchmark"])
    assert qc_publication_witness(candidate, plan, backtest, benchmark, witness) == (
        witness["benchmark"], "other-v1")


def test_ingest_qc_accepts_a_witness_launched_at_the_same_second():
    candidate, plan, backtest, chart, benchmark = _absent_passage()
    row = ingest_qc(candidate, plan, backtest, chart, benchmark,
                    witness=_witness(created="2025-11-14 10:00:00"))
    assert row["candidate"] == "qc-demo"


def test_ingest_qc_reads_frozen_sessions_on_the_witness():
    # Le temoin du backtest 273d04de : ses deux dernieres seances ne sont pas publiees, la
    # candidate lancee apres lui ne les mesure pas davantage.
    candidate, plan, backtest, chart = _passage_273d04de()
    backtest["created"] = "2026-11-20 10:00:00"
    witness = _witness(pass_date="2026-11-20", created="2026-11-20 09:00:00",
                       benchmark=_benchmark(BENCHMARK_273D04DE, "2026-11-12"))
    with pytest.raises(ValueError, match=r"^short-intl-v2: benchmark bars of witness other-v1 "
                                         r"of the last 2 sessions"):
        ingest_qc(candidate, plan, backtest, chart, _zero_benchmark("2026-11-12", 9),
                  witness=witness)


def test_ingest_qc_names_the_witness_of_a_coverage_break():
    candidate, plan, backtest, chart = _passage_273d04de()
    backtest["created"] = "2026-11-20 10:00:00"
    witness = _witness(pass_date="2026-11-20", created="2026-11-20 09:00:00",
                       benchmark=_benchmark_days([("2026-11-16", 100.0), ("2026-11-17", 100.0),
                                                  ("2026-11-20", 101.0)]))
    with pytest.raises(ValueError, match=r"^short-intl-v2: witness other-v1: chart 'Benchmark': "
                                         r"no point on 2026-11-18"):
        ingest_qc(candidate, plan, backtest, chart, _zero_benchmark("2026-11-12", 9),
                  witness=witness)


def test_ingest_qc_names_the_witness_of_a_truncated_benchmark():
    candidate, plan, backtest, chart, benchmark = _absent_passage()
    with pytest.raises(ValueError, match=r"chart 'Benchmark' of witness other-v1 ends on "):
        ingest_qc(candidate, plan, backtest, chart, benchmark,
                  witness=_witness(benchmark=_live_benchmark("2025-10-01", 20)))


@pytest.mark.parametrize("change, message", [
    (lambda w: w["backtest"].update(created="2025-11-14 10:00:01"),
     "witness other-v1 was launched after the candidate"),
    (lambda w: w["plan"].update(pass_date="2025-10-14"),
     "witness other-v1 belongs to the pass of 2025-10-14, not 2025-11-14"),
    (lambda w: w["backtest"].update(completed=False),
     "the backtest of witness other-v1 is not completed"),
    (lambda w: w["backtest"].update(error="Runtime Error"),
     "the backtest of witness other-v1 is not completed"),
    (lambda w: w["backtest"].update(name="other"), "witness backtest 'other' is not "),
    (lambda w: w.update(benchmark=_zero_benchmark("2025-10-01", 48)),
     "chart .Benchmark. of witness other-v1 is 0.0 everywhere too"),
    (lambda w: w["plan"].update(candidate="qc-demo"), "the witness is the candidate itself"),
    (lambda w: w["backtest"].pop("created"), "witness other-v1: backtest launch time None is "
                                             "unreadable"),
])
def test_ingest_qc_refuses_the_witness(change, message):
    candidate, plan, backtest, chart, benchmark = _absent_passage()
    witness = _witness()
    change(witness)
    with pytest.raises(ValueError, match=f"^qc-demo: {message}"):
        ingest_qc(candidate, plan, backtest, chart, benchmark, witness=witness)


def test_ingest_qc_refuses_a_candidate_without_launch_time():
    # L'ordre des deux lancements se lit sur `created` : un backtest.json sans lui ne se
    # compare pas.
    candidate, plan, backtest, chart, benchmark = _absent_passage()
    backtest.pop("created")
    with pytest.raises(ValueError, match="^qc-demo: backtest launch time None is unreadable"):
        ingest_qc(candidate, plan, backtest, chart, benchmark, witness=_witness())


def test_ingest_qc_refuses_a_witness_for_a_quoted_benchmark():
    # Une seule lecture par passage : la candidate qui cote le marche est son propre temoin.
    candidate, plan, backtest, chart, _ = _absent_passage()
    with pytest.raises(ValueError, match="quotes a market, it is its own witness"):
        ingest_qc(candidate, plan, backtest, chart, _live_benchmark("2025-10-01", 48),
                  witness=_witness())


def test_cli_ingest_qc_reads_the_witness_dir(tmp_path, capsys):
    reg, out = tmp_path / "registry.json", tmp_path / "passes.csv"
    candidate, plan, backtest, chart, benchmark = _absent_passage()
    save_registry(reg, [candidate])
    plan_dir, witness_dir = tmp_path / "qc-demo", tmp_path / "other-v1"
    plan_dir.mkdir()
    witness_dir.mkdir()
    for name, data in (("plan", plan), ("backtest", backtest), ("chart", chart),
                       ("benchmark", benchmark)):
        (plan_dir / f"{name}.json").write_text(json.dumps(data), encoding="utf-8")
    witness = _witness()
    for name in ("plan", "backtest"):
        (witness_dir / f"{name}.json").write_text(json.dumps(witness[name]), encoding="utf-8")
    base = ["--registry", str(reg), "--csv", str(out), "ingest-qc", "--plan-dir", str(plan_dir)]

    with pytest.raises(ValueError, match="is 0.0 on its 48 points"):
        main(base)
    assert main(base + ["--witness-dir", str(witness_dir)]) == 1
    assert "INVALID qc-demo: witness dir lacks benchmark.json" in capsys.readouterr().out
    assert not out.exists()

    (witness_dir / "benchmark.json").write_text(json.dumps(witness["benchmark"]),
                                                encoding="utf-8")
    assert main(base + ["--witness-dir", str(witness_dir)]) == 0
    printed = capsys.readouterr().out.splitlines()
    assert printed[0] == "WITNESS qc-demo: publication read on the chart 'Benchmark' of other-v1"
    rows = load_rows(out)
    assert len(rows) == 1 and rows[0]["candidate"] == "qc-demo"


# ---------------------------------------------------------------- garde au gel (#28997)

def _control(frozen_on: str, cid: str = "qc-demo", **overrides) -> dict:
    """Sortie de `read_backtest` du backtest de controle, lance avec `end` = D."""
    return {"backtestId": "c0ffee", "name": qc_control_name(cid, frozen_on), "completed": True,
            "error": "", **overrides}


def _published_until(last: str, n_days: int = 89) -> dict:
    """Graphique `Benchmark` qui cote un marche, un point par jour jusqu'a `last` compris."""
    start = dt.date.fromisoformat(last) - dt.timedelta(days=n_days - 1)
    return _live_benchmark(str(start), n_days)


def _control_dir(tmp_path: Path, cid: str, frozen_on: str, backtest: dict | None = None,
                 benchmark: dict | None = None) -> Path:
    """Ce que l'operateur enregistre apres le backtest de controle, passe en `--control-dir`."""
    d = tmp_path / f"control-{cid}"
    d.mkdir(exist_ok=True)
    last = str(dt.date.fromisoformat(frozen_on) - dt.timedelta(days=1))
    (d / "backtest.json").write_text(json.dumps(backtest or _control(frozen_on, cid)),
                                     encoding="utf-8")
    (d / "benchmark.json").write_text(json.dumps(benchmark or _published_until(last)),
                                      encoding="utf-8")
    return d


def test_qc_freeze_control_accepts_the_measured_control():
    # Controle de drk-kernel-v3 sur le compte perso (backtest b42d4a11, 2026-11-28) : le
    # dernier point du graphique `Benchmark` tombe le 27, la derniere seance publiee.
    assert qc_freeze_control("qc-demo", "2026-11-28", _control("2026-11-28"),
                             _published_until("2026-11-27")) == "2026-11-27"


def test_qc_freeze_control_refuses_the_sponsored_space_truncation():
    # Projet 40085065 de l'espace sponsorise, 2026-11-27 : un backtest demande jusqu'au 27/11
    # s'arrete le 28/08, sans erreur. Chaque passage serait refuse par `ingest-qc`.
    with pytest.raises(ValueError, match=r"^qc-demo: chart 'Benchmark' of the control ends on "
                                         r"2026-08-28, 91 days before the freeze date "
                                         r"2026-11-27 -- the backtest end is cut short"):
        qc_freeze_control("qc-demo", "2026-11-27", _control("2026-11-27"),
                          _published_until("2026-08-28"))


def test_qc_freeze_control_admits_the_same_gap_as_ingest_qc():
    # La borne est celle d'`ingest-qc` : un gel accepte ne doit pas produire un passage
    # refuse pour la meme raison, et inversement.
    day = dt.date(2026, 11, 28)
    edge = str(day - dt.timedelta(days=QC_MAX_END_GAP_DAYS))
    late = str(day - dt.timedelta(days=QC_MAX_END_GAP_DAYS + 1))
    assert qc_freeze_control("qc-demo", str(day), _control(str(day)),
                             _published_until(edge)) == edge
    with pytest.raises(ValueError, match=f"ends on {late}, {QC_MAX_END_GAP_DAYS + 1} days"):
        qc_freeze_control("qc-demo", str(day), _control(str(day)), _published_until(late))


def test_qc_freeze_control_refuses_a_chart_past_the_freeze_date():
    # Un controle lance avec `end` apres D, contre son nom : la borne est bilaterale. Un
    # graphique qui finit a D meme est accepte.
    assert qc_freeze_control("qc-demo", "2026-11-28", _control("2026-11-28"),
                             _published_until("2026-11-28")) == "2026-11-28"
    with pytest.raises(ValueError, match=r"^qc-demo: chart 'Benchmark' of the control ends on "
                                         r"2026-11-29, after the freeze date 2026-11-28 -- "
                                         r"the control must be run with `end` = 2026-11-28"):
        qc_freeze_control("qc-demo", "2026-11-28", _control("2026-11-28"),
                          _published_until("2026-11-29"))


def test_qc_freeze_control_refuses_a_project_without_benchmark():
    # fs774, splits-lo, levetf-base, levetf-postfix : IB sans `set_benchmark`, graphique a 0.0.
    with pytest.raises(ValueError, match=r"^qc-demo: chart 'Benchmark' of the control is 0\.0 "
                                         r"on its 89 points -- the project sets no benchmark"):
        qc_freeze_control("qc-demo", "2026-11-28", _control("2026-11-28"),
                          _zero_benchmark("2026-09-01", 89))


@pytest.mark.parametrize("change, message", [
    ({"completed": False}, "control backtest not completed"),
    ({"error": "Runtime Error: boom"}, "control backtest failed: Runtime Error: boom"),
    ({"name": "shadow-qc-demo-2026-11-28"},
     "control backtest 'shadow-qc-demo-2026-11-28' is not 'control-qc-demo-2026-11-28'"),
    ({"name": "control-qc-demo-2026-11-20"}, "is not 'control-qc-demo-2026-11-28'"),
])
def test_qc_freeze_control_refuses_the_backtest(change, message):
    with pytest.raises(ValueError, match=message):
        qc_freeze_control("qc-demo", "2026-11-28", _control("2026-11-28", **change),
                          _published_until("2026-11-27"))


def test_qc_freeze_control_refuses_an_empty_chart():
    # Un backtest dont la fenetre tombe entierement apres la fin tronquee ne trace rien.
    with pytest.raises(ValueError, match="missing series 'Benchmark'"):
        qc_freeze_control("qc-demo", "2026-11-28", _control("2026-11-28"),
                          {"name": "Benchmark", "series": {}})


def test_cli_freeze_qc_requires_a_passed_control(qc_repo, tmp_path, capsys):
    reg, out = tmp_path / "registry.json", tmp_path / "passes.csv"
    args = ["--registry", str(reg), "--csv", str(out), "freeze", "--id", "qc-demo", "--kind",
            "qc", "--sha", "HEAD", "--entrypoint", "qcproj:4242", "--fee-model", "QC default",
            "--frozen-on", "2026-11-28", "--repo", str(qc_repo)]

    assert main(args) == 1
    assert ("INVALID qc-demo: a qc candidate is frozen after a control backtest only -- run "
            "'control-qc-demo-2026-11-28' on its project with end = 2026-11-28") in \
        capsys.readouterr().out
    assert not reg.exists()

    control = tmp_path / "control"
    control.mkdir()
    (control / "backtest.json").write_text(json.dumps(_control("2026-11-28")), encoding="utf-8")
    assert main(args + ["--control-dir", str(control)]) == 1
    assert "INVALID qc-demo: control dir lacks benchmark.json" in capsys.readouterr().out

    truncated = _control_dir(tmp_path, "qc-demo", "2026-11-28",
                             benchmark=_published_until("2026-08-28"))
    assert main(args + ["--control-dir", str(truncated)]) == 1
    assert "92 days before the freeze date 2026-11-28" in capsys.readouterr().out
    assert not reg.exists()

    passed = _control_dir(tmp_path, "qc-demo", "2026-11-28",
                          benchmark=_published_until("2026-11-27"))
    assert main(args + ["--control-dir", str(passed)]) == 0
    printed = capsys.readouterr().out.splitlines()
    assert printed[0] == ("CONTROL qc-demo: backtest c0ffee, chart 'Benchmark' published up to "
                          "2026-11-27")
    assert json.loads(printed[1])["id"] == "qc-demo"
    assert [c["id"] for c in load_registry(reg)] == ["qc-demo"]


def test_cli_freeze_local_refuses_a_control_dir(repo, tmp_path, capsys):
    reg, out = tmp_path / "registry.json", tmp_path / "passes.csv"
    assert main(["--registry", str(reg), "--csv", str(out), "freeze", "--id", "demo-v1",
                 "--kind", "local", "--sha", "HEAD", "--entrypoint", "strats/strat.py:run",
                 "--fee-model", "5bps notional", "--repo", str(repo), "--control-dir",
                 str(_control_dir(tmp_path, "demo-v1", "2026-11-28"))]) == 1
    assert "INVALID demo-v1: --control-dir applies to qc candidates only" in \
        capsys.readouterr().out
    assert not reg.exists()
