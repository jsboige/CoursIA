import importlib.util
import json
import subprocess
import sys
from datetime import date, datetime, timezone
from pathlib import Path

import pytest

from paper_harness import breaker
from paper_harness.config import RiskConfig
from paper_harness.risk import RiskGate

RISK = RiskConfig(max_dd_pct=0.10, daily_var_pct=0.03, vol_spike_threshold=2.0)
NOW = datetime(2026, 12, 1, 15, 30, tzinfo=timezone.utc)


def _sleeve(tmp_path, *, drawdown: bool = True, daily: bool = False):
    """A sleeve directory whose risk.json holds a gate in the requested state."""
    sleeve = tmp_path / "inverse-vol"
    gate = RiskGate(RISK, 1000.0)
    gate.update_equity(1200.0, day=date(2026, 11, 27))
    if drawdown:
        gate.update_equity(1070.0, day=date(2026, 11, 30))  # -10.8 % from the peak
    elif daily:
        gate.update_equity(1160.0, day=date(2026, 11, 30))  # -3.3 % in one session
    gate.save(sleeve / "risk.json")
    return sleeve


def _main(tmp_path, *args):
    return breaker.main([*args, "--state-dir", str(tmp_path)], risk=RISK)


def test_status_reports_a_drawdown_halt_without_amounts(tmp_path, capsys):
    _sleeve(tmp_path)
    assert _main(tmp_path, "status") == 1
    out = capsys.readouterr().out
    assert "halted=yes" in out and "liquidate=yes" in out
    assert "max drawdown" in out
    assert "10.83%" in out and "threshold 10.00%" in out
    assert "1070" not in out and "1200" not in out


def test_status_of_a_healthy_sleeve_exits_zero(tmp_path, capsys):
    _sleeve(tmp_path, drawdown=False)
    assert _main(tmp_path, "status") == 0
    assert "halted=no" in capsys.readouterr().out


def test_missing_or_unreadable_state_exits_two(tmp_path):
    assert _main(tmp_path, "status") == 2
    assert _main(tmp_path, "clear", "--yes") == 2
    (tmp_path / "inverse-vol").mkdir()
    (tmp_path / "inverse-vol" / "risk.json").write_text("{not json", encoding="utf-8")
    assert _main(tmp_path, "status") == 2
    assert _main(tmp_path, "clear", "--yes") == 2


def test_clear_without_yes_writes_nothing(tmp_path, capsys):
    sleeve = _sleeve(tmp_path)
    before = (sleeve / "risk.json").read_bytes()
    assert _main(tmp_path, "clear") == 0
    assert "DRY RUN" in capsys.readouterr().out
    assert (sleeve / "risk.json").read_bytes() == before
    assert sorted(p.name for p in sleeve.iterdir()) == ["risk.json"]


def test_clear_with_yes_backs_up_clears_and_audits(tmp_path):
    sleeve = _sleeve(tmp_path)
    original = (sleeve / "risk.json").read_bytes()
    assert breaker.clear(RISK, sleeve, yes=True, now=NOW) == 0

    backup = sleeve / "risk.json.bak-20261201T153000Z"
    assert backup.read_bytes() == original
    gate = RiskGate.load(RISK, sleeve / "risk.json", starting_capital=1000.0)
    assert not gate.halted and not gate.liquidate
    assert gate.peak_equity == 0.0  # a drawdown halt restarts the measure from the next mark

    lines = (sleeve / "breaker.jsonl").read_text(encoding="utf-8").splitlines()
    assert len(lines) == 1
    audit = json.loads(lines[0])
    assert audit["action"] == "clear_halt"
    assert audit["before"]["halted"] is True and audit["before"]["liquidate"] is True
    assert audit["after"]["halted"] is False
    assert audit["backup"] == backup.name
    assert not (sleeve / "journal.jsonl").exists()
    assert "peak_equity" not in lines[0]


def test_clearing_a_daily_loss_halt_keeps_the_peak(tmp_path):
    sleeve = _sleeve(tmp_path, drawdown=False, daily=True)
    halted = RiskGate.load(RISK, sleeve / "risk.json", starting_capital=1000.0)
    assert halted.halted and not halted.liquidate
    assert breaker.clear(RISK, sleeve, yes=True, now=NOW) == 0
    gate = RiskGate.load(RISK, sleeve / "risk.json", starting_capital=1000.0)
    assert not gate.halted
    assert gate.peak_equity == 1200.0


def test_clear_of_a_healthy_sleeve_is_a_no_op(tmp_path, capsys):
    sleeve = _sleeve(tmp_path, drawdown=False)
    assert _main(tmp_path, "clear", "--yes") == 0
    assert "nothing to clear" in capsys.readouterr().out
    assert sorted(p.name for p in sleeve.iterdir()) == ["risk.json"]


def test_clear_refuses_to_overwrite_a_backup(tmp_path):
    sleeve = _sleeve(tmp_path)
    (sleeve / "risk.json.bak-20261201T153000Z").write_text("older", encoding="utf-8")
    before = (sleeve / "risk.json").read_bytes()
    assert breaker.clear(RISK, sleeve, yes=True, now=NOW) == 2
    assert (sleeve / "risk.json").read_bytes() == before
    assert not (sleeve / "breaker.jsonl").exists()


def test_status_after_clear_exits_zero(tmp_path, capsys):
    _sleeve(tmp_path)
    assert _main(tmp_path, "clear", "--yes") == 0
    assert _main(tmp_path, "status") == 0
    assert "no peak yet" in capsys.readouterr().out


def _require_ib_insync() -> None:
    """Saute le test si ib_insync est absent, sans l'importer (#33360).

    pytest.importorskip("ib_insync") importe le paquet ; sa dependance eventkit
    appelle asyncio.get_event_loop() a l'import et leve RuntimeError dans un
    worker pytest ayant deja execute asyncio.run() (boucle courante None,
    Python 3.11+). ibkr_cycle._parse et CycleConfig n'exigent pas ib_insync
    (import paresseux dans main()), donc une sonde de presence suffit.
    """
    if importlib.util.find_spec("ib_insync") is None:
        pytest.skip("ib_insync non installe")


def test_cycle_cli_parses_without_loading_ib_insync():
    """La CLI se lit apres un asyncio.run(), sans charger ib_insync (#33360).

    Processus neuf a dessein : test_ibkr_broker importe ib_insync des la collecte,
    et cache le defaut chaque fois que la CI range les deux fichiers dans la
    meme jambe. Ici le verdict ne depend ni du rangement ni de l'ordre.
    """
    script = (
        "import asyncio, sys\n"
        "asyncio.run(asyncio.sleep(0))\n"
        "from paper_harness import ibkr_cycle\n"
        "ibkr_cycle._parse([])\n"
        "sys.exit('ib_insync charge' if 'ib_insync' in sys.modules else 0)\n"
    )
    run = subprocess.run([sys.executable, "-c", script], capture_output=True, text=True,
                         encoding="utf-8", errors="replace",
                         cwd=Path(breaker.__file__).resolve().parents[1])
    assert run.returncode == 0, run.stderr


def test_cycle_cli_passes_the_cash_reserve():
    _require_ib_insync()
    from paper_harness import ibkr_cycle
    from paper_harness.orchestrator import CycleConfig

    assert ibkr_cycle._parse([]).cash_reserve == CycleConfig.cash_reserve
    assert ibkr_cycle._parse(["--cash-reserve", "0.01"]).cash_reserve == 0.01
    with pytest.raises(SystemExit):
        ibkr_cycle._parse(["--cash-reserve", "1.0"])


def test_cycle_cli_relative_band_is_off_by_default():
    _require_ib_insync()
    from paper_harness import ibkr_cycle
    from paper_harness.orchestrator import CycleConfig

    assert CycleConfig(signal_to_line={}).band_relative == 0.0
    assert ibkr_cycle._parse([]).band_relative == 0.0
    assert ibkr_cycle._parse(["--band-relative", "0.3"]).band_relative == 0.3
    assert CycleConfig(signal_to_line={}).band_residual is False
    assert ibkr_cycle._parse([]).band_residual is False
    assert ibkr_cycle._parse(["--band-residual"]).band_residual is True
    assert CycleConfig(signal_to_line={}).band_residual_bound is False
    assert ibkr_cycle._parse([]).band_residual_bound is False
    assert ibkr_cycle._parse(["--band-residual", "--band-residual-bound"]).band_residual_bound is True
    with pytest.raises(SystemExit):
        ibkr_cycle._parse(["--band-residual-bound"])
    for bad in ("-0.1", "nan", "inf"):
        with pytest.raises(SystemExit):
            ibkr_cycle._parse(["--band-relative", bad])
