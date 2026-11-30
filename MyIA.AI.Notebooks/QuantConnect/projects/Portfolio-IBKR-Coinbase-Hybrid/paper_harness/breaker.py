"""Read or clear the circuit-breaker state of a paper sleeve, without connecting to a broker.

    python -m paper_harness.breaker status --state-dir DIR [--sleeve inverse-vol]
    python -m paper_harness.breaker clear  --state-dir DIR [--sleeve inverse-vol] [--yes]

The state is the ``risk.json`` that ``run_cycle`` saves in ``DIR/<sleeve>``.

``status`` prints flags and ratios only, never an amount. Exit code 0 when the sleeve is
not halted, 1 when it is, 2 when its state is missing or unreadable.

``clear`` is a dry run unless ``--yes`` is passed: it then copies ``risk.json`` to a
timestamped backup, calls ``RiskGate.clear_halt()`` unchanged, saves, and appends one audit
line to ``breaker.jsonl`` (``journal.jsonl`` keeps the schema of the cycles). Exit code 0
when the halt is cleared, when the dry run is printed, or when there is nothing to clear;
2 when the state is missing or unreadable, or when the backup cannot be written.
"""

from __future__ import annotations

import argparse
import json
import shutil
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from .config import RiskConfig, load_config
from .risk import RiskGate

STATE_FILE = "risk.json"
AUDIT_FILE = "breaker.jsonl"


def _flags(gate: RiskGate) -> dict[str, Any]:
    """The part of the state an audit line may carry: flags and reason, no amount."""
    return {
        "halted": gate.halted,
        "liquidate": gate.liquidate,
        "reduced": gate.reduced,
        "halt_reason": gate.halt_reason,
    }


def _yes_no(flag: bool) -> str:
    return "yes" if flag else "no"


def _drawdown(gate: RiskGate) -> float | None:
    """Drawdown of the last mark from the peak, or None when no peak is held yet."""
    if gate.last_mark_equity is None or gate.peak_equity <= 0:
        return None
    return max(0.0, 1.0 - gate.last_mark_equity / gate.peak_equity)


def _load(risk: RiskConfig, path: Path) -> RiskGate | None:
    if not path.is_file():
        print(f"no breaker state at {path}")
        return None
    try:
        return RiskGate.from_state(risk, json.loads(path.read_text(encoding="utf-8")))
    except (OSError, ValueError, TypeError) as exc:
        print(f"unreadable breaker state at {path}: {type(exc).__name__}: {exc}")
        return None


def status(risk: RiskConfig, state_dir: Path) -> int:
    gate = _load(risk, state_dir / STATE_FILE)
    if gate is None:
        return 2
    print(f"halted={_yes_no(gate.halted)}  liquidate={_yes_no(gate.liquidate)}  "
          f"reduced={_yes_no(gate.reduced)}  exposure scale {gate.exposure_scale:.1f}")
    if gate.halt_reason:
        print(f"reason: {gate.halt_reason}")
    dd = _drawdown(gate)
    mark = gate.last_mark_date or "none"
    if dd is None:
        print(f"last mark {mark}  drawdown from peak: no peak yet (taken at the next mark)"
              f"  threshold {risk.max_dd_pct:.2%}")
    else:
        print(f"last mark {mark}  drawdown from peak {dd:.2%}  threshold {risk.max_dd_pct:.2%}")
    return 1 if gate.halted else 0


def clear(risk: RiskConfig, state_dir: Path, *, yes: bool, now: datetime | None = None) -> int:
    path = state_dir / STATE_FILE
    gate = _load(risk, path)
    if gate is None:
        return 2
    if not gate.halted:
        print("nothing to clear: the sleeve is not halted")
        return 0
    before = _flags(gate)
    restart = " ; the drawdown measure restarts from the next mark" if gate.liquidate else ""
    if not yes:
        print(f"DRY RUN  would clear: {gate.halt_reason}{restart}")
        print("pass --yes to clear")
        return 0

    stamp = (now or datetime.now(timezone.utc)).strftime("%Y%m%dT%H%M%SZ")
    backup = path.with_name(f"{STATE_FILE}.bak-{stamp}")
    if backup.exists():
        print(f"refused: backup {backup.name} already exists")
        return 2
    try:
        shutil.copy2(path, backup)
    except OSError as exc:
        print(f"refused: cannot write backup {backup}: {exc}")
        return 2

    gate.clear_halt()
    gate.save(path)
    line = {
        "ts": (now or datetime.now(timezone.utc)).isoformat(),
        "action": "clear_halt",
        "before": before,
        "after": _flags(gate),
        "backup": backup.name,
    }
    with (state_dir / AUDIT_FILE).open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(line, ensure_ascii=False) + "\n")
    print(f"CLEARED  {before['halt_reason']}{restart}")
    print(f"backup {backup.name}  audit line appended to {AUDIT_FILE}")
    return 0


def _parse(argv: list[str] | None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="command", required=True)
    for name, text in (("status", "print the breaker flags of the sleeve"),
                       ("clear", "clear a halt after review (dry run without --yes)")):
        sp = sub.add_parser(name, help=text)
        sp.add_argument("--sleeve", default="inverse-vol", help="sleeve name (subdirectory of --state-dir)")
        sp.add_argument("--state-dir", type=Path, default=Path.home() / ".paper_harness")
        if name == "clear":
            sp.add_argument("--yes", action="store_true", help="clear the halt (otherwise a dry run)")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None, *, risk: RiskConfig | None = None) -> int:
    args = _parse(argv)
    risk = risk or load_config().risk
    state_dir = args.state_dir / args.sleeve
    if args.command == "status":
        return status(risk, state_dir)
    return clear(risk, state_dir, yes=args.yes)


if __name__ == "__main__":
    sys.exit(main())
