from __future__ import annotations

import argparse
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Sequence

try:
    from .gpu_dispatch_data import DEFAULT_MAX_EVIDENCE_AGE_H, FLEET_FILE, LEDGER_BRANCH, LEDGER_REMOTE, MEMORY_GATE_DEFAULT, REPO_ROOT, Observation, ensure_ref, iso, parse_ts, read_journal_dir, read_reference
    from .gpu_dispatch_occupancy import DeviceState, Window, build_windows, daily_series, device_states, load_fleet
    from .gpu_dispatch_planning import Assignment, Job, VERDICT_ASSIGNED, measure_local_admission, measure_memory_gate, plan_jobs, render_occupancy, render_plan
except ImportError:
    from gpu_dispatch_data import DEFAULT_MAX_EVIDENCE_AGE_H, FLEET_FILE, LEDGER_BRANCH, LEDGER_REMOTE, MEMORY_GATE_DEFAULT, REPO_ROOT, Observation, ensure_ref, iso, parse_ts, read_journal_dir, read_reference
    from gpu_dispatch_occupancy import DeviceState, Window, build_windows, daily_series, device_states, load_fleet
    from gpu_dispatch_planning import Assignment, Job, VERDICT_ASSIGNED, measure_local_admission, measure_memory_gate, plan_jobs, render_occupancy, render_plan

# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------

def _load_jobs(path: Path) -> list[Job]:
    payload = json.loads(path.read_text(encoding="utf-8"))
    entries = payload.get("jobs") if isinstance(payload, dict) else payload
    jobs: list[Job] = []
    for entry in entries or []:
        jobs.append(Job(
            job_id=str(entry.get("id") or entry.get("job") or ""),
            vram_gib=float(entry.get("vram_gib") or 0.0),
            ram_gib=float(entry.get("ram_gib") or 0.0),
            est_minutes=int(entry.get("est_minutes") or 0),
            priority=int(entry.get("priority") or 0),
            issue=str(entry.get("issue") or ""),
            cmd=str(entry.get("cmd") or ""),
            note=str(entry.get("note") or ""),
            preferred_machine=str(entry.get("preferred_machine") or ""),
            actor=str(entry.get("actor") or "myia-ai-01:CoursIA-2"),
            tags=[str(t) for t in (entry.get("tags") or [])],
            blocked=str(entry.get("blocked") or "").strip(),
        ))
    return jobs


def _load_journals(args: argparse.Namespace) -> tuple[dict[str, list[Observation]], str]:
    if args.journal_dir:
        return read_journal_dir(Path(args.journal_dir)), str(args.journal_dir)
    repo = Path(args.repo) if args.repo else REPO_ROOT
    ref = args.ref or ensure_ref(repo, args.remote, args.branch)
    return read_reference(repo, ref), ref


def _apply_fleet(states: Sequence[DeviceState], roster: dict[str, dict[str, Any]]) -> None:
    for state in states:
        entry = roster.get(state.device)
        if not entry:
            continue
        state.vram_gib = float(entry.get("vram_gib") or 0.0) or None
        state.role = str(entry.get("role") or "")
        state.source = str(entry.get("source") or "")
        state.lane = str(entry.get("lane") or "")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Occupation GPU dans la duree et plan de routage (reference ops/gpu-ledger)."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--repo", help="racine du depot de travail (defaut : le depot de ce script)")
    common.add_argument("--remote", default=LEDGER_REMOTE)
    common.add_argument("--branch", default=LEDGER_BRANCH)
    common.add_argument("--ref", help="ref lu directement (evite un fetch)")
    common.add_argument("--journal-dir", help="dossier de journaux .jsonl locaux (mode hors-ligne)")
    common.add_argument("--fleet", default=str(FLEET_FILE))
    common.add_argument("--since", help="debut de la fenetre (ISO UTC)")
    common.add_argument("--until", help="fin de la fenetre (ISO UTC, defaut : maintenant)")
    common.add_argument("--json", action="store_true")
    common.add_argument("--no-daily", action="store_true",
                        help="omet la serie journaliere (fenetres longues : 57 lignes)")

    occupancy = sub.add_parser("occupancy", parents=[common], help="taux d'occupation par device et par jour")
    plan = sub.add_parser("plan", parents=[common], help="associe les jobs declares aux devices admissibles")
    plan.add_argument("--jobs", required=True, help="fichier JSON des jobs en attente")
    plan.add_argument("--max-evidence-age-hours", type=float, default=DEFAULT_MAX_EVIDENCE_AGE_H)
    plan.add_argument("--local-admission", action="store_true",
                      help="mesure l'admission de la machine locale (gpu_register.py) et "
                           "l'applique comme porte sur le device local")
    plan.add_argument("--local-gpu", type=int, default=2, help="index du GPU local")
    plan.add_argument("--memory-gate", default=MEMORY_GATE_DEFAULT,
                      help="porte de RAM de l'hote (workspace Maintenance)")
    plan.add_argument("--no-memory-gate", action="store_true",
                      help="n'invoque pas la porte de RAM (elle est alors absente, "
                           "pas verte)")

    args = parser.parse_args(argv)

    until = parse_ts(args.until) or datetime.now(timezone.utc)
    if args.since:
        since = parse_ts(args.since)
        if since is None:
            print(f"ERROR: --since illisible : {args.since}", file=sys.stderr)
            return 2
    else:
        since = until - timedelta(days=30)
    if since >= until:
        print("ERROR: la fenetre est vide (since >= until)", file=sys.stderr)
        return 2

    try:
        journals, ref = _load_journals(args)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    observations = [o for items in journals.values() for o in items]
    windows = build_windows(observations)
    states = device_states(observations, windows, since, until)
    _apply_fleet(states, load_fleet(Path(args.fleet)))

    if args.command == "occupancy":
        daily = daily_series(windows, since, until)
        if args.no_daily:
            daily = {}
        if args.json:
            payload = {
                "ref": ref,
                "since": iso(since),
                "until": iso(until),
                "devices": [
                    {
                        "device": s.device, "state": s.state, "holder": s.holder,
                        "evidence_age_h": s.evidence_age_h, "busy_h": round(s.busy_seconds / 3600.0, 3),
                        "occupancy_pct": s.occupancy_pct, "windows": s.windows,
                        "open_windows": s.open_windows, "vram_gib": s.vram_gib,
                        "role": s.role, "source": s.source,
                    }
                    for s in states
                ],
                "daily_h": {day: round(seconds / 3600.0, 3) for day, seconds in sorted(daily.items())},
                "open_windows": [
                    {"device": w.device, "since": iso(w.start), "workload": w.workload}
                    for w in windows if w.end is None
                ],
            }
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        else:
            print(render_occupancy(states, windows, since, until, daily))
        return 0

    if args.command == "plan":
        jobs = _load_jobs(Path(args.jobs))
        local_admission = None
        memory_gates: dict[str, dict[str, Any]] = {}
        if args.local_admission:
            repo = Path(args.repo) if args.repo else REPO_ROOT
            memory_gate = None
            if not args.no_memory_gate:
                memory_gate = measure_memory_gate(args.memory_gate)
                # La porte est interrogee **par lot** : c'est le besoin declare
                # qui la fait basculer (un lot de 16 Go laisse 17 Go, sous le
                # plancher de 24,9 Go, alors que l'etat courant est VERT).
                for job in jobs:
                    if job.ram_gib and not job.blocked:
                        verdict = measure_memory_gate(args.memory_gate, job.ram_gib)
                        if verdict is not None:
                            memory_gates[job.job_id] = verdict
            local_admission = measure_local_admission(args.local_gpu, repo, memory_gate)
        assignments = plan_jobs(
            jobs, states,
            max_evidence_age_h=args.max_evidence_age_hours,
            local_admission=local_admission,
            memory_gates=memory_gates,
        )
        if args.json:
            print(json.dumps(
                {"since": iso(since), "until": iso(until), "assignments": [a.to_dict() for a in assignments]},
                ensure_ascii=False, indent=2,
            ))
        else:
            print(render_plan(assignments))
        return 0 if any(a.verdict == VERDICT_ASSIGNED for a in assignments) else 1

    return 2
