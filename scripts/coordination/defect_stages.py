#!/usr/bin/env python3
"""Mesure les défauts détectés par étage et les reprises après fusion.

Lecture seule : interroge GitHub, les organes locaux et le journal merge_ready.
Les résultats sont des volumes observés, pas des taux de qualité causaux : une
absence de trace signée ne prouve pas l'absence de revue ou de correction.

Usage : python scripts/coordination/defect_stages.py --days 14 [--json]
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from collections import Counter
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
CI = SCRIPTS / "ci"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(CI))

import seat_production  # noqa: E402
import pool_review_verdicts  # noqa: E402
import merge_ready  # noqa: E402
import check_unaddressed_nits  # noqa: E402

REPO = "jsboige/CoursIA"
COORDINATOR = "myia-ai-01"


def _utc(value: str | None) -> datetime | None:
    if not value:
        return None
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
        return parsed.astimezone(timezone.utc) if parsed.tzinfo else None
    except (TypeError, ValueError):
        return None


def _run(command: list[str], env: dict[str, str] | None = None) -> str:
    result = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace", env=env)
    if result.returncode:
        raise RuntimeError((result.stderr or result.stdout or f"exit {result.returncode}").strip()[:500])
    return result.stdout


def _gh_env() -> dict[str, str]:
    env = os.environ.copy()
    token = _run(["gh", "auth", "token", "--user", "jsboige"]).strip()
    if not token:
        raise RuntimeError("jeton jsboige absent")
    env["GH_TOKEN"] = token
    return env


def fetch_closed_prs(since: str, until: str, env: dict[str, str]) -> list[dict[str, Any]]:
    """Fetch every merged PR in daily search slices (GH search caps at 1000)."""
    query = """
    query($cursor:String, $search:String!) {
      search(query:$search, type:ISSUE, first:100, after:$cursor) {
        pageInfo { hasNextPage endCursor }
        nodes {
          ... on PullRequest {
            number title body mergedAt createdAt author { login }
            reviews(last:100) { nodes { author { login } state body submittedAt } }
            comments(last:100) { nodes { author { login } body createdAt } }
          }
        }
      }
    }
    """
    start_dt, end_dt = _utc(since), _utc(until)
    if start_dt is None or end_dt is None:
        raise ValueError("borne de fenêtre UTC invalide")
    rows: list[dict[str, Any]] = []
    day = start_dt.replace(hour=0, minute=0, second=0, microsecond=0)
    while day < end_dt:
        day_end = min(day + timedelta(days=1), end_dt)
        day_start = max(day, start_dt)
        day_query = day.strftime("%Y-%m-%d")
        lower = day_start.strftime("%Y-%m-%dT%H:%M:%SZ")
        upper = day_end.strftime("%Y-%m-%dT%H:%M:%SZ")
        cursor = None
        seen = 0
        for _ in range(12):
            query_range = f"repo:{REPO} is:pr is:merged merged:{day_query}"
            args = ["gh", "api", "graphql", "-f", "query=" + query,
                    "-f", "search=" + query_range]
            if cursor:
                args += ["-f", "cursor=" + cursor]
            data = json.loads(_run(args, env))
            conn = data["data"]["search"]
            batch = conn.get("nodes") or []
            seen += len(batch)
            if seen >= 1000:
                raise RuntimeError(f"fenêtre journalière {lower}..{upper} atteint la limite 1000; résultat incomplet")
            for pr in batch:
                merged = _utc(pr.get("mergedAt"))
                if merged and start_dt <= merged < end_dt:
                    rows.append(pr)
            info = conn.get("pageInfo") or {}
            if not info.get("hasNextPage"):
                break
            cursor = info.get("endCursor")
            if not cursor:
                raise RuntimeError("pagination GitHub sans curseur")
        else:
            raise RuntimeError(f"pagination GitHub >1200 PR dans la journée {lower}")
        day += timedelta(days=1)
    unique = {int(row["number"]): row for row in rows}
    return list(unique.values())


def _stage_for_review(review: dict[str, Any]) -> str | None:
    author = ((review.get("author") or {}).get("login") or "").lower()
    if author in {"copilot-pull-request-reviewer", "clustermanager-myia", "hermes", "nanoclaw"}:
        return "bot"
    if author == COORDINATOR:
        return "coordinateur"
    if author in {"coursia-lane-po-2025[bot]", "myia-po-2025"}:
        return "adjoint"
    return None


def _has_defect_signal(text: str) -> bool:
    value = (text or "").upper()
    return any(token in value for token in (
        "CHANGES_REQUESTED", "COMMENT_WITH_CONCERNS", "REQUEST_CHANGES",
        "NEEDS_CHANGES", "VERDICT: CONCERNS", "BEFORE-MERGE", "AVANT MERGE",
        "RÉSERVE", "RESERVE", "À CORRIGER", "A CORRIGER",
    ))


def classify_pr(pr: dict[str, Any]) -> dict[str, Any]:
    """Classify observable defect signals per stage and post-merge follow-up."""
    stages: Counter[str] = Counter()
    first_detection: dict[str, str] = {}
    reviewers: list[tuple[datetime, str, dict[str, Any]]] = []
    for rv in (pr.get("reviews") or {}).get("nodes") or []:
        stage = _stage_for_review(rv)
        when = _utc(rv.get("submittedAt"))
        if stage and when:
            reviewers.append((when, stage, rv))
    for when, stage, rv in sorted(reviewers, key=lambda x: x[0]):
        state = (rv.get("state") or "").upper()
        if state == "CHANGES_REQUESTED" or _has_defect_signal(rv.get("body", "")):
            stages[stage] += 1
            first_detection.setdefault(stage, when.isoformat())

    merged_at = _utc(pr.get("mergedAt"))
    followup = False
    followup_prs: list[int] = []
    if merged_at:
        for cm in (pr.get("comments") or {}).get("nodes") or []:
            when = _utc(cm.get("createdAt"))
            if when and when > merged_at and _has_defect_signal(cm.get("body", "")):
                followup = True
    return {"number": pr.get("number"), "title": pr.get("title", ""),
            "mergedAt": pr.get("mergedAt"),
            "defect_signals_by_stage": dict(stages), "first_detection_by_stage": first_detection,
            "post_merge_rework_signal": followup, "post_merge_followup_prs": followup_prs}


_CURRENT_ENV: dict[str, str] = {}


def _args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--days", type=int, default=14)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--journal", type=Path, default=merge_ready.default_journal_path())
    return parser.parse_args(argv)


def measure(days: int, journal: Path, now: datetime | None = None) -> dict[str, Any]:
    if days <= 0 or days > 90:
        raise ValueError("--days doit être entre 1 et 90")
    end = now or datetime.now(timezone.utc)
    start = end - timedelta(days=days)
    since = start.strftime("%Y-%m-%dT%H:%M:%SZ")
    until = end.strftime("%Y-%m-%dT%H:%M:%SZ")
    env = _gh_env()
    # Child processes in the canonical readers inherit the identity pinned here.
    os.environ["GH_TOKEN"] = env["GH_TOKEN"]
    global _CURRENT_ENV
    _CURRENT_ENV = env

    # Respect the canonical organs for general production, current review verdicts,
    # and B.0 status; all are read-only and fail closed on unreadable sources.
    prod = json.loads(_run([sys.executable, str(HERE / "seat_production.py"), "--hours", str(days * 24), "--json"], env))
    pool = pool_review_verdicts.fetch_pool(REPO, 100, 100)
    verdict_counts = Counter(pool_review_verdicts.classify_pr(node)["verdict"] for node in pool)
    prs = fetch_closed_prs(since, until, env)
    results = [classify_pr(pr) for pr in prs]
    stages: Counter[str] = Counter()
    for row in results:
        stages.update(row["defect_signals_by_stage"])
    reworked = sum(row["post_merge_rework_signal"] for row in results)
    rate = (reworked / len(results)) if results else None
    journal_rows: Counter[str] = Counter()
    journal_malformed = 0
    try:
        for line in journal.read_text(encoding="utf-8").splitlines():
            try:
                entry = json.loads(line)
            except ValueError:
                journal_malformed += 1
                continue
            when = _utc(entry.get("ts")) if isinstance(entry, dict) else None
            if when and start <= when < end:
                journal_rows[str(entry.get("verdict") or "unknown")] += 1
    except FileNotFoundError:
        journal_rows["journal_absent"] += 1

    return {"repo": REPO, "window_utc": {"since": since, "until": until, "days": days},
            "definitions": {
                "stage_signals": "nombre de reviews/commentaires signalant une réserve; pas une attribution causale ni un dénominateur de défauts",
                "post_merge_rework": "merged PR avec commentaire après fusion signalant une réserve; proxy strict, sous-compte les corrections portées par une PR distincte",
                "merge_ready_journal": "comptes des verdicts observés dans le journal local de ce siège; journal non partagé, zéro ne signifie pas zéro évaluation",
                "current_pool_verdicts": "état actuel du pool ouvert, pas limité à la fenêtre historique",
            },
            "merged_prs": len(results), "stage_signal_counts": dict(stages),
            "post_merge_rework": {"count": reworked, "denominator": len(results), "fraction": rate,
                                  "proxy": "signal post-merge sur la PR fusionnée uniquement"},
            "merge_ready_local_journal": {"path": str(journal), "verdicts": dict(journal_rows),
                                          "malformed_lines": journal_malformed},
            "current_open_pool_verdicts": dict(verdict_counts),
            "seat_production": prod, "merged_pr_details": results}


def main(argv: list[str] | None = None) -> int:
    args = _args(argv)
    try:
        result = measure(args.days, args.journal)
    except (RuntimeError, ValueError, OSError, KeyError) as exc:
        print(json.dumps({"error": str(exc), "complete": False}, ensure_ascii=False))
        return 2
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(f"Fenêtre UTC : {result['window_utc']['since']} → {result['window_utc']['until']}")
        print(f"PR fusionnées: {result['merged_prs']}; signaux par étage: {result['stage_signal_counts']}")
        rm = result['post_merge_rework']
        print(f"Reprise post-fusion: {rm['count']}/{rm['denominator']} (proxy strict; fraction={rm['fraction']})")
        print(f"Verdicts du pool ouvert courant: {result['current_open_pool_verdicts']}")
        print("Limites et données détaillées disponibles avec --json.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
