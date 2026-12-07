"""CLI layer of the adjoint prevalidation gate (T7 of #26364).

Extracted from ``scripts/check_adjoint_prevalidation.py`` so that the gate's
entry point becomes a dispatch shell: the argv surface (the parser, the mode
routing) and the rendering of every output live here, while the organ keeps
every decision (dossier evaluation, refutations, frozen-campaign veto,
verdict, exit code inputs).

The contract is byte-for-byte: same options, same ``--help``, same exit
codes, same stdout/stderr streams, same side effects. A call that worked
before works after.

Coupling: the organ's collaborators (constants, ``load_snapshot``,
``evaluate_with_dossier``, ``gh_identity``, ...) are resolved AT CALL TIME
through the namespace wired by ``wire()``, never imported by value. The
tests monkeypatch the organ (``mod.load_snapshot``, ``mod.gh_identity``,
...) and the late resolution makes those patches reach this layer.

This module is a LIBRARY, not a tool: it has no entry point of its own.
``scripts/ci/check_cli_help_coverage.py`` measures the ``--help`` of the
tools of ``scripts/``; the gate keeps that surface, this layer adds none.
"""

from __future__ import annotations

import argparse
import json
import sys
from typing import Any

_ORGAN = None


def wire(organ_namespace) -> None:
    """Branch the organ namespace (the organ calls this right after loading).

    ``organ_namespace`` is the organ module or a LIVE proxy on its globals:
    the attributes must be re-read on every access (the tests replace
    ``load_snapshot`` / ``gh_identity.pin_gh_token`` AFTER the load).
    """
    global _ORGAN
    _ORGAN = organ_namespace


def _O():
    """The wired organ namespace (live: the tests monkeypatch it)."""
    if _ORGAN is None:
        raise RuntimeError(
            "adjoint_prevalidation_cli non cable : l'organe doit appeler "
            "wire() apres son chargement (cf "
            "scripts/check_adjoint_prevalidation.py)."
        )
    return _ORGAN


def build_parser() -> argparse.ArgumentParser:
    """The gate's argv surface, unchanged.

    The description is the ORGAN's docstring, not this module's: ``--help``
    is part of the contract and the organ owns that text.
    """
    o = _O()
    parser = argparse.ArgumentParser(description=o.__doc__)
    parser.add_argument(
        "pr", type=int, nargs="?", default=None, help="pull request number"
    )
    parser.add_argument(
        "--queue", type=int, nargs="+", default=None, metavar="PR",
        help="#16480: derive a merge queue for the given pull requests -- "
        "oldest-first JSON, no persistent state. Verdicts per entry: "
        "READY / REVIEW_READY / DWELL_PENDING / BLOCKED / STALE, plus "
        "metrics and an `unknown` list for unreadable pull requests.",
    )
    parser.add_argument(
        "--consume", type=int, default=None, metavar="PR",
        help="#16480: revalidate ONE candidate at instant-T for an exact-head "
        "merge -- refuses any mutation (comment after the dossier, checks "
        "in-flight, DWELL floor not elapsed, unlifted review point). "
        "Exit 0 iff READY.",
    )
    parser.add_argument(
        "--queue-workers", type=int, default=o.QUEUE_WORKERS_DEFAULT,
        help="#22938: number of pull requests read in parallel "
             f"(default: {o.QUEUE_WORKERS_DEFAULT}; 1 = the sequential legacy "
             "path, kept for the callers that compare orderings).",
    )
    parser.add_argument(
        "--queue-time-budget", type=float, default=0.0, metavar="SECONDS",
        help="#22938: wall-clock budget for the queue pass. On expiry the "
             "partial queue is returned and the pull requests that were not "
             "read are named in `unknown` (0 = no budget).",
    )
    parser.add_argument(
        "--queue-progress", action="store_true",
        help="#22938: print one JSON line per classified pull request on "
             "stderr -- the payload on stdout stays complete and parseable.",
    )
    parser.add_argument(
        "--stale-after-minutes", type=int, default=o.STALE_AFTER_MINUTES_DEFAULT,
        help=f"dossier age beyond which a queue entry is STALE "
        f"(default: {o.STALE_AFTER_MINUTES_DEFAULT})",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable output")
    parser.add_argument(
        "--lane",
        default=o.ADJOINT_LANE,
        choices=sorted(o.QUALIFYING_LANES),
        help="lane emitting the dossier, for --template (default: the adjoint)",
    )
    parser.add_argument(
        "--fingerprint",
        action="store_true",
        help="print the live discussion fingerprint for a new dossier "
        "(compute it LAST, after every body edit and comment you intend "
        "to write -- any later human surface invalidates it, cf #16931)",
    )
    parser.add_argument(
        "--template",
        action="store_true",
        help="render a complete dossier template from the live snapshot",
    )
    parser.add_argument(
        "--derive-verdict",
        action="store_true",
        help="ORGAN MODE (#18933): derive the verdict from the live "
        "measurements (latest-wins checks + B.0 organ + unresolved threads "
        "+ draft), print it and exit 0 (READY) / 3 (BLOCKED). A READY "
        "dossier cites this command and its rc.",
    )
    parser.add_argument(
        "--emit",
        action="store_true",
        help="render a COMPLETE dossier (#18933): mechanical fields + "
        "verdict DERIVED by the organ + provenance "
        "(organ/organ-command/organ-rc). Only the reading acts "
        "(complete/body/scope/domain) stay for the emitting lane to fill.",
    )
    parser.add_argument(
        "--stack-index",
        action="store_true",
        help="#20251: print the open-PR stack index the stack door reads "
        "(per PR: own commits off main, and the PRs it is a stack top of). "
        "Read-only, no PR argument; exits 2 when the measurement itself "
        "fails, which is the same policy the door applies.",
    )
    return parser


def _stack_index_payload(index: dict[int, Any]) -> dict[str, Any]:
    """The ``--stack-index`` payload: what the stack door reads."""
    o = _O()
    return {
        "open_prs": len(index),
        "entries": {
            str(n): {
                "own_commits": len(e.commits),
                "stack_top_of": o._stack_partners(n, index),
                "reasons": o.stack_reasons(n, index),
            }
            for n, e in sorted(index.items())
        },
    }


def _run_stack_index() -> int:
    o = _O()
    index, incidents = o.build_stack_index()
    if index is None:
        for incident in incidents:
            print(f"STACK (WARN, mesure incomplete): {incident}",
                  file=sys.stderr)
        return o.EXIT_UNKNOWN
    print(json.dumps(_stack_index_payload(index), ensure_ascii=False, indent=2))
    return o.EXIT_READY


def _run_queue(args: argparse.Namespace) -> int:
    o = _O()

    def _progress(item: dict[str, Any]) -> None:
        print(json.dumps(item, ensure_ascii=False), file=sys.stderr, flush=True)

    result = o.build_queue(
        args.queue,
        stale_after_minutes=args.stale_after_minutes,
        workers=max(1, args.queue_workers),
        time_budget_seconds=(
            args.queue_time_budget if args.queue_time_budget > 0 else None
        ),
        progress=_progress if args.queue_progress else None,
    )
    print(json.dumps(result, ensure_ascii=False, indent=2))
    # File partielle = exploitable (les trous sont nommes dans `unknown`) ;
    # seule l'illegibilite TOTALE rend la queue inutilisable.
    return (
        o.EXIT_UNKNOWN
        if not result["queue"] and result["unknown"]
        else o.EXIT_READY
    )


def _run_consume(args: argparse.Namespace) -> int:
    o = _O()
    consume_metrics: dict[str, Any] = {}
    try:
        item = o.consume_pr(
            args.consume,
            stale_after_minutes=args.stale_after_minutes,
            metrics_out=consume_metrics,
        )
    except Exception as exc:  # noqa: BLE001 - UNKNOWN, pas un crash
        payload = {
            "pr": args.consume,
            "verdict": "UNKNOWN",
            "error": str(exc)[:300],
        }
        payload.setdefault("metrics", consume_metrics)
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return o.EXIT_UNKNOWN
    payload = item.to_json()
    payload["metrics"] = consume_metrics
    print(json.dumps(payload, ensure_ascii=False, indent=2))
    return o.EXIT_READY if item.verdict == o.VERDICT_READY else (
        o.EXIT_NO_DOSSIER
        if item.verdict == o.VERDICT_BLOCKED and "no dossier" in item.reject_cause
        else o.EXIT_BLOCKED_WITH_SUBSTANCE
    )


def _run_pull_request(args: argparse.Namespace) -> int:
    o = _O()
    try:
        snapshot = o.load_snapshot(args.pr)
        if args.derive_verdict:
            verdict, reasons = o.derive_verdict(snapshot)
            print(verdict)
            for reason in reasons:
                print(f"- {reason}", file=sys.stderr)
            return (
                o.EXIT_READY if verdict == o.VERDICT_READY
                else o.EXIT_BLOCKED_WITH_SUBSTANCE
            )
        if args.emit:
            block, verdict, reasons = o.render_emitted_dossier(
                snapshot, args.lane
            )
            print(block)
            for reason in reasons:
                print(f"# derived-blocked: {reason}", file=sys.stderr)
            return (
                o.EXIT_READY if verdict == o.VERDICT_READY
                else o.EXIT_BLOCKED_WITH_SUBSTANCE
            )
        if args.template:
            print(o.render_template(snapshot, args.lane))
            warning = o.restamp_warning(snapshot)
            if warning:
                print(f"WARNING: {warning}", file=sys.stderr)
            return 0
        if args.fingerprint:
            print(o.surfaces_fingerprint(snapshot))
            print(
                "certifies: PR body/title/state/base + issue comments + reviews "
                "+ review threads, as read just now (#16957)",
                file=sys.stderr,
            )
            print(
                "does NOT certify: check-runs. The gate re-verifies the live "
                "latest-wins check conclusions against the dossier's "
                "'checks:' claim at evaluation time and names any "
                "contradicting check. Pre-#16957 stamps that embedded checks "
                "stay acceptable only while that state is unchanged.",
                file=sys.stderr,
            )
            return 0
        verdict, errors, dossier = o.evaluate_pull_request(args.pr, snapshot)
    except (
        RuntimeError,
        KeyError,
        TypeError,
        ValueError,
        OSError,
        UnicodeError,
        json.JSONDecodeError,
    ) as exc:
        errors = [f"UNKNOWN: {exc}"]
        # #17418 Phase A : un rc=2 par rate-limit ne doit plus se lire comme
        # « pas de dossier » (rc=1). La banniere nomme la cause et la
        # remediation — c'est la confusion des deux qui a coute ~3 h de merge.
        if o.gh_identity.is_rate_limit_error(str(exc)):
            banner = o.gh_identity.rate_limit_banner(str(exc))
            print(banner, file=sys.stderr)
            errors.append(banner)
        result = {
            "pr": args.pr,
            "ready": False,
            "verdict": "UNKNOWN",
            "errors": errors,
            "stack": o.stack_measurement_state(),
        }
        print(json.dumps(result, ensure_ascii=False) if args.json else f"UNKNOWN -- {exc}")
        return o.EXIT_UNKNOWN

    # Veto user sur campagne gelee (#17040) : l'organe le lit au moment de se
    # prononcer (cf build_pull_request_result) -- il refuse le MERGE sans
    # inverser le verdict fonctionnel.
    frozen_reason, ready, result = o.build_pull_request_result(
        args.pr, snapshot, verdict, errors, dossier
    )
    if args.json:
        print(json.dumps(result, ensure_ascii=False))
    elif frozen_reason is not None and verdict == o.VERDICT_READY:
        print(
            f"FROZEN -- PR #{args.pr} belongs to a frozen campaign "
            f"({frozen_reason}); do not merge, dispatch to the lane author."
        )
    elif frozen_reason is not None:
        # Gel sur NO-DOSSIER ou BLOCKED : on COMPLETE la sortie du verdict
        # fonctionnel avec la mention du gel, sans la remplacer (#19630).
        if verdict == o.VERDICT_BLOCKED:
            print(
                f"BLOCKED-WITH-SUBSTANCE -- PR #{args.pr} has an intact adjoint dossier at "
                f"{snapshot['headRefOid']} attesting it is NOT mergeable."
            )
            print("  Do not open its surfaces: dispatch from the dossier's stated reason.")
            attested = ", ".join(
                f"{key}={dossier.fields.get(key, '')}" for key, _ in o.BLOCKING_FIELDS
            )
            blocked = ",".join(o.blocking_fields(dossier)) or "none named by the contract"
            print(f"  attested reason: {attested} (blocking: {blocked})")
        else:
            print(f"NO-DOSSIER -- PR #{args.pr} is not adjoint-prevalidated")
            for error in errors:
                print(f"  - {error}")
        print(
            f"  note: PR also belongs to a frozen campaign "
            f"({frozen_reason}); do not merge even if a dossier is added later."
        )
    elif ready:
        print(f"READY -- PR #{args.pr} prevalidated by adjoint at {snapshot['headRefOid']}")
        if o.is_out_of_fleet(snapshot):
            print(
                "  note: hors-flotte PR (claude/* + 'Hors flotte'): no fleet "
                "lane carries it, any qualifying lane is third-party (#17791)"
            )
    elif verdict == o.VERDICT_BLOCKED:
        print(
            f"BLOCKED-WITH-SUBSTANCE -- PR #{args.pr} has an intact adjoint dossier at "
            f"{snapshot['headRefOid']} attesting it is NOT mergeable."
        )
        print("  Do not open its surfaces: dispatch from the dossier's stated reason.")
        attested = ", ".join(
            f"{key}={dossier.fields.get(key, '')}" for key, _ in o.BLOCKING_FIELDS
        )
        blocked = ",".join(o.blocking_fields(dossier)) or "none named by the contract"
        print(f"  attested reason: {attested} (blocking: {blocked})")
    else:
        print(f"NO-DOSSIER -- PR #{args.pr} is not adjoint-prevalidated")
        for error in errors:
            print(f"  - {error}")
    if ready:
        code = o.EXIT_READY
    elif dossier is not None:
        # Dossier atteste : verdict fonctionnel (READY ou BLOCKED) tient.
        # BLOCKED+gel ou READY+gel -> rc=3 (le gate refuse le MERGE, le
        # gel COMPLETE la sortie). Un NO-DOSSIER+gel garde rc=1 : ce que le
        # gate refuse est le MERGE, pas la lecture de la PR (#19630).
        code = o.EXIT_BLOCKED_WITH_SUBSTANCE
    else:
        code = o.EXIT_NO_DOSSIER
    # #17315 : chiffres publies sur stderr (stdout reste le verdict parse par
    # les appelants) -- une lane secretaire peut agreger le cout par invocation.
    print(
        f"API usage: {o.API_USAGE['rest']} REST, "
        f"{o.API_USAGE['graphql']} GraphQL operation(s)",
        file=sys.stderr,
    )
    return code


def run(argv: list[str] | None = None) -> int:
    """The gate's CLI: parse argv, route to the mode, render, return the rc.

    ``argv`` defaults to ``sys.argv[1:]\` (argparse's own convention), so
    the organ's call site keeps reading the process arguments.
    """
    o = _O()
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.stack_index:
        return _run_stack_index()
    modes = sum(bool(m) for m in (args.pr, args.queue, args.consume))
    if modes != 1:
        parser.error(
            "exactly one of <pr>, --queue <PRs...>, --consume <PR> is required"
        )
    if args.queue is not None:
        return _run_queue(args)
    if args.consume is not None:
        return _run_consume(args)
    return _run_pull_request(args)
