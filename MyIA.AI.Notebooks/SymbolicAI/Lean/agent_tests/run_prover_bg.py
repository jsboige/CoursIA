"""Background-runnable harness for the multi-agent prover.

Usage:
    python -u run_prover_bg.py <demo_id> [--provider local|zai] [--max-iter N] \
                               [--workflow-timeout S] [--lean-backend native|wsl]

Designed to be launched via Bash run_in_background. Writes structured
progress + final verdict to stdout (use -u so it streams) and reads/writes
files in-place — the next iteration picks up wherever the file ended.

Output format (parseable by harvest scripts):
    [BG] iter=<n> sorry=<count> action=<text>
    [BG] FINAL ok=<bool> sorry=<final> elapsed=<s>
    [BG] OTEL_PATH=<absolute path>
    [BG] TRACE_PATH=<absolute path>
    [BG] TREE_LOCK <path>          (advisory lock taken, See #6790)
    [BG] LOCKED <reason>           (another prover holds the tree -> exit 3)
    [BG] CALIBRATION_STUB theorem=<name> line=<n>   (#1453 sorry_replacement
                                   target: approved proof stubbed in place,
                                   original restored on exit — paired with
                                   CALIBRATION_RESTORE)
    [BG] CALIBRATION_RESTORE approved proof restored
    [BG] DO_NOT_TARGET_REDIRECT requested_line=N -> M   (--line hit a DO NOT TARGET region; auto-redirected to CURRENT TARGET)
    [BG] DO_NOT_TARGET_REFUSED requested_line=N ...      (no safe CURRENT TARGET -> exit 4, workflow never launched)
    [BG] EXIT code=<rc>            (always printed, even on exception path)
    [BG] LEAN_BACKEND <backend|unset> (<motif>)
                                   (backend d'execution Lean demande par
                                   l'appelant ; sans demande, l'organe
                                   tranche et refuse si l'origine du cache
                                   est inconnue -- #35514)

Exit codes: 0 success, 2 bad demo_id, 3 tree locked (#6790), 4 target refused
(DO NOT TARGET, #7477 P2b), 5 provider credential gate (#1453, 2026-09-19),
6 demande de backend Lean fautive (#35514), 130 died before returning (#6790).

Launch WITHOUT piping through `tail`/`head`: `... | tee log | tail -30`
makes the task exit code tail's (0) and loses python's real one (run-6
forensic, #6790). Use `set -o pipefail` + `tee` alone, or redirect to a
file and Read it.

Concurrency: at most ONE prover run per Lean project tree. A second launch
on the same tree is refused (exit 3) while the first holds
`<lake_root>/.prover.lock` — run-7's cleanup destroyed run-6's
build-passing candidate when both ran on the same tree (#6790).
"""

from __future__ import annotations

import argparse
import asyncio
import faulthandler
import io
import os
import sys
import time
from pathlib import Path

# Dump native tracebacks on fatal signals (SIGSEGV/SIGABRT...) so a future
# run-6-style silent death leaves a signature in the log (#6790). Sous capture
# pytest, sys.stderr est un tampon sans fileno : enable() y leve
# io.UnsupportedOperation et tuait l'import du lanceur (2 tests rouges sur
# main, #24015). Un abandon silencieux y desactiverait le dump -- exactement
# ce que #6790 avait installe. Repli sur sys.__stderr__, le stderr d'origine
# du processus, qui porte un vrai descripteur : mesure au 01/11 (sonde
# capture 'sys' simulee), enable(stderr sans fileno) LEVE, enable(__stderr__)
# OK, dump ACTIF apres repli. Idee du repli : myia-po-2028:CoursIA-2 (#24023,
# retire comme doublon).
def _enable_faulthandler() -> None:
    for stream in (sys.stderr, sys.__stderr__):
        if stream is None:
            continue
        try:
            faulthandler.enable(stream)
        except (AttributeError, io.UnsupportedOperation, OSError, ValueError):
            continue
        else:
            return


_enable_faulthandler()

PROVER_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(PROVER_DIR))
# target_guard.py lives one level up (agent_tests/, alongside this launcher);
# make it importable regardless of cwd.
sys.path.insert(0, str(PROVER_DIR.parent))

# Force LEAN_PROJECT before importing prover modules so they see it.
DEFAULT_LEAN_PROJECT = (
    PROVER_DIR.parent.parent.parent / "GameTheory" / "social_choice_lean"
).resolve()
os.environ.setdefault("LEAN_PROJECT", str(DEFAULT_LEAN_PROJECT))

from target_guard import (  # noqa: E402
    DO_NOT_TARGET_EXIT,
    resolve_target_line,
)
# #35514 : le choix du backend d'execution Lean appartient a l'appelant.
# L'organe refuse de trancher quand l'origine du cache est inconnue ; ce
# module separe la demande explicite de l'absence de demande, sans jamais
# choisir a la place de l'organe.
from lean_backend_request import (  # noqa: E402
    BACKENDS_ORGANE,
    DemandeBackendInvalide,
    appliquer_backend,
)
from prover.config import DEMOS, PROVIDERS  # noqa: E402
from prover.provider_gate import (  # noqa: E402  (#18709: gate partage)
    effective_agent_providers,
    format_routing_summary,
    validate_provider_credentials,
)
from prover.provers import MultiAgentSorryProver  # noqa: E402
# Cycle-29 (#1453): the run-verdict classifier lives in the inner launcher
# (tests/test_freeze_loop_termination.py imports it from there); the root
# launcher logs the same verdict instead of re-deriving a divergent copy.
from prover.run_prover_bg import _derive_result_kind  # noqa: E402
from prover.trace import TraceLogger  # noqa: E402
from prover.lean_utils import (  # noqa: E402  (#9402: real-token counter)
    count_real_sorries,
    stub_theorem_proof,
    sweep_execution_leftovers,
)
from prover.tree_lock import (  # noqa: E402
    acquire_tree_lock,
    find_lean_project_root,
    host_id,
    pid_alive,
    read_lock,
    release_tree_lock,
)


def _bg(line: str) -> None:
    """Print a parseable [BG] line, flushing immediately."""
    print(f"[BG] {line}", flush=True)


#: Sortie du lanceur quand la demande de backend d'execution Lean est
#: fautive (option ou variable d'environnement hors de {native, wsl}).
#: Distincte du 2 (demo_id inconnu) pour qu'un log dise quelle faute a ete
#: commise.
LEAN_BACKEND_EXIT = 6


def _peek_sorry_count(filepath: str) -> int:
    # #9402: count REAL sorry tokens (comment-stripped, word-bounded) so the
    # pre/post DELTA forensic signal reflects discharged proofs, not prose
    # mentions in docstrings/comments. The legacy raw substring counter
    # over-counted x4-x13 on prose-dense files (HashlifeCorrectness: 52
    # substring hits vs 9 real tokens on origin/main 2026-08-04).
    try:
        return count_real_sorries(Path(filepath).read_text(encoding="utf-8"))
    except OSError:
        return -1


def _classify_result(result: dict, post_sorry, pre_sorry) -> str:
    """Terminal verdict of a run, distinct from the process exit code.

    Cycle-29 (#1453): DELEGATES to the canonical classifier
    ``prover.run_prover_bg._derive_result_kind`` — the same contract the
    inner launcher prints as its ``Verdict:`` line and
    tests/test_freeze_loop_termination.py pins (no_attempt vs freeze_loop
    vs no_progress ranking). This wrapper only adapts the launcher's sorry
    counts: a count that is None or negative (``_peek_sorry_count``'s
    OSError sentinel is -1) is UNKNOWN, not zero — equal sentinels are
    passed so ``sorry_decreased`` can never fire on missing data, while
    flag-based kinds still classify.
    """
    final = post_sorry if isinstance(post_sorry, int) and post_sorry >= 0 else None
    original = pre_sorry if isinstance(pre_sorry, int) and pre_sorry >= 0 else None
    if final is None or original is None:
        # One side unknown: no decrease claim is possible — collapse both
        # to the known side (0 if both unknown), else a missing post count
        # (sentinel -1) against a real pre count would read as a decrease.
        known = final if final is not None else original
        final = original = known if known is not None else 0
    return _derive_result_kind(result, final, original)


def _unmeasured_reason_line(result: dict) -> str | None:
    """Ligne structuree du motif d'admission (#35514), ou None.

    Le motif d'admission de l'organe confine (cap machine-wide, telemetrie
    illisible, budget insuffisant...) sort du resultat du prouveur. Il est
    ecrit sur une ligne a part : la recolte le lit sans analyser la phrase
    anglaise du message FINAL VERIFY, qui tronque un motif contenant un
    point et disparait des que la phrase change.
    """
    reason = result.get("unmeasured_reason")
    if not reason:
        return None
    return f"RESULT_UNMEASURED_REASON {reason}"


def _effective_agent_providers(args: argparse.Namespace) -> dict:
    """Resolve the per-role provider map exactly as the prover will.

    Thin ``args`` adapter over the shared ``prover.provider_gate``
    implementation (#18709) — the resolution logic lives there so the inner
    launcher (``prover/run_prover_bg.py``) gates identically instead of
    discovering a keyless P6-pinned agent 45 min into a run. Backward-
    compatible signature for ``tests/test_run_prover_bg_gate.py``.
    """
    return effective_agent_providers(
        args.provider,
        args.local_provider,
        coordinator_provider=getattr(args, "coordinator_provider", None),
        tactic_provider=getattr(args, "tactic_provider", None),
        search_provider=getattr(args, "search_provider", None),
        critic_provider=getattr(args, "critic_provider", None),
        diagnosis_provider=getattr(args, "diagnosis_provider", None),
        director_provider=getattr(args, "director_provider", None),
    )


def _validate_provider_credentials(eff: dict) -> list:
    """#1453 forensic (2026-09-19): fail-fast credential gate.

    Keyless localhost endpoints pass by design; a routed provider without
    credentials names the role + env var instead of burning a run. The
    implementation is shared with the inner launcher via
    ``prover.provider_gate`` (#18709).
    """
    return validate_provider_credentials(eff, PROVIDERS)


def _parent_lock_is_valid(tree_root: Path, owner_pid: int) -> bool:
    """Ne réutilise le lock que si son propriétaire vivant est le parent déclaré."""
    holder = read_lock(tree_root / ".prover.lock")
    return (
        owner_pid == os.getppid()
        and holder.get("pid") == owner_pid
        and holder.get("host") == host_id()
        and pid_alive(owner_pid)
    )


async def main(args: argparse.Namespace) -> int:
    demo = DEMOS.get(args.demo_id)
    if demo is None:
        _bg(f"ERROR demo_id={args.demo_id} not in DEMOS")
        return 2

    # #35514 : le backend d'execution Lean se DEMANDE, il ne se devine pas.
    # L'organe refuse de trancher quand l'origine du cache est inconnue ;
    # l'appelant fait la demande quand il en a une, et l'absence de
    # demande laisse l'organe trancher (refus compris).
    try:
        backend, motif_backend = appliquer_backend(
            getattr(args, "lean_backend", None), os.environ
        )
    except DemandeBackendInvalide as exc:
        _bg(f"ERROR lean_backend={exc}")
        return LEAN_BACKEND_EXIT
    _bg(f"LEAN_BACKEND {backend or 'unset'} ({motif_backend})")

    # #7477 P2b: enforce the DEMO's DO NOT TARGET markers BEFORE launching the
    # workflow. A locus the description marks DO NOT TARGET (founder case:
    # DEMO 62 NW L2970, already factored into p4_nw_shift_lemma #6869) is
    # auto-redirected to the DEMO's CURRENT TARGET (its default `line`), or
    # refused if no safe target exists. Forensic: a baseline aimed at such a
    # locus was correctly refused 4x by the agent but still scored
    # `no_progress` and burned to iteration_cap.
    effective_line, target_status = resolve_target_line(
        demo, getattr(args, "line", None)
    )
    if target_status == "refused":
        _requested = getattr(args, "line", None)
        _bg(
            f"DO_NOT_TARGET_REFUSED requested_line="
            f"{_requested if _requested is not None else demo.get('line')} is "
            f"marked DO NOT TARGET in the DEMO body and no safe CURRENT TARGET "
            f"exists; aborting before workflow."
        )
        return DO_NOT_TARGET_EXIT
    if target_status == "redirected":
        _bg(
            f"DO_NOT_TARGET_REDIRECT requested_line="
            f"{getattr(args, 'line', None)} -> {effective_line} "
            f"(CURRENT TARGET; requested line marked DO NOT TARGET in DEMO body)."
        )
        demo = {**demo, "line": effective_line}
    elif effective_line is not None and demo.get("line") != effective_line:
        _bg(f"LINE_OVERRIDE {demo.get('line')} -> {effective_line} (--line)")
        demo = {**demo, "line": effective_line}

    file_target = demo.get("file") or "(no file — synthetic theorem demo)"
    _bg(f"START demo_id={args.demo_id} name={demo['name']}")
    _bg(f"FILE  {file_target}")
    _bg(f"LINE  {demo.get('line')}")
    _bg(f"DIFF  {demo.get('difficulty')}")
    _bg(
        f"PROVIDER reasoning={args.provider} fast={args.local_provider} "
        f"tactic={getattr(args, 'tactic_provider', None) or 'openrouter'} "
        f"search={getattr(args, 'search_provider', None) or 'p6_routing'} "
        f"critic={getattr(args, 'critic_provider', None) or 'p6_routing'} "
        f"director={args.director_provider or 'none'} "
        f"max_iter={args.max_iter} workflow_timeout={args.workflow_timeout}s"
    )
    eff = _effective_agent_providers(args)
    _bg(f"PROVIDER_GATE_ROUTING (carte de contrôle) {format_routing_summary(eff)}")

    # #1453 fail-fast: refuse to launch when a routed provider has no
    # credentials, BEFORE stubbing the target or taking the tree lock.
    _gate_problems = _validate_provider_credentials(eff)
    if _gate_problems:
        for _p in _gate_problems:
            _bg(f"PROVIDER_GATE {_p}")
        _bg(
            "PROVIDER_GATE refusing to launch — set the listed keys or pass "
            "explicit --coordinator-provider/--tactic-provider/"
            "--search-provider/--critic-provider overrides"
        )
        return 5

    # One prover per tree (#6790): lock the lake root the run will mutate.
    tree_root = None
    if demo.get("file"):
        tree_root = find_lean_project_root(demo["file"])
    if tree_root is None:
        tree_root = Path(os.environ["LEAN_PROJECT"])
    if args.reuse_lock_pid is not None:
        lock_path = tree_root / ".prover.lock"
        if not _parent_lock_is_valid(tree_root, args.reuse_lock_pid):
            _bg("LOCKED external prover lock owner validation failed")
            return 3
        # The parent benchmark owns this canonical lock across both arms.
        # Its PID differs from this child, so release_tree_lock(None) below
        # deliberately leaves the parent's lock in place.
        _bg(f"TREE_LOCK_REUSED {lock_path} owner_pid={args.reuse_lock_pid}")
        release_path = None
    else:
        lock_path, lock_msg = acquire_tree_lock(
            tree_root, args.demo_id, force=args.force_lock
        )
        if lock_path is None:
            _bg(f"LOCKED {lock_msg}")
            return 3
        _bg(f"TREE_LOCK {lock_path}")
        release_path = lock_path
    try:
        return await _run_locked(args, demo, file_target)
    finally:
        release_tree_lock(release_path)


async def _run_locked(
    args: argparse.Namespace, demo: dict, file_target: str
) -> int:
    """Run body under the tree lock, with #1453 calibration preparation.

    A DEMO declaring ``sorry_type: sorry_replacement`` targets scaffolding
    committed WITH its approved proof — that proof is the ground truth the
    prover must reproduce, not a state to keep. Without this step the prover's
    pre-flight counts 0 real sorry, exits ``already_solved`` in 0.1 s and the
    run reports ``success=True`` with 0 iterations: the whole Conway
    calibration gradient (DEMOS 39-52) was dead-on-arrival this way (measured
    firsthand 2026-09-01 on demo 39, #1453).

    The stub is written in place (the tree lock already serialises in-place
    mutation, #6790) and the original bytes are restored in ``finally`` —
    bytes I/O, no newline translation.
    """
    calibration_target = None
    if (
        demo.get("sorry_type") == "sorry_replacement"
        and demo.get("file")
        and demo.get("theorem_name")
        and _peek_sorry_count(demo["file"]) == 0
    ):
        target_path = Path(demo["file"])
        original = target_path.read_bytes()
        # #17433: capture the COMMITTED sorry count BEFORE the stub write
        # and stash it on a demo COPY — provers.py's FX-6 guard measures
        # against the committed statement, not the stubbed file. Copy, not
        # mutation: DEMOS entries are module-level dicts shared across runs.
        demo = {**demo, "pre_stub_sorry_count": count_real_sorries(
            original.decode("utf-8"))}
        stubbed = stub_theorem_proof(
            original.decode("utf-8"), demo["theorem_name"]
        )
        target_path.write_bytes(stubbed.encode("utf-8"))
        calibration_target = (target_path, original)
        _bg(
            f"CALIBRATION_STUB theorem={demo['theorem_name']} "
            f"line={demo.get('line')} - approved proof stubbed to sorry, "
            f"original restored on exit"
        )

    calibration = calibration_target is not None
    run_result = None
    try:
        run_result = await _run_calibration_ready(
            args, demo, file_target, calibration=calibration
        )
        return run_result
    finally:
        if calibration_target is not None:
            calibration_target[0].write_bytes(calibration_target[1])
            _bg("CALIBRATION_RESTORE approved proof restored")
        # C4 (#1453 forensic, 2026-09-19): sweep the execution leftovers the
        # run may leave next to its target (GoalExtract probe, sandboxes) on
        # every exit path — under the tree lock, after the calibration
        # restore. Sandboxes survive a failed run: crash evidence.
        error_flag = sys.exc_info()[0] is not None or (
            isinstance(run_result, int) and run_result != 0
        )
        removed = sweep_execution_leftovers(
            file_target, keep_sandboxes=error_flag
        )
        if removed:
            _bg(
                f"LEFTOVER-SWEEP removed {len(removed)} leftover(s) next to "
                f"{Path(file_target).name}"
            )


async def _run_calibration_ready(
    args: argparse.Namespace,
    demo: dict,
    file_target: str,
    calibration: bool = False,
) -> int:
    """The original run body, executed while holding the tree lock."""
    pre_sorry = _peek_sorry_count(file_target) if demo.get("file") else None
    if pre_sorry is not None:
        _bg(f"PRE_FILE_SORRY_COUNT {pre_sorry}")

    trace_dir = PROVER_DIR / "prover" / "baselines" / "traces"
    trace_dir.mkdir(parents=True, exist_ok=True)
    tr = TraceLogger(output_dir=str(trace_dir))

    prover = MultiAgentSorryProver(
        trace=tr,
        provider=args.provider,
        local_provider=args.local_provider,
        director_provider=args.director_provider,
        coordinator_provider=getattr(args, "coordinator_provider", None),
        tactic_provider=getattr(args, "tactic_provider", None),
        search_provider=getattr(args, "search_provider", None),
        critic_provider=getattr(args, "critic_provider", None),
        diagnosis_provider=getattr(args, "diagnosis_provider", None),
    )

    t0 = time.time()
    try:
        result = await prover.prove_sorry(
            demo,
            max_iterations=args.max_iter,
            workflow_timeout_s=args.workflow_timeout,
        )
    except Exception as exc:
        elapsed = time.time() - t0
        _bg(f"EXCEPTION {type(exc).__name__}: {exc}")
        _bg(f"FINAL ok=False sorry=? elapsed={elapsed:.1f}")
        raise

    elapsed = time.time() - t0
    post_sorry = _peek_sorry_count(file_target) if demo.get("file") else None

    if post_sorry is not None:
        _bg(f"POST_FILE_SORRY_COUNT {post_sorry}")
        if pre_sorry is not None:
            _bg(f"DELTA {pre_sorry - post_sorry}")

    _bg(f"RESULT_KEYS {sorted(result.keys())}")
    _bg(f"RESULT_CALIBRATION {calibration}")
    _bg(f"RESULT_SUCCESS {result.get('success')}")
    # #1453: success=True with already_solved=True and 0 iterations is a NO-OP
    # exit, not a proof — make the distinction parseable for harvest scripts
    # instead of letting every already-solved exit read as a proven target.
    _bg(f"RESULT_ALREADY_SOLVED {bool(result.get('already_solved'))}")
    _bg(f"RESULT_BEST_SORRY {result.get('best_sorry')}")
    _bg(f"RESULT_ITERATIONS {result.get('iterations')}")
    _bg(f"RESULT_ATTEMPTS {result.get('attempts')}")
    _bg(f"RESULT_FREEZE_LOOP {result.get('freeze_loop')} "
        f"escalations={result.get('freeze_loop_escalations')}")
    _bg(f"RESULT_SORRY_EVOLUTION {result.get('sorry_evolution')}")
    # Cycle-29 (#1453): the single-line terminal verdict harvest scripts and
    # the coordinator read — no_attempt (freeze with ZERO submissions: change
    # model/provider, not iterations) is now distinguishable from freeze_loop
    # and from no_progress without re-parsing the RESULT_* block above.
    result_kind = _classify_result(result, post_sorry, pre_sorry)
    _bg(f"RESULT_KIND {result_kind}")
    # #35514 : le motif d'admission de l'organe confine (cap machine-wide,
    # telemetrie illisible, budget insuffisant...) sort du resultat dans un
    # CANAL STRUCTURE. La recolte ne doit pas le lire dans une phrase
    # anglaise du message FINAL VERIFY : cette lecture tronque un motif qui
    # contient un point et disparait des que la phrase change.
    _unmeasured_reason_line_text = _unmeasured_reason_line(result)
    if _unmeasured_reason_line_text:
        _bg(_unmeasured_reason_line_text)
    if result.get("skipped"):
        _bg(f"RESULT_SKIPPED reason={result.get('reason')} detail={result.get('detail')}")

    _bg(
        f"FINAL ok={bool(result.get('success'))} kind={result_kind} "
        f"sorry_after={post_sorry if post_sorry is not None else 'n/a'} "
        f"elapsed={elapsed:.1f}"
    )
    return 0


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser()
    p.add_argument("demo_id", type=int, help="Index in DEMOS dict (e.g. 9 for L325)")
    p.add_argument("--line", type=int, default=None,
                   help="Override the DEMO's target line. #7477 P2b: if the "
                        "requested line falls in a region the DEMO description "
                        "marks DO NOT TARGET, the launcher auto-redirects to the "
                        "DEMO's CURRENT TARGET (its default line), or refuses "
                        "(exit 4) if no safe target exists.")
    p.add_argument("--provider", default="local",
                   help="reasoning provider (local|zai|openai)")
    p.add_argument("--local-provider", default="local",
                   help="fast provider (default: local for SearchAgent)")
    p.add_argument("--max-iter", type=int, default=15,
                   help="max workflow iterations")
    p.add_argument("--workflow-timeout", type=int, default=1800,
                   help="wall-clock cap (seconds)")
    p.add_argument("--director-provider", default=None,
                   help="external LLM provider for strategic tactic guidance "
                        "(e.g. openrouter for GPT-5.5)")
    p.add_argument("--coordinator-provider", default=None,
                   help="Provider for CoordinatorAgent (default: openrouter). "
                        "#1289: GLM-5.1 (zai) times out; GPT-5.5 via openrouter is 6x faster.")
    p.add_argument("--tactic-provider", default=None,
                   help="Provider for TacticAgent (default: openrouter). "
                        "#1289: GLM-5.1 (zai) times out at 1680s on tactic generation; "
                        "GPT-5.5 via openrouter expected ~60-120s.")
    p.add_argument("--search-provider", default=None,
                   help="Provider for SearchAgent. #7477 P6 routing sends "
                        "fast-class agents (Search/Critic) via the p6_routing "
                        "map, typically to 'local' — --local-provider does not "
                        "reach them, and on a lane whose local vLLM is "
                        "unreachable (isolated /24, #9976) every run dies at "
                        "SearchAgent creation with Missing credentials. This "
                        "exposes the override the prover class already accepts "
                        "(measured firsthand on demo 39, #1453).")
    p.add_argument("--critic-provider", default=None,
                   help="Provider for CriticAgent (see --search-provider).")
    p.add_argument("--diagnosis-provider", default=None,
                   help="Provider for DiagnosisAgent (see --search-provider). "
                        "Only consumed when the diagnosis lane is enabled; "
                        "the P6 pin applies otherwise (#18709).")
    p.add_argument("--lean-backend", default=None,
                   choices=list(BACKENDS_ORGANE),
                   help="Backend d'execution Lean demande explicitement "
                        "(native|wsl). #35514 : l'organe refuse de choisir "
                        "quand un lac porte un cache d'origine inconnue ; "
                        "cette demande explicite lui est transmise par "
                        "LEAN_EXEC_BACKEND. Sans demande, l'organe tranche "
                        "et refuse si la preuve manque.")
    p.add_argument("--force-lock", action="store_true",
                   help="Break an existing .prover.lock even if its holder "
                        "looks alive or is on a foreign host (WSL<->Windows). "
                        "Operator decision — see #6790.")
    p.add_argument("--reuse-lock-pid", type=int, default=None,
                   help=argparse.SUPPRESS)
    return p.parse_args()


if __name__ == "__main__":
    # 130 is the sentinel for "died before returning" — the postlude below
    # prints it on the exception path so a log NEVER ends without an EXIT
    # marker on a python-level failure (run-6 silent-death forensic, #6790;
    # a SIGKILL still can't be caught — that's what the lock staleness +
    # faulthandler cover).
    _rc = 130
    try:
        _rc = asyncio.run(main(parse_args()))
    finally:
        _bg(f"EXIT code={_rc}")
    sys.exit(_rc)
