#!/usr/bin/env python3
"""Launch the multi-agent prover on a specific sorry target.

Usage:
    python run_prover_bg.py --demo 9 --mode multi --iterations 10
    python run_prover_bg.py --file path/to.lean --line 563 --mode autonomous --iterations 8

Supports both demo-based (from prover/__init__.py DEMOS) and direct file/line targeting.

Signal lines (same tokens as the root agent_tests/run_prover_bg.py launcher):
    [CALIBRATION_STUB] theorem=<name> line=<n>   (#1453 sorry_replacement
                     target: approved proof stubbed in place, original
                     restored on exit — paired with [CALIBRATION_RESTORE])
    [CALIBRATION_RESTORE] approved proof restored
    [WALL] armed: <n>s ...                  (the launcher's own wall clock,
                     ``--wall-seconds``; at the wall: arrest snapshot,
                     trace, ``_result.json`` with ``wall_clock_exceeded``,
                     exit 124 — see ``_Wall``)
"""
import argparse
import asyncio
import json
import os
import re
import sys
import threading
import time
from datetime import datetime, timezone
from pathlib import Path

sys.stdout.reconfigure(line_buffering=True)
sys.stderr.reconfigure(line_buffering=True)

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from prover import DEMOS, PROVED_DEMOS, TraceLogger
from prover.provers import MultiAgentSorryProver, AutonomousProver
from prover.config import create_client, PROVIDERS
from prover.provider_gate import (
    effective_agent_providers,
    format_routing_summary,
    validate_provider_credentials,
)
from prover.lean_utils import (
    count_real_sorries,
    stub_theorem_proof,
    sweep_execution_leftovers,
)
from prover.tree_lock import (
    acquire_tree_lock,
    find_lean_project_root,
    release_tree_lock,
)

TRACES_DIR = Path(__file__).parent / "traces"
TRACES_DIR.mkdir(exist_ok=True)


def _peek_sorry_count(filepath: str) -> int:
    # Same contract as the root launcher: count REAL sorry tokens
    # (comment-stripped, word-bounded, #9402) from the file on disk; -1 on
    # read failure so callers comparing `== 0` never stub an unreadable file.
    try:
        return count_real_sorries(Path(filepath).read_text(encoding="utf-8"))
    except OSError:
        return -1


# Verdict ladder lives in prover/verdicts.py — single source shared with
# prover/baselines/analyze_traces.py (forensic #1453). The name is kept
# here because callers and tests import it from this module.
from prover.verdicts import derive_result_kind as _derive_result_kind  # noqa: E402


# --- Mur d'horloge du lanceur (#1453, passe 37) --------------------------------
#
# Passe 37 : ce lanceur n'avait aucune borne d'horloge propre. La passe a
# été coupée de l'extérieur (``timeout 1200``) : code 124, aucune trace
# d'arrêt, aucun ``_result.json`` -- le verdict de la passe s'est lu sur un
# fichier copié à la main. Le budget interne de ``prove_sorry`` (2700 s de
# RAISONNEMENT, hors temps de build) n'est pas un mur : il ne s'abat pas sur
# un ``lake build`` ni sur un appel de modèle qui ne revient pas.

WALL_EXIT_CODE = 124  # celui de timeout(1) : même lecture côté exploitant
WALL_RESULT_KIND = "wall_clock_exceeded"


def _wall_hard_exit(code: int) -> None:
    """Sortie immédiate du processus, appelée par le mur d'horloge.

    ``os._exit`` et non ``sys.exit`` : le mur tombe sur un fil d'horloge,
    pendant que le fil principal attend ``asyncio.run`` ; une exception
    système levée ici n'atteindrait jamais ce fil. Les tests la remplacent
    (ils observent la suite : arrêt de la tâche en vol, verrou rendu).
    """
    os._exit(code)


class _Wall:
    """Mur d'horloge du lanceur : à l'échéance, arrêt, verdict écrit, sortie.

    Armé par ``--wall-seconds``. À l'échéance, de l'intérieur du processus :

    1. copie byte pour byte du fichier cible tel qu'il est sur le disque
       (``<trace>_a_l_arret.lean`` dans ``TRACES_DIR``) ;
    2. sauvegarde de la trace ;
    3. écriture de ``<trace>_result.json`` avec ``result_kind`` valant
       ``wall_clock_exceeded``, la raison, et ``final_state_verified`` à
       ``False`` : rien n'a été vérifié à l'arrêt ;
    4. restauration de l'étalon de calibration s'il y en a un, balayage
       des restes d'exécution, restitution du verrou de l'arbre ;
    5. sortie, code ``124``.

    Un ``lake build`` en vol n'est pas tué par le mur : l'organe de
    compilation le borne lui-même (``lean_server._organ_run`` : budget par
    build, ``kill-tree`` à l'échéance).
    Un ``file_insert_lines`` en vol peut laisser en fin de fichier les lignes
    ``#check`` de sa sonde d'environnement : l'instantané d'arrêt les montre
    telles quelles ; elles ne sont pas l'œuvre de l'agent.

    ``state`` est le rendez-vous avec le corps du run (``_run_prover_locked``
    y dépose le compte initial, la trace, son nom, son instant de départ et,
    en mode ``multi``, le moyen d'arrêter la tâche en vol). Un mur de
    ``seconds <= 0`` est inerte : jamais armé, jamais armable. Désarmé par un
    run fini (``disarm()``), un mur ne se réarme pas.
    """

    def __init__(self, seconds: float, *, name: str, filepath: str, mode: str,
                 provider: str, coordinator_provider, iterations: int,
                 local_provider: str = "local"):
        self.seconds = float(seconds or 0.0)
        self.state: dict = {}
        self._run = {
            "name": name, "filepath": filepath, "mode": mode,
            "provider": provider,
            "coordinator_provider": coordinator_provider,
            "iterations": iterations, "local_provider": local_provider,
        }
        self._lock = threading.Lock()
        self._closed = self.seconds <= 0.0
        self._timer = None
        self._armed_at = None
        self._exit_hooks = []
        self._release = None

    def on_exit(self, hook) -> None:
        """Inscrit ``hook()`` : à jouer avant la sortie (restaurer un état)."""
        self._exit_hooks.append(hook)

    def release_with(self, hook) -> None:
        """Inscrit le geste qui rend le verrou de l'arbre avant la sortie."""
        self._release = hook

    def arm(self) -> None:
        """Déclenche le compte à rebours.

        Sans effet sur un mur inerte, armé ou désarmé : un run fini ne se
        réarme pas (armé une fois par exécution).
        """
        if self._closed or self._timer is not None:
            return
        self._armed_at = time.time()
        self._timer = threading.Timer(self.seconds, self.fire)
        self._timer.daemon = True
        self._timer.start()
        print(f"[WALL] armed: {self.seconds:g}s (--wall-seconds); at the wall: "
              f"arrest snapshot, trace, _result.json ({WALL_RESULT_KIND}), "
              f"exit {WALL_EXIT_CODE}", flush=True)

    def disarm(self) -> None:
        """Éteint le mur : un run fini n'a plus à être coupé.

        Le minuteur annulé est lâché (``_timer`` revient à ``None``) : l'état
        dit « plus de compte à rebours ». Le mur reste fermé.
        """
        with self._lock:
            self._closed = True
            timer, self._timer = self._timer, None
        if timer is not None:
            timer.cancel()

    def fire(self) -> None:
        """L'échéance. Termine le processus ; ne revient que sous test."""
        with self._lock:
            if self._closed:
                return
            self._closed = True
        self._each("report", self._report)
        for hook in list(self._exit_hooks):
            self._each("exit hook", hook)
        self._each("leftover sweep", lambda: sweep_execution_leftovers(
            self._run["filepath"], keep_sandboxes=True))
        if self._release is not None:
            self._each("lock release", self._release)
        _wall_hard_exit(WALL_EXIT_CODE)
        # Ici seulement sous test (sortie remplacée) : arrêter la tâche en vol.
        stop = self.state.get("stop")
        if stop is not None:
            self._each("task stop", stop)

    @staticmethod
    def _each(what: str, action) -> None:
        """Joue ``action`` ; au mur, un échec se dit et n'arrête pas la suite."""
        try:
            action()
        except Exception as exc:  # dernier recours : la sortie doit avoir lieu
            print(f"[WALL] {what} failed: {exc}", flush=True)

    def _report(self) -> None:
        """Instantané d'arrêt, trace, et ``_result.json`` du mur."""
        run, state = self._run, self.state
        now = time.time()
        elapsed = round(now - (state.get("start") or self._armed_at or now), 1)
        trace_name = state.get("trace_name") or (
            f"{run['mode']}_{str(run['name']).replace(' ', '_')}_{run['provider']}")
        original_sorry = state.get("original_sorry")
        final_sorry = None
        arrest_file = None
        try:
            data = Path(run["filepath"]).read_bytes()
            arrest_path = TRACES_DIR / f"{trace_name}_a_l_arret.lean"
            arrest_path.write_bytes(data)
            arrest_file = str(arrest_path)
            final_sorry = count_real_sorries(data.decode("utf-8"))
        except (OSError, UnicodeDecodeError) as exc:
            print(f"[WALL] arrest snapshot not taken: {exc}", flush=True)
        trace_file = None
        trace = state.get("trace")
        if trace is not None:
            try:
                trace_file = trace.save(trace_name)
            except Exception as exc:
                print(f"[WALL] trace not saved: {exc}", flush=True)
        measured = final_sorry is not None and original_sorry is not None
        summary = {
            "name": run["name"],
            "mode": run["mode"],
            "provider": run["provider"],
            "coordinator_provider": run["coordinator_provider"] or "openrouter (default)",
            "iterations": run["iterations"],
            "actual_iterations": None,
            "original_sorry": original_sorry,
            "final_sorry": final_sorry,
            # Même convention que le résumé de fin de run : positif = régression.
            "sorry_delta": (final_sorry - original_sorry) if measured else None,
            "sorry_reduction": (original_sorry - final_sorry) if measured else None,
            "result_kind": WALL_RESULT_KIND,
            "calibration": bool(state.get("calibration", False)),
            "elapsed_s": elapsed,
            "wall_seconds": self.seconds,
            "final_state_verified": False,
            "arrest_file": arrest_file,
            "result": {
                "status": WALL_RESULT_KIND,
                "reason": (
                    f"wall-clock limit of {self.seconds:g} s reached (--wall-seconds): "
                    f"the launcher stopped the run at the wall. The final state "
                    f"was NOT verified: no end-of-run build, no verdict from "
                    f"the prover."),
                "wall_seconds": self.seconds,
                "final_state_verified": False,
            },
            "trace_file": trace_file,
            "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        summary_path = TRACES_DIR / f"{trace_name}_result.json"
        summary_path.write_text(
            json.dumps(summary, indent=2, ensure_ascii=False, default=str),
            encoding="utf-8",
        )
        print(f"[WALL] wall-clock limit of {self.seconds:g}s reached "
              f"after {elapsed}s", flush=True)
        print(f"[WALL] arrest snapshot: {arrest_file}", flush=True)
        print(f"[WALL] summary: {summary_path} ({WALL_RESULT_KIND}; "
              f"final state NOT verified)", flush=True)


async def _prove_under_wall(prover, demo, iterations: int,
                            use_diagnosis_agent: bool,
                            concurrent_search_count: int, run_state: dict):
    """``prove_sorry`` du mode ``multi``, la tâche exposée au mur d'horloge.

    ``run_state["stop"]`` arrête la tâche depuis un autre fil ; sans mur, le
    corps est l'appel inchangé. Une annulation (``CancelledError``) n'est pas
    une ``Exception`` : elle traverse le ``except Exception`` du lanceur et
    n'est pas lue comme un plantage du prover.
    """
    task = asyncio.ensure_future(prover.prove_sorry(
        demo=demo, max_iterations=iterations,
        use_diagnosis_agent=use_diagnosis_agent,
        concurrent_search_count=concurrent_search_count))
    loop = asyncio.get_running_loop()
    run_state["stop"] = lambda: loop.call_soon_threadsafe(task.cancel)
    try:
        return await task
    finally:
        run_state.pop("stop", None)



# P2b (#7477 forensic): the launcher must aim at the line the DEMO description
# *intends*, not a stale `line` INT field. Descriptions embed two
# human-authored markers that `line` can drift away from after edits shift
# line numbers:
#   - "CURRENT TARGET = ... L<N>"  -> the intended target line
#   - "DO NOT TARGET <token>"      -> regions/lines to avoid
# Founding forensic (DEMO 62): a baseline run burned its whole remaining
# budget on a DO-NOT-TARGET line (NW L2970) while the description said
# CURRENT TARGET = ne (L2973). #6871 re-pointed the `line` field nw->ne by
# hand — but nothing prevents the stale-`line` class of bug from recurring.
# This reconciles the two before the run starts: warn always, and redirect
# `line` to the description's CURRENT TARGET on an unambiguous disagreement
# (the description is the human-authored intent, kept current — cf #6871).
# Conservative by design: warn-only on ambiguity, never hard-fail (the
# operator can still override via --file/--line); a no-op on every DEMO whose
# description carries no marker.
_DO_NOT_TARGET_RE = re.compile(r"DO\s*NOT\s*TARGET\s+([A-Za-z0-9_-]+)", re.IGNORECASE)
_CURRENT_TARGET_RE = re.compile(
    r"CURRENT\s+TARGET\s*=\s*.*?(?:L|line\s+?)(\d{2,6})", re.IGNORECASE
)


def _resolve_target_line(demo, line):
    """P2b (#7477): reconcile ``demo['line']`` with the description's intent.

    Returns ``(resolved_line, warnings)`` where ``warnings`` is a list of
    human-readable strings (empty when the target is clean). ``resolved_line``
    is the line the launcher should aim at: the description's CURRENT TARGET
    when it parses to a single line that disagrees with the ``line`` field,
    otherwise the original ``line`` unchanged. Never raises.
    """
    warnings = []
    description = (demo or {}).get("description") or ""
    if not description:
        return line, warnings

    # DO NOT TARGET tokens — informational only. These are region names (NW,
    # ne) or line labels, NOT line numbers; the token<->line association lives
    # in free-text prose and is too fragile to map mechanically, so we surface
    # the tokens for the operator without acting on them.
    do_not_target = _DO_NOT_TARGET_RE.findall(description)
    if do_not_target:
        warnings.append(
            "description marks DO NOT TARGET: " + ", ".join(do_not_target)
        )

    # CURRENT TARGET line — the authoritative intended target.
    current_matches = _CURRENT_TARGET_RE.findall(description)
    if len(current_matches) == 1:
        current_line = int(current_matches[0])
        if line is not None and current_line != line:
            warnings.append(
                f"description CURRENT TARGET line {current_line} differs from "
                f"demo line field {line} — redirecting to {current_line} "
                f"(description is the human-authored intent; cf #6871)"
            )
            return current_line, warnings
    elif len(current_matches) > 1:
        # Ambiguous parse (multiple CURRENT TARGET lines) — do not guess.
        warnings.append(
            f"description has {len(current_matches)} CURRENT TARGET line "
            f"matches {current_matches} — ambiguous, not redirecting"
        )

    return line, warnings


def run_prover(demo_num: int = None, filepath: str = None, line: int = None,
               mode: str = "multi", iterations: int = 8,
               provider: str = "zai", local_provider: str = "local",
               goal: str = "", director_provider: str = None,
               coordinator_provider: str = None,
               tactic_provider: str = None,
               search_provider: str = None,
               critic_provider: str = None,
               diagnosis_provider: str = None,
               use_diagnosis_agent: bool = False,
               concurrent_search_count: int = 0,
               force_lock: bool = False,
               wall_seconds: float = 0.0):
    """Run the prover on a target.

    ``wall_seconds`` (#1453, passe 37) : mur d'horloge du lanceur, en
    secondes ; ``0`` (défaut) n'arme rien et laisse le run inchangé. Le
    budget interne de ``prove_sorry`` (2700 s de raisonnement, hors temps
    de build) est indépendant et n'est pas modifié.
    """
    if demo_num is not None:
        if demo_num not in DEMOS:
            print(f"Demo {demo_num} not found. Available: {sorted(DEMOS.keys())}")
            sys.exit(1)
        if demo_num in PROVED_DEMOS:
            print(f"Demo {demo_num} ({DEMOS[demo_num]['name']}) is PROVED — skipping.")
            sys.exit(0)
        demo = DEMOS[demo_num]
        filepath = demo["file"]
        line = demo.get("line")
        name = demo["name"]
        # P2b (#7477): reconcile the target line with the description intent
        # before acquiring the tree lock. A stale `line` field (post-edit line
        # drift) silently aims the whole run at a DO-NOT-TARGET region and the
        # burn is invisible until iteration_cap. Warn always, redirect on an
        # unambiguous CURRENT TARGET disagreement.
        line, _target_warnings = _resolve_target_line(demo, line)
        for _w in _target_warnings:
            print(f"[TARGET-GUARD] {_w}")
    elif filepath:
        demo = {"file": filepath, "name": f"custom_{Path(filepath).stem}_L{line}",
                "line": line, "goal": goal}
        name = demo["name"]
    else:
        print("Must specify --demo or --file/--line")
        sys.exit(1)

    # #18709 fail-fast: refuse to launch when a routed provider has no
    # credentials, BEFORE taking the tree lock — same contract as the root
    # launcher (#1453). Founder case (po-2025, 2026-10-01, x2): Search/Critic
    # are P6-pinned to 'zai' and crashed 'Missing credentials' ~45 min in
    # (build + GoalExtract already done) on a lane without ZAI_API_KEY, and
    # this launcher exposed neither the override flags nor the gate.
    if mode == "multi":
        eff = effective_agent_providers(
            provider, local_provider,
            coordinator_provider=coordinator_provider,
            tactic_provider=tactic_provider,
            search_provider=search_provider,
            critic_provider=critic_provider,
            diagnosis_provider=diagnosis_provider,
            director_provider=director_provider,
            use_diagnosis_agent=use_diagnosis_agent)
    else:
        # AutonomousProver dials a single agent on ``provider`` — gating the
        # multi-agent map here would false-refuse the launch.
        eff = {"reasoning": provider}
    print(f"[GATE] ROUTING (carte de contrôle) {format_routing_summary(eff)}", flush=True)
    gate_problems = validate_provider_credentials(eff, PROVIDERS)
    if gate_problems:
        for _p in gate_problems:
            print(f"[GATE] {_p}")
        print(
            "[GATE] refusing to launch — set the listed keys or pass "
            "explicit --search-provider/--critic-provider/"
            "--diagnosis-provider overrides"
        )
        return {"name": name, "result_kind": "provider_gate",
                "reason": "; ".join(gate_problems)}

    # One prover per tree (#6790): run-7 was launched through THIS launcher
    # while run-6 held the same tree — run-7's cleanup reverted run-6's
    # build-passing candidate. Refuse the second run instead.
    tree_root = find_lean_project_root(filepath) or Path(filepath).resolve().parent
    lock_path, lock_msg = acquire_tree_lock(
        tree_root, demo_num if demo_num is not None else name, force=force_lock,
    )
    if lock_path is None:
        print(f"[LOCKED] {lock_msg}")
        return {"name": name, "result_kind": "locked", "reason": lock_msg}
    print(f"[TREE_LOCK] {lock_path}")
    # Mur d'horloge (#1453, passe 37) : armé sous le verrou, dès avant la
    # préparation du run. Il rend lui-même le verrou avant de sortir ; le
    # ``finally`` ci-dessous reste le chemin de sortie normal.
    wall = _Wall(wall_seconds, name=name, filepath=filepath, mode=mode,
                 provider=provider,
                 coordinator_provider=coordinator_provider,
                 iterations=iterations, local_provider=local_provider)
    wall.release_with(lambda: release_tree_lock(lock_path))
    wall.arm()
    try:
        return _run_with_calibration_stub(
            demo, name, filepath, line, mode, iterations, provider,
            local_provider, director_provider, coordinator_provider,
            tactic_provider, search_provider, critic_provider,
            diagnosis_provider, use_diagnosis_agent, concurrent_search_count,
            wall=wall,
        )
    finally:
        wall.disarm()
        release_tree_lock(lock_path)


def _run_with_calibration_stub(demo, name, filepath, line, mode, iterations,
                               provider, local_provider, director_provider,
                               coordinator_provider, tactic_provider,
                               search_provider, critic_provider,
                               diagnosis_provider,
                               use_diagnosis_agent, concurrent_search_count,
                               wall_seconds: float = 0.0, wall=None):
    """Run body under the tree lock, with #1453 calibration preparation.

    ``wall`` est le mur d'horloge du lanceur (``_Wall``), déjà armé par
    ``run_prover`` ; ``wall_seconds`` n'est lu que lorsque ``wall`` vaut
    ``None`` (appel direct) : le mur est alors construit et armé ici.

    Port of the root launcher mechanism (#13907, agent_tests/run_prover_bg.py
    ``_run_locked``): a DEMO declaring ``sorry_type: sorry_replacement``
    targets scaffolding committed WITH its approved proof — that proof is the
    ground truth the prover must reproduce, not a state to keep. Without this
    step, ``_run_prover_locked``'s pre-flight counts 0 real sorry and returns
    a false ``already_solved`` in seconds: the Conway calibration gradient
    (DEMOS 39-52) was dead-on-arrival through THIS launcher on demo 39
    (#1453).

    The stub is written in place BEFORE the pre-flight/spawn (0 -> 1 sorry)
    and the original bytes are restored in ``finally`` — bytes I/O, no
    newline translation — so the restore survives any exception path. The
    tree lock held by the caller already serialises in-place mutation
    (#6790). A ``stub_theorem_proof`` failure (unknown declaration, no ``:=``)
    raises BEFORE any write: a calibration run must fail loud rather than
    stub the wrong region.
    """
    if wall is None:
        wall = _Wall(wall_seconds, name=name, filepath=filepath, mode=mode,
                     provider=provider,
                     coordinator_provider=coordinator_provider,
                     iterations=iterations, local_provider=local_provider)
    wall.arm()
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
        # Au mur d'horloge, l'étalon est restauré avant la sortie comme sur
        # le chemin normal (le fichier du disque ne garde pas le stub).
        def _restore_calibration_at_wall() -> None:
            target_path.write_bytes(original)
            print("[CALIBRATION_RESTORE] approved proof restored (wall)", flush=True)
        wall.on_exit(_restore_calibration_at_wall)
        print(
            f"[CALIBRATION_STUB] theorem={demo['theorem_name']} "
            f"line={demo.get('line')} - approved proof stubbed to sorry, "
            f"original restored on exit"
        )

    calibration = calibration_target is not None
    run_result = None
    try:
        run_result = _run_prover_locked(
            demo, name, filepath, line, mode, iterations, provider,
            local_provider, director_provider, coordinator_provider,
            tactic_provider, search_provider, critic_provider,
            diagnosis_provider, use_diagnosis_agent, concurrent_search_count,
            calibration=calibration, run_state=wall.state,
        )
        return run_result
    finally:
        wall.disarm()
        if calibration_target is not None:
            calibration_target[0].write_bytes(calibration_target[1])
            print("[CALIBRATION_RESTORE] approved proof restored")
        # C4 (#1453 forensic, 2026-09-19): sweep the execution leftovers the
        # run may leave next to its target (GoalExtract probe, sandboxes) on
        # every exit path — under the tree lock, after the calibration
        # restore. Sandboxes survive an errored run: crash evidence.
        error_flag = sys.exc_info()[0] is not None or (
            isinstance(run_result, dict) and bool(run_result.get("error"))
        )
        sweep_execution_leftovers(filepath, keep_sandboxes=error_flag)


def _run_prover_locked(demo, name, filepath, line, mode, iterations, provider,
                       local_provider, director_provider, coordinator_provider,
                       tactic_provider, search_provider, critic_provider,
                       diagnosis_provider, use_diagnosis_agent,
                       concurrent_search_count, calibration=False,
                       run_state=None):
    """The original run body, executed while holding the tree lock.

    ``run_state`` : le dictionnaire de rendez-vous du mur d'horloge
    (``_Wall.state``) ; le corps y dépose ce que le mur doit écrire s'il
    s'abat avant la fin — compte initial, trace et son nom, instant de
    départ, moyen d'arrêter la tâche en vol.
    """
    original = Path(filepath).read_text(encoding="utf-8")
    original_sorry = count_real_sorries(original)
    if run_state is not None:
        run_state["original_sorry"] = original_sorry
        run_state["calibration"] = calibration
    print(f"Target: {name}")
    print(f"  File: {filepath} (line {line})")
    print(f"  Mode: {mode}, Iterations: {iterations}")
    print(f"  Provider: {provider}, Local: {local_provider}, Tactic: {tactic_provider or 'openrouter (default)'}, Coordinator: {coordinator_provider or 'openrouter (default)'}")
    print(f"  Initial sorry count: {original_sorry}")
    print()

    # P3 (#1453): dynamic pre-check — skip the (expensive) prover spawn when the
    # target file already has no sorry. The static PROVED_DEMOS set (above) only
    # covers demos curated by hand and goes stale; a target solved since the last
    # curation — or any direct --file/--line target that is already clean — would
    # otherwise still spawn a full multi-agent run for zero work (the forensic
    # "already-solved schedule" pathology). A count of 0 is a SAFE skip signal:
    # count_real_sorries strips comments/docstrings and word-bounds the token, so
    # == 0 guarantees there is genuinely nothing to prove and can never skip a
    # live target. (count > 0 still spawns the prover, exactly as before.)
    if original_sorry == 0:
        print(f"Already solved: 0 sorry in {filepath} — skipping prover spawn.")
        trace_name = f"{mode}_{name.replace(' ', '_')}_{provider}"
        summary = {
            "name": name,
            "mode": mode,
            "provider": provider,
            "coordinator_provider": coordinator_provider or "openrouter (default)",
            "iterations": iterations,
            "actual_iterations": 0,
            "original_sorry": 0,
            "final_sorry": 0,
            "sorry_delta": 0,
            "result_kind": "already_solved",
            "calibration": calibration,
            "elapsed_s": 0.0,
            "result": {"status": "already_solved",
                       "reason": "0 sorry in target file (pre-check, no prover spawn)"},
            "trace_file": None,
            "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        summary_path = TRACES_DIR / f"{trace_name}_result.json"
        summary_path.write_text(
            json.dumps(summary, indent=2, ensure_ascii=False, default=str),
            encoding="utf-8",
        )
        print(f"Summary: {summary_path}")
        return summary

    trace = TraceLogger(output_dir=str(TRACES_DIR))
    trace_name = f"{mode}_{name.replace(' ', '_')}_{provider}"

    if mode == "multi":
        prover = MultiAgentSorryProver(
            trace=trace, provider=provider, local_provider=local_provider,
            director_provider=director_provider,
            coordinator_provider=coordinator_provider,
            tactic_provider=tactic_provider,
            search_provider=search_provider,
            critic_provider=critic_provider,
            diagnosis_provider=diagnosis_provider)
        if director_provider:
            print(f"  Director: ENABLED (provider={director_provider})")
    else:
        prover = AutonomousProver(trace=trace, provider=provider)

    start = time.time()
    if run_state is not None:
        run_state.update({"trace": trace, "trace_name": trace_name,
                          "start": start})
    try:
        if mode == "multi":
            if run_state is not None:
                result = asyncio.run(_prove_under_wall(
                    prover, demo, iterations, use_diagnosis_agent,
                    concurrent_search_count, run_state))
            else:
                result = asyncio.run(
                    prover.prove_sorry(demo=demo, max_iterations=iterations,
                                       use_diagnosis_agent=use_diagnosis_agent,
                                       concurrent_search_count=concurrent_search_count)
                )
        else:
            result = prover.prove_sorry(demo=demo, max_iterations=iterations)
    except Exception as e:
        print(f"\nProver crashed: {e}")
        if mode == "multi":
            # #18709: print the per-agent provider map so a credentials
            # crash points at the culprit agent's provider instead of a
            # bare message (the constructor resolves P6 pins lazily enough
            # that the exception itself carries no agent name).
            print(
                "  [CRASH-CONTEXT] "
                f"search={getattr(prover, 'search_provider', '?')} "
                f"critic={getattr(prover, 'critic_provider', '?')} "
                f"diagnosis={getattr(prover, 'diagnosis_provider', '?')} "
                f"coordinator={getattr(prover, 'coordinator_provider', '?')} "
                f"tactic={getattr(prover, 'tactic_provider', '?')} "
                f"reasoning={provider} fast={local_provider}"
            )
        result = {"error": str(e)}
    elapsed = time.time() - start

    final = Path(filepath).read_text(encoding="utf-8")
    final_sorry = count_real_sorries(final)

    result_kind = _derive_result_kind(result, final_sorry, original_sorry)

    trace_path = trace.save(trace_name)

    print(f"\n{'='*60}")
    # FX-9 (#1453, ai-01 L2536 harvest): the prover result dict carries a
    # boolean ``success`` field, not a string ``status`` field — reading the
    # latter always fell through to the ``unknown`` default. Derive the
    # SUCCESS/FAILED label from the boolean to match the prover's own internal
    # RESULT line (provers.py:880/1580).
    _success = bool(result.get("success")) if isinstance(result, dict) else False
    print(f"RESULT: {'SUCCESS' if _success else 'FAILED'}")
    print(f"  Verdict: {result_kind}")
    print(f"  Sorry: {original_sorry} → {final_sorry}")
    _actual_iters = result.get("iterations") if isinstance(result, dict) else None
    print(f"  Iterations: {_actual_iters if _actual_iters is not None else '?'}/{iterations} (actual/budget)")
    print(f"  Time: {elapsed:.1f}s")
    print(f"  Trace: {trace_path}")
    print(f"{'='*60}")

    # Save result summary
    summary = {
        "name": name,
        "mode": mode,
        "provider": provider,
        "coordinator_provider": coordinator_provider or "openrouter (default)",
        # `iterations` is the REQUESTED budget (the max_iterations CLI arg). Kept
        # under this key for backward compat with existing trace analyzers.
        # `actual_iterations` is how many iterations the prover actually ran
        # (from the prover result; None if the run crashed before reporting).
        # Forensic (#1453 P4): the summary previously exposed only the budget, so
        # a run that hit the cap and one that exited early after 2 iterations were
        # indistinguishable in the top-level field — the actual count was buried
        # in `result["iterations"]`. Both are now legible side by side.
        "iterations": iterations,
        "actual_iterations": result.get("iterations") if isinstance(result, dict) else None,
        "original_sorry": original_sorry,
        "final_sorry": final_sorry,
        # Convention: sorry_delta = final - original. POSITIF = REGRESSION (plus de sorry), NEGATIF = progres. Oppose a tools.py (original - current). Forensic #1453 2026-06-23.
        "sorry_delta": final_sorry - original_sorry,
        "sorry_reduction": original_sorry - final_sorry,  # positif = progres (lecture non ambigue)
        # Canonical verdict (see _derive_result_kind): sorry_decreased |
        # structural_only | provider_outage | no_progress | crashed |
        # already_solved | heartbeat_budget_exceeded | decomposition_regression.
        "result_kind": result_kind,
        "calibration": calibration,
        "elapsed_s": round(elapsed, 1),
        "result": result,
        "trace_file": trace_path,
        "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    summary_path = TRACES_DIR / f"{trace_name}_result.json"
    summary_path.write_text(
        json.dumps(summary, indent=2, ensure_ascii=False, default=str),
        encoding="utf-8",
    )
    print(f"Summary: {summary_path}")

    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Run Lean prover on a target")
    parser.add_argument("--demo", type=int, help="Demo number from DEMOS dict")
    parser.add_argument("--file", help="Target .lean file path")
    parser.add_argument("--line", type=int, help="Sorry line number")
    parser.add_argument("--goal", default="", help="Goal state override for KB matching")
    parser.add_argument("--mode", default="multi", choices=["multi", "autonomous"])
    parser.add_argument("--iterations", type=int, default=8)
    parser.add_argument("--provider", default="openrouter",
                        help="Provider for AutonomousProver auto-mode agent "
                             "(default: openrouter). #1459: GLM-5.1 (zai) causes "
                             "87.8%% rate-limit errors; GPT-5.5 via openrouter "
                             "eliminates the cascade. Use 'zai' for fallback.")
    parser.add_argument("--local-provider", default="local")
    parser.add_argument("--director-provider", default=None,
                        help="Provider for the frontier DirectorAgent "
                             "(e.g. 'openrouter'). Omit to disable the "
                             "Director lane. Only used in --mode multi.")
    parser.add_argument("--coordinator-provider", default=None,
                        help="Provider for CoordinatorAgent (default: openrouter). "
                             "#1289: GLM-5.1 (zai) times out on complex Lean contexts; "
                             "GPT-5.5 via openrouter is 6x faster. "
                             "Only used in --mode multi.")
    parser.add_argument("--tactic-provider", default=None,
                        help="Provider for TacticAgent (default: openrouter). "
                             "#1289: GLM-5.1 (zai) times out at 1680s on complex "
                             "Lean tactic generation; GPT-5.5 via openrouter "
                             "expected ~60-120s. Only used in --mode multi.")
    parser.add_argument("--use-diagnosis-agent", action="store_true",
                        help="Enable DiagnosisAgent (LLM-powered qualitative "
                             "verification replacing mechanical VerifyExecutor). "
                             "Only used in --mode multi.")
    parser.add_argument("--search-provider", default=None,
                        help="Provider for SearchAgent. #7477 P6 routing pins "
                             "fast-class agents (Search/Critic/Diagnosis) to "
                             "'zai' via the p6_routing map — on a lane without "
                             "ZAI_API_KEY every multi run crashed 'Missing "
                             "credentials' ~45 min in with no override path "
                             "(#18709). This exposes the override the prover "
                             "class already accepts.")
    parser.add_argument("--critic-provider", default=None,
                        help="Provider for CriticAgent (see --search-provider).")
    parser.add_argument("--diagnosis-provider", default=None,
                        help="Provider for DiagnosisAgent (see "
                             "--search-provider). Only consumed when "
                             "--use-diagnosis-agent is set.")
    parser.add_argument("--concurrent-search", type=int, default=0,
                        help="Number of ADDITIONAL SearchAgents to run in "
                             "parallel (B.7). 0 = single search (default). "
                             "E.g. --concurrent-search 2 = 3 total search agents. "
                             "Only used in --mode multi.")
    parser.add_argument("--force-lock", action="store_true",
                        help="Break an existing .prover.lock even if its holder "
                             "looks alive or is on a foreign host (WSL<->Windows). "
                             "Operator decision — see #6790.")
    parser.add_argument("--wall-seconds", type=float, default=0.0,
                        help="Wall-clock limit of the WHOLE run, in seconds "
                             "(#1453, pass 37); 0 = no wall. At the wall the "
                             "launcher itself takes an arrest snapshot of the "
                             "target, saves the trace, writes _result.json with "
                             "result_kind=wall_clock_exceeded (final state NOT "
                             "verified) and exits 124. Independent of the "
                             "prover's own reasoning budget (2700 s, build time "
                             "excluded), which this flag does not change. An "
                             "in-flight lake build is bounded by the build "
                             "organ, not killed by the wall.")
    args = parser.parse_args()

    summary = run_prover(
        demo_num=args.demo,
        filepath=args.file,
        line=args.line,
        mode=args.mode,
        iterations=args.iterations,
        provider=args.provider,
        local_provider=args.local_provider,
        goal=args.goal,
        director_provider=args.director_provider,
        coordinator_provider=args.coordinator_provider,
        tactic_provider=args.tactic_provider,
        search_provider=args.search_provider,
        critic_provider=args.critic_provider,
        diagnosis_provider=args.diagnosis_provider,
        use_diagnosis_agent=args.use_diagnosis_agent,
        concurrent_search_count=args.concurrent_search,
        force_lock=args.force_lock,
        wall_seconds=args.wall_seconds,
    )
    if isinstance(summary, dict) and summary.get("result_kind") == "locked":
        sys.exit(3)  # same contract as the outer launcher (#6790)
    if isinstance(summary, dict) and summary.get("result_kind") == "provider_gate":
        sys.exit(5)  # #18709: same contract as the outer launcher gate
