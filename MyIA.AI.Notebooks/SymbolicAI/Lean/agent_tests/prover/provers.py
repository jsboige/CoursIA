"""Provers: MultiAgentSorryProver and AutonomousProver.

MultiAgentSorryProver uses the WorkflowBuilder graph with 4 specialized agents.
AutonomousProver uses a single agent with full editing powers.
"""

import base64
import json
import os
import re
import time
import difflib
from pathlib import Path
from datetime import datetime
from typing import Optional

from agent_framework import ToolResultCompactionStrategy

from .trace import TraceLogger
from .state import ProofState, SorryContext, ProofPhase, PHASE_TRANSITIONS, TacticAttempt
from .p4_final_verify import (_evaluate_final_verify, _structural_proof_verdict,
                              _verdict_integrity_gate,
                              _proved_axiom_verdict)
from .prover_gates import (
    REVERIFY_LEG_PRESERVE,
    REVERIFY_LEG_UNKNOWN,
    _ReverifyUnknown,
    _autonomous_success_gate,
    _deadline_keeps_latched_proof,
    _final_verify_is_false_negative,
    _guard_baseline_sorry_count,
    _proof_verdict_from_organ,
    _stmt_mutation_guard,
    decide_def_body_sorry,
    decide_honest_sorry,
    decide_in_statement_sorry,
    decide_intractable,
    decide_reverify_leg,
    decide_true_placeholder_goal,
    refusal_banner,
    reverify_leg_verdict,
)
from .decomposition_regression import (
    is_decomposition_regression,
    is_same_count_zero_verified,
    is_worsened_unproven,
)
from .lean_utils import (
    extract_sorry_block, get_goal_state, verify_sorry_replacement,
    extract_hypotheses, extract_local_lemmas, build_def_type_warnings,
    is_honest_sorry, sorry_is_in_statement, sorry_is_def_body,
    count_real_sorries, is_true_placeholder_goal,
)
from .tools import SearchTools, TacticTools, CriticTools, CoordinatorTools, DiagnosisTools
from .agents import (
    create_search_agent,
    create_tactic_agent,
    create_critic_agent,
    create_coordinator_agent,
    create_director_agent,
    create_diagnosis_agent,
)
from .p6_routing import _validate_provider_override
from .workflow import ProofWorkflowBuilder, ProofMessage
from .instructions import (
    AUTONOMOUS_PROVER_INSTRUCTIONS,
    augment_instructions,
    autonomous_prover_instructions,
)
from .config import create_client, HONEST_SORRIES
from . import attempt_history
from .knowledge import ProofKnowledgeBase
from .otel_setup import enable_prover_otel

_PROVER_DIR = Path(__file__).resolve().parent

# P5 (Epic #1453 forensic, 2026-05-29): version-controlled KB of documented
# INTRACTABLE targets. Loaded once, lazily, from baselines/intractable_targets.json.
_INTRACTABLE_KB_PATH = _PROVER_DIR / "baselines" / "intractable_targets.json"
_intractable_kb_cache: Optional[list] = None


def _load_intractable_kb() -> list:
    """Load the documented-intractable targets KB (cached, best-effort).

    Returns the list under the ``targets`` key, or [] if the file is missing
    or malformed. A missing/broken KB must never crash the prover — it simply
    means no pre-screen entries (degrade to the prior behaviour).
    """
    global _intractable_kb_cache
    if _intractable_kb_cache is not None:
        return _intractable_kb_cache
    try:
        data = json.loads(_INTRACTABLE_KB_PATH.read_text(encoding="utf-8"))
        targets = data.get("targets", [])
        _intractable_kb_cache = targets if isinstance(targets, list) else []
    except (OSError, json.JSONDecodeError, ValueError):
        _intractable_kb_cache = []
    return _intractable_kb_cache


def _match_intractable_kb(filepath: str, sorry_line: int) -> Optional[dict]:
    """Return the matching KB entry for (filepath, sorry_line), else None.

    Matching is filename-based (NOT absolute-path-based) so the KB is portable
    across machines — config.py resolves machine-specific absolute paths. An
    entry matches when its ``file`` basename equals the target basename AND
    either (a) ``match_by_file_only`` is true (any sorry in that file), or
    (b) its ``line`` equals ``sorry_line``.
    """
    try:
        target_name = Path(filepath).name
    except (TypeError, ValueError):
        return None
    for entry in _load_intractable_kb():
        if not isinstance(entry, dict):
            continue
        if entry.get("file") != target_name:
            continue
        if entry.get("match_by_file_only"):
            return entry
        if entry.get("line") == sorry_line:
            return entry
    return None


def _refuse_intractable(filepath: str, sorry_line: int,
                        demo_name: str) -> Optional[dict]:
    """Refus cible si la cible est documentee INTRACTABLE.

    P5 (Epic #1453). Coquille d'orchestration : elle lit la base de
    connaissances versionnee (baselines/intractable_targets.json) et, sur une
    correspondance, renvoie un dict de resultat que l'appelant renvoie
    immediatement — AVANT qu'aucun agent ne demarre. Sinon renvoie None.

    Distinct de _refuse_honest_sorry (sorrys genuinement non prouvables) :
    ces cibles sont prouvables en principe mais bloquees derriere 200 a 300
    lignes de formalisation nouvelle que le prover ne peut pas inventer.
    Boucler des agents dessus ne fait que bruler le budget d'iterations
    (forensique : 9 sessions sur 13 sans director, environ 8,2 h perdues).

    La DECISION (code de verdict, detail, texte affiche) est dans
    prover_gates.decide_intractable ; cet organe lit la base et imprime le
    bandeau de refus.
    """
    entry = _match_intractable_kb(filepath, sorry_line)
    if entry is None:
        return None
    decision = decide_intractable(entry, filepath, sorry_line, demo_name)
    print(refusal_banner(decision["message"]))
    return decision["verdict"]


def _refuse_honest_sorry(filepath: str, sorry_line: int,
                         demo_name: str) -> Optional[dict]:
    """Refus cible si le sorry vise est HONNETE.

    Coquille d'orchestration : elle interroge le registre statique
    HONEST_SORRIES et, seulement si le registre ne designe pas la ligne, le
    balayage dynamique des commentaires (is_honest_sorry). Sur une
    correspondance, elle renvoie un dict de resultat que l'appelant renvoie
    immediatement ; sinon None.

    La DECISION (registre statique prioritaire, code de verdict, detail,
    texte affiche) est dans prover_gates.decide_honest_sorry ; cet organe
    fait les lectures et imprime le bandeau de refus.
    """
    static = HONEST_SORRIES.get(filepath, {})
    static_hit = sorry_line in static
    static_reason = static[sorry_line] if static_hit else ""
    is_honest = False
    comment_block = ""
    if not static_hit:
        # Le registre statique l'emporte : on ne balaie les commentaires que
        # si aucun registre ne designe la ligne.
        is_honest, comment_block = is_honest_sorry(filepath, sorry_line)
    decision = decide_honest_sorry(static_hit, static_reason, is_honest,
                                   comment_block, filepath, sorry_line,
                                   demo_name)
    if decision is None:
        return None
    print(refusal_banner(decision["message"]))
    return decision["verdict"]


def _refuse_in_statement_sorry(filepath: str, sorry_line: int,
                               demo_name: str) -> Optional[dict]:
    """Refus cible si le sorry vise est DANS L'ENONCE.

    FX-6b (#1453) : un sorry place AVANT le ``:=`` de sa declaration
    englobante est un trou dans l'ENONCE lui-meme (par exemple
    Reidemeister.lean L545, ``sorry -- ambient_isotopic k1 k2`` dans un Iff).
    Aucune session ne peut le fermer honnetement : tout « correctif » mute
    le theoreme — c'est exactement la famille des fausse-reussites que la
    porte FX-6 rattrape plus bas. Refuser ici economise la session entiere
    (190 a 2600 s observees) au lieu de boucler jusqu'au plafond
    d'iterations.

    Coquille d'orchestration : elle lit le fichier et fait le balayage
    textuel (sorry_is_in_statement) ; la DECISION (code de verdict, detail,
    texte affiche) est dans prover_gates.decide_in_statement_sorry. Renvoie
    None quand le fichier est illisible (la session continue ; les gardes
    plus bas s'appliquent toujours).
    """
    try:
        content = Path(filepath).read_text(encoding="utf-8")
    except OSError:
        return None
    decision = decide_in_statement_sorry(
        sorry_is_in_statement(content, sorry_line), filepath, sorry_line,
        demo_name)
    if decision is None:
        return None
    print(refusal_banner(decision["message"]))
    return decision["verdict"]


def _refuse_def_body_sorry(filepath: str, sorry_line: int,
                           demo_name: str) -> Optional[dict]:
    """Refus cible si le sorry vise est le CORPS d'une declaration de
    genre definition.

    #12658 : un sorry apres le `':='` d'un def/abbrev/instance/structure/
    inductive/class EST la valeur de la definition — le remplir est un acte
    de CONCEPTION, pas une preuve. ``def alexanderPolynomial (k : Knot) :=
    sorry`` remplace par ``1`` ne prouve rien : il DEFINIT silencieusement
    un objet faux (la fonction Delta du noeud trifoil vaut t^2 - t + 1).
    Six cibles vivantes (Conway.lean alexanderPolynomial / IsSmoothlySlice /
    IsTopologicallySlice, et leurs jumelles FR + EN) sont exactement de cette
    forme. La garde STMT_MUTATION_FALSE_SUCCESS plus bas ne la voit pas : le
    fichier compile, le compte de sorry baisse, aucun enonce n'a ete reecrit
    — c'est un corps de definition qui a ete ecrit. Refuser a l'entree
    (avant la sonde de compilation FX-5, contrairement a FX-5 qui est un
    balayage textuel) economise la session entiere.

    Coquille d'orchestration : elle lit le fichier et fait le balayage
    textuel (sorry_is_def_body) ; la DECISION (code de verdict, detail,
    texte affiche) est dans prover_gates.decide_def_body_sorry. Renvoie
    None quand le fichier est illisible (la session continue ; les gardes
    plus bas s'appliquent toujours).
    """
    try:
        content = Path(filepath).read_text(encoding="utf-8")
    except OSError:
        return None
    decision = decide_def_body_sorry(
        sorry_is_def_body(content, sorry_line), filepath, sorry_line,
        demo_name)
    if decision is None:
        return None
    print(refusal_banner(decision["message"]))
    return decision["verdict"]


def _refuse_true_placeholder_goal(filepath: str, sorry_line: int,
                                  demo_name: str) -> Optional[dict]:
    """Refus cible si le but du sorry vise est `True`.

    FX-5 (#1453) : un sorry dont le but est le Prop trivial `True` n'est
    jamais une obligation legitime (True se prouve par `trivial`). Il
    nait d'un enonce mute ou vide, ou d'un sous-but de decomposition
    degenere ; le symptome en aval — le rejeu L545 — est le TacticAgent qui
    boucle 13 fois sur « The task is already complete » parce qu'il n'y a
    rien a prouver. La forme « mutation en enonce » est deja bloquee en
    amont par FX-6b ; celle-ci rattrape la forme « corps de sorry ». La
    detection lance UNE compilation-sonde (`exact True.intro`) ; seul un
    but `True` se ferme sous cette sonde, donc le verdict est sans faux
    positif QUAND la compilation-sonde a effectivement elabore le fichier —
    FX-5b (sortie vide sur une compilation coupee ou plantee) et FX-5c
    (lignes `error:` sans position sur une compilation en echec
    d'infrastructure : paquet corrompu, module inconnu) s'abstiennent tous
    deux, sans refus : l'absence d'erreurs numerotees n'est pas une preuve
    de fermeture quand l'elaborateur n'a jamais tourne.

    Coquille d'orchestration : elle lance la sonde (qui exige Lean) ; la
    DECISION (code de verdict, detail, texte affiche) est dans
    prover_gates.decide_true_placeholder_goal. Renvoie None en cas
    d'ambiguite (ne bloque jamais une session legitime) ; le cout de la
    sonde est faible devant les 190 a 2600 s qu'elle economise quand elle
    declenche.
    """
    is_true, reason = is_true_placeholder_goal(filepath, sorry_line)
    decision = decide_true_placeholder_goal(is_true, reason, filepath,
                                            sorry_line, demo_name)
    if decision is None:
        return None
    print(refusal_banner(decision["message"]))
    return decision["verdict"]


def _reverify_compiles_clean(filepath: str, tactic_tools) -> bool | _ReverifyUnknown:
    """#6790 trust gate, tri-state since #18432.

    Invalidates the verifier cache and runs ONE independent fresh
    ``force=True`` build of the exact on-disk content (parsed with the
    authoritative ``": error:"`` contract, #6831), BEFORE trusting a
    false-negative verify and preserving (ai-01 calibration
    msg-20260716T080013-ltad25).

    Returns:

    * ``True`` — fresh build compiles with zero errors -> PRESERVE (#6790
      behavior unchanged).
    * ``False`` — >= 1 real parseable error, or the re-verify itself
      crashed (fail closed) -> REVERT (#6790 behavior unchanged).
    * ``_ReverifyUnknown`` — NO verdict exists, on either of two routes:
      the wall-clock budget was exhausted (#18432), or the fresh build
      reported zero parseable errors while ``level_1_build`` stayed False —
      the manifest/cache incoherence that triggers this re-verify in the
      first place, which is an absence of verdict rather than evidence of
      breakage (#1453, pass 24 on 2026-11-04 destroyed a correct proof on
      that branch).

    The timeout test deliberately precedes the error parse (see the comment
    at that branch): a timed-out build is UNKNOWN even when its partial
    output carries a diagnostic, so the candidate is archived before the
    original is restored rather than discarded on an unfinished build.
    """
    from .verifier import get_verifier
    from .tools import _parse_lean_errors  # authoritative parser (#6831)
    try:
        verifier = get_verifier()
        if verifier is not None:
            type(verifier).invalidate(filepath)
        # Le cache conserve l'entrée du contenu courant : forcer le nouveau build.
        raw = tactic_tools.compile(force=True)
        rv = json.loads(raw)
    except Exception as _e:
        print(f"  RE-VERIFY crashed: {_e} — conservatively revert (do NOT preserve).")
        return False
    if rv.get("organ_refused"):
        # #35514 : la raison d'admission de l'organe voyage avec l'etat
        # INCONNU jusqu'au message final, au lieu d'etre jettee ici.
        return _ReverifyUnknown("organ_refused", None,
                                detail=rv.get("organ_refused_reason"))
    if rv.get("wall_clock_timeout"):
        # Checked BEFORE the error parse: on a verdict-less timeout the raw
        # output parses to 0 errors, which historically fell through to the
        # REVERT branch — the founding #18432 defect.
        _to = rv.get("timeout_s")
        print(
            f"  RE-VERIFY UNKNOWN (#18432): fresh independent build hit the "
            f"wall-clock budget ({_to}s) — NO compile verdict exists."
        )
        return _ReverifyUnknown("wall_clock_timeout", _to)
    fresh_errors = _parse_lean_errors(rv.get("raw_output", "") or rv.get("errors", ""))
    if fresh_errors:
        print(
            f"  RE-VERIFY FAILED: fresh independent build of the on-disk content "
            f"reports {len(fresh_errors)} error(s) — the false-negative verify was "
            f"MISLEADING; the snapshot is truly broken -> REVERT (#6790 hardening)."
        )
        return False
    if not rv.get("level_1_build", False):
        # Zero parseable errors AND level_1_build False is the SAME incoherence
        # that sent us into this re-verify ("FINAL VERIFY INCOHERENT ... worktree
        # manifest warning / cache state"). Re-reading level_1_build as the gate
        # one level down reintroduces it, and it destroyed a correct proof:
        # pass 24 (2026-11-04) produced `exact Nat.zero_add n`, sorry 1 -> 0,
        # error_count 0, and this branch printed "reports 0 error(s) ... truly
        # broken -> REVERT" (#1453). Same class as DEMO 62 / conway_lean L2892,
        # where p4_final_verify already dropped level_1_build from its path.
        #
        # Empty output (a build that died producing nothing) lands here too, and
        # is likewise a non-verdict rather than evidence of breakage.
        print(
            "  RE-VERIFY UNKNOWN (#1453): fresh independent build reports 0 "
            "compile error(s) but level_1_build is False — that is the "
            "manifest/cache incoherence that triggered this re-verify, not a "
            "verdict. Neither preserve nor revert on an absent verdict."
        )
        return _ReverifyUnknown("level_1_build_incoherent_zero_errors", None)
    print(
        "  RE-VERIFY PASSED: fresh independent build confirms the on-disk "
        "content compiles clean -> the false-negative verify is confirmed, "
        "snapshot is genuinely build-passing -> PRESERVE (#6790 hardening)."
    )
    return True


# #18432 EOF-marker sentinels. The two sides get DISTINCT sentinels so
# difflib can never merge them into a shared context line: when both sides
# lack the final newline, git requires TWO bare markers (one qualifying the
# deleted line, one the added line) — a merged context marker qualifies only
# one of them and corrupts the replay. Both normalize to the canonical
# diff(1)/git-apply marker at emission.
_NOEOL_CANONICAL = "\\ No newline at end of file\n"
_NOEOL_SENTINEL_A = "\\1 No newline at end of file\n"
_NOEOL_SENTINEL_B = "\\2 No newline at end of file\n"


def _normalized_diff_lines(content: str,
                           sentinel: str = _NOEOL_CANONICAL) -> list:
    """#18432: split into newline-terminated lines, encoding a missing final
    newline as an EOF-marker sentinel line — so the emitted patch replays
    faithfully on files without a trailing newline (difflib alone would glue
    the last line to the next hunk entry and corrupt the replay).
    """
    lines = content.splitlines(keepends=True)
    if lines and not lines[-1].endswith("\n"):
        lines[-1] += "\n"
        lines.append(sentinel)
    return lines


def _decode_diff_lines(lines: list) -> str:
    """Inverse of ``_normalized_diff_lines`` (fidelity check)."""
    if lines and lines[-1].startswith(
            ("\\ No newline", "\\1 No newline", "\\2 No newline")):
        lines = lines[:-1]
        if lines:
            lines = lines[:-1] + [lines[-1].rstrip("\n")]
    return "".join(lines)


def _write_verified_archive(path: Path, text: str) -> Optional[Path]:
    """#18432: collision-safe, verified archive write.

    Exclusive create (``"x"``) — an existing archive is NEVER overwritten; a
    name collision bumps a ``-N`` suffix. Read-back comparison verifies the
    bytes landed. Returns the actual path, or ``None`` if the venue cannot
    produce a verified archive.
    """
    for i in range(50):
        cand = path if i == 0 else path.with_name(f"{path.stem}-{i}{path.suffix}")
        try:
            with cand.open("x", encoding="utf-8") as f:
                f.write(text)
        except FileExistsError:
            # #21331: on Linux, open(<existing directory>, "x") raises
            # FileExistsError (EEXIST on O_CREAT|O_EXCL) where Windows raises
            # PermissionError. A directory squatting the archive name is a
            # sabotaged VENUE, not an archive collision: declare it unusable
            # instead of bumping the suffix (which silently archives beside
            # the blocker and diverges from Windows semantics).
            if cand.is_dir():
                print(f"  WARNING: archive venue unusable at {cand} "
                      f"(existing directory) (#18432/#21331).")
                return None
            continue
        except OSError as _e:
            print(f"  WARNING: archive venue unusable at {cand} ({_e}) (#18432).")
            return None
        try:
            if cand.read_text(encoding="utf-8") == text:
                return cand
        except OSError:
            pass
        print(f"  WARNING: archive read-back mismatch at {cand} (#18432).")
        return None
    return None


def _write_unknown_scaffold_patch(trace, filepath: str, original_content: str,
                                  patch_name: str, reason: str,
                                  timeout_s=None) -> Optional[str]:
    """#18432: archive the UNVERIFIED candidate as a unified patch — VERIFIED,
    never overwriting — while it is still on disk (i.e. BEFORE any restore).

    Venues in order: beside the trace/results (TraceLogger output dir, next
    to the ``<trace_name>_result.json`` written by run_prover_bg), then
    beside the target .lean file. Returns the verified archive path, or
    ``None`` when archiving is impossible — the caller must then KEEP the
    candidate on disk (explicit UNKNOWN / non-success) instead of restoring
    over the only copy.
    """
    try:
        candidate_content = Path(filepath).read_text(encoding="utf-8")
        diff_lines = difflib.unified_diff(
            _normalized_diff_lines(original_content, _NOEOL_SENTINEL_A),
            _normalized_diff_lines(candidate_content, _NOEOL_SENTINEL_B),
            fromfile=f"{Path(filepath).name} (original)",
            tofile=f"{Path(filepath).name} (candidate, UNVERIFIED)",
        )
        # Sentinels must be emitted as the canonical BARE marker (git/patch
        # convention: a marker line starts with '\' at column 0 and
        # qualifies the immediately preceding line). Distinct per-side
        # sentinels guarantee a '-'/'+ pair (never a merged context line)
        # when both sides lack the final newline.
        patch_text = "".join(
            _NOEOL_CANONICAL
            if ln[1:].startswith(("\\1 No newline", "\\2 No newline"))
            else ln
            for ln in diff_lines
        )
        header = (
            f"# final-verify UNKNOWN ({reason}, timeout_s={timeout_s}) — #18432\n"
            f"# The fresh wall-clock-bounded build produced NO compile verdict.\n"
            f"# The candidate below was neither confirmed-clean nor proven-broken.\n"
            f"# Re-verify offline (raise LEAN_LAKE_BUILD_TIMEOUT_S if needed)\n"
            f"# before re-applying anything.\n"
            f"# Exact contents for lossless recovery (base64, utf-8):\n"
            f"# exact_original_b64={base64.b64encode(original_content.encode('utf-8')).decode('ascii')}\n"
            f"# exact_candidate_b64={base64.b64encode(candidate_content.encode('utf-8')).decode('ascii')}\n"
        )
        body = header + patch_text
    except Exception as _e:
        print(f"  WARNING: scaffold patch could not be built ({_e}) (#18432).")
        return None
    venues = [
        Path(trace.output_dir) / patch_name,
        Path(filepath).parent / f"{Path(filepath).name}.reverify_unknown.patch",
    ]
    for venue in venues:
        written = _write_verified_archive(venue, body)
        if written is not None:
            return str(written)
        print(f"  WARNING: scaffold archive failed at {venue} — trying next "
              f"venue (#18432).")
    print("  WARNING: NO verified archive possible — the UNVERIFIED candidate "
          "must stay on disk; restoration will be SKIPPED (#18432).")
    return None


def _trace_verdict_safe(trace, message: str) -> None:
    """#17433 pattern (guard verdict as trace event), hardened by #18432: a
    broken trace backend must never lose the on-disk artefact nor block the
    restore — the verdict degrades to stdout only."""
    try:
        trace.log("guard-reverify", "verdict", message)
    except Exception as _e:
        print(f"  WARNING: trace.log failed ({_e}) — verdict kept on stdout only.")


def _archive_and_restore_unknown(trace, filepath: str, original_content: str,
                                 patch_name: str,
                                 timeout_s, reason: str = "wall_clock_timeout") -> dict:
    """#18432 shared UNKNOWN core: verified-archive the candidate, THEN
    restore the original — never restore without a verified archive.

    Returns ``{"patch": str|None, "restored": bool}``. ``restored=False``
    means archiving was impossible: the candidate is KEPT on disk (the run
    stays explicit UNKNOWN / non-success — see the consumers) so no restore
    ever destroys the only copy of the work.
    """
    patch = _write_unknown_scaffold_patch(
        trace, filepath, original_content, patch_name,
        reason=reason, timeout_s=timeout_s)
    restored = patch is not None
    if restored:
        Path(filepath).write_text(original_content, encoding="utf-8")
    return {"patch": patch, "restored": restored}


def _unknown_outcome_message(patch, restored, timeout_s,
                             reason: str = "wall_clock_timeout",
                             detail=None) -> str:
    """#18432: the citable UNKNOWN verdict (stdout + trace event).

    ``reason`` is carried through from the tri-state: a second route reaches
    UNKNOWN without any timeout (#1453), and a message that hard-wires
    ``wall_clock_timeout`` would misreport it.

    #35514: for ``organ_refused``, ``detail`` carries the organ's admission
    reason (``organ_refused_reason``) so the next table does not lose the
    cause; when it was not captured, the message says so explicitly instead
    of silently dropping it.
    """
    if reason == "organ_refused":
        suffix = (f"Original restored; candidate archived as scaffold patch: {patch}"
                  if restored else "NO verified archive possible — RESTORE SKIPPED; "
                  "the UNVERIFIED candidate stays on disk; success cannot fire.")
        if detail:
            return (f"FINAL VERIFY ORGAN_REFUSED: no build was run. "
                    f"Admission refused by the organ: {detail}. {suffix}")
        return (f"FINAL VERIFY ORGAN_REFUSED: no build was run. "
                f"Admission reason not captured. {suffix}")
    if reason == "wall_clock_timeout":
        what = f"wall_clock_timeout, timeout_s={timeout_s}"
    else:
        what = f"{reason}, timeout_s={timeout_s}"
    if restored:
        return (
            f"FINAL VERIFY UNKNOWN ({what}): no compile verdict exists "
            f"(#18432/#1453). Original restored; candidate archived as "
            f"scaffold patch: {patch}"
        )
    return (
        f"FINAL VERIFY UNKNOWN ({what}): no compile verdict exists "
        f"(#18432/#1453). NO verified archive possible — RESTORE SKIPPED, the "
        f"UNVERIFIED candidate stays on disk; success cannot fire for this run."
    )


def _apply_refusal_leg(trace, filepath: str, original_content: str,
                       patch_name: str, reason: str,
                       pending_regression: bool,
                       timeout_s=None, detail=None) -> dict:
    """#1453 iteration-2 write-guard, applied to a REFUSED final verify.

    ``_archive_and_restore_unknown`` restores the original only when the
    scaffold patch could be written (#18432 keeps the candidate on disk
    otherwise, so the only copy of the work is never destroyed). That is the
    right contract for a candidate that may hold real progress -- but a
    REGRESSED, unproven candidate (more ``sorry`` than at the start, nothing
    proved) carries no work worth saving: on main the iteration-2 guard
    discarded it unconditionally, so a refusal must not leave it on disk
    either (the L2551 4->8 case). The original is therefore restored whatever
    the archive outcome, and the run is reported ``regressed``.
    """
    out = _archive_and_restore_unknown(
        trace, filepath, original_content, patch_name, timeout_s, reason=reason)
    restored = bool(out["restored"])
    regressed = False
    if pending_regression:
        if not restored:
            Path(filepath).write_text(original_content, encoding="utf-8")
            restored = True
        regressed = True
    msg = _unknown_outcome_message(out["patch"], restored, timeout_s,
                                   reason=reason, detail=detail)
    print(f"  {msg}")
    _trace_verdict_safe(trace, msg)
    return {"patch": out["patch"], "restored": restored, "regressed": regressed,
            "message": msg}


def _consume_reverify_tri_state(filepath: str, tactic_tools, trace,
                                original_content: str,
                                original_sorry_count: int,
                                demo_name: str, provider: str,
                                final_sorry: int,
                                structural_progress: bool) -> dict:
    """#18432 : consommateur multi-agent du triage a trois etats de la
    verification finale.

    Coquille d'orchestration : elle lance la re-verification fraiche
    (_reverify_compiles_clean), archive et restaure sur la jambe INCONNU,
    restaure l'original sur la jambe REVERT, et imprime. Le CLASSEMENT de
    l'etat en jambe (comparaison EXPLICITE, jamais par verite
    conditionnelle : ``is True`` / ``isinstance``) et le VERDICT de chaque
    jambe sont dans prover_gates (decide_reverify_leg,
    reverify_leg_verdict) : ``final_build_ok`` (Vrai seulement sur la jambe
    de preservation — la porte de succes de l'appelant ne peut donc jamais
    s'allumer autrement), ``unknown``, ``patch``, ``restored``, et le
    ``final_sorry`` / ``structural_progress`` recalees sur les jambes
    non preservees.
    """
    _rv_state = _reverify_compiles_clean(filepath, tactic_tools)
    _leg = decide_reverify_leg(_rv_state)
    if _leg == REVERIFY_LEG_PRESERVE:
        # Fresh build confirms the snapshot compiles -> preserve.
        return reverify_leg_verdict(
            _leg, final_sorry=final_sorry,
            original_sorry_count=original_sorry_count,
            structural_progress=structural_progress)
    if _leg == REVERIFY_LEG_UNKNOWN:
        out = _archive_and_restore_unknown(
            trace, filepath, original_content,
            f"multi_{demo_name}_{provider}_reverify_unknown.patch",
            _rv_state.timeout_s, reason=_rv_state.reason)
        _msg = _unknown_outcome_message(out["patch"], out["restored"],
                                        _rv_state.timeout_s,
                                        reason=_rv_state.reason,
                                        detail=_rv_state.detail)
        print(f"  {_msg}")
        _trace_verdict_safe(trace, _msg)
        tactic_tools._best_content = None
        tactic_tools._best_sorry_count = original_sorry_count
        return reverify_leg_verdict(
            _leg, final_sorry=final_sorry,
            original_sorry_count=original_sorry_count,
            structural_progress=structural_progress,
            patch=out["patch"], restored=out["restored"])
    # Fresh build FAILED (real errors, or a crash — fail closed) -> revert,
    # same recovery as the genuine-build-failure branch (#6790 unchanged).
    print(
        "  REVERTING to original — independent fresh re-verify "
        "failed, snapshot is truly broken (#6790 hardening)."
    )
    Path(filepath).write_text(original_content, encoding="utf-8")
    tactic_tools._best_content = None
    tactic_tools._best_sorry_count = original_sorry_count
    return reverify_leg_verdict(
        _leg, final_sorry=final_sorry,
        original_sorry_count=original_sorry_count,
        structural_progress=structural_progress)


def _consume_autonomous_final_unknown(trace, filepath: str,
                                      original_file_content: str,
                                      original_sorry_count: int,
                                      demo_name: str, provider: str,
                                      timeout_s, reason="wall_clock_timeout",
                                      detail=None) -> dict:
    """#18432: autonomous final-verify UNKNOWN leg — same archive-then-restore
    contract as ``_consume_reverify_tri_state`` (verified archive first;
    restore skipped, candidate kept, if archiving is impossible).
    Returns ``{"patch", "restored", "final_sorry"}``.
    """
    out = _archive_and_restore_unknown(
        trace, filepath, original_file_content,
        f"auto_{demo_name}_{provider}_reverify_unknown.patch", timeout_s, reason=reason)
    _msg = _unknown_outcome_message(out["patch"], out["restored"], timeout_s,
                                    reason=reason, detail=detail)
    print(f"  {_msg}", flush=True)
    _trace_verdict_safe(trace, _msg)
    return {"patch": out["patch"], "restored": out["restored"],
            "final_sorry": original_sorry_count}


_FINAL_VERIFY_WAIT_CAP_S = 600.0


def _organ_refusal_retryable(reason: str | None) -> bool:
    """#35514 point 3 (arbitrage ai-01 29/12) : faut-il attendre et
    re-essayer apres un refus d'admission de l'organe ?

    Seuls les refus d'attente (file pleine, plafond/cap machine-wide,
    budget momentane) se re-essaient. Une epingle de backend ou une
    telemetrie indisponible ne changera pas en attendant : retour
    immediat. Les raisons citées sont celles de ``scripts/lean/lean_exec.py``
    (``cap machine-wide``, ``budget insuffisant``, ``telemetrie
    indisponible``, ``population non mesurable``, epingle du backend).
    """
    texte = (reason or "").lower()
    if any(marqueur in texte for marqueur in (
            "telemetrie", "telemetry", "non mesurable",
            "epingle", "backend", "introuvable")):
        return False
    return True


def _compile_final_verify(tactic_tools, *, deadline_s: float | None = None,
                          premier: dict | None = None,
                          sleep=time.sleep, monotonic=time.monotonic) -> dict:
    """Final verify avec attente bornee sur refus d'admission (#35514 pt 3).

    Premier compile (``premier`` si deja obtenu, par la validation de l'etat
    meilleur) ; si l'organe refuse pour un motif retirable, re-essais
    pendant ``min(600, deadline_s)`` secondes. Un refus non retirable ou
    un verdict quelconque est rendu immediatement. Rend le dernier
    verdict JSON parse. Les re-essais re-soumettent l'admission : le
    plomberage ``--wait`` de l'organe vit dans lean_server, hors du
    perimetre prover, et la file se vide entre deux soumissions.
    """
    result = premier if premier is not None else json.loads(tactic_tools.compile())
    if not result.get("organ_refused") \
            or not _organ_refusal_retryable(result.get("organ_refused_reason")):
        return result
    borne = _FINAL_VERIFY_WAIT_CAP_S if deadline_s is None \
        else max(0.0, min(_FINAL_VERIFY_WAIT_CAP_S, deadline_s))
    debut = monotonic()
    while borne - (monotonic() - debut) > 0:
        sleep(min(30.0, borne - (monotonic() - debut)))
        result = json.loads(tactic_tools.compile())
        if not result.get("organ_refused") \
                or not _organ_refusal_retryable(result.get("organ_refused_reason")):
            break
    return result


class MultiAgentSorryProver:
    """Multi-agent sorry replacement using WorkflowBuilder graph.

    4 specialized agents with shared state and conditional routing:
    SearchAgent -> TacticAgent -> VerifyExecutor -> CriticAgent
    with CriticAgent routing back to any agent based on error analysis.
    """

    def __init__(self, trace: TraceLogger, provider: str = "openrouter",
                 local_provider: str = "local",
                 director_provider: Optional[str] = None,
                 coordinator_provider: Optional[str] = None,
                 tactic_provider: Optional[str] = None,
                 search_provider: Optional[str] = None,
                 critic_provider: Optional[str] = None,
                 diagnosis_provider: Optional[str] = None):
        self.trace = trace
        self.provider = provider
        self.local_provider = local_provider
        self.director_provider = director_provider
        # #1289: CoordinatorAgent needs a fast, capable model for tool-use
        # orchestration. GLM-5.1 (zai) times out on complex Lean contexts.
        # Default to "openrouter" (GPT-5.5 via OPENAI_CHAT_MODEL_ID) which
        # handles Coordinator tasks in <2min vs 12+ min with GLM-5.1.
        self.coordinator_provider = coordinator_provider or "openrouter"
        # #1289 (TacticAgent): Same root cause — GLM-5.1 (zai) times out at
        # 1680s on complex Lean tactic generation (Lattice contexts).
        # BG DEMO 30 forensic showed Coordinator (60s) + Director (8s) fine,
        # but TacticAgent z.ai hung for 1680s. Default to "openrouter" so
        # GPT-5.5 handles tactic generation in ~60-120s instead.
        self.tactic_provider = tactic_provider or "openrouter"
        # #7477 P6: the GLM-5.2 workhorse upgrade (per #1289 follow-up) was
        # intended for the fast-class workhorse agents (Search/Critic/
        # Diagnosis) but the historical ``provider=`` default of the
        # underlying ``create_*_agent`` factories routed them to ``local``
        # or ``openrouter``. P6 fuller fix reads the ``p6_routing`` map to
        # resolve them. Callers can still override via ``search_provider`` /
        # ``critic_provider`` / ``diagnosis_provider``. Non-P6 scope
        # (reasoning-class Tactic/Coordinator/Director) is owner-locked
        # by #1289 and explicitly NOT touched here.
        self.search_provider = _validate_provider_override(
            "SearchAgent", search_provider)
        self.critic_provider = _validate_provider_override(
            "CriticAgent", critic_provider)
        self.diagnosis_provider = _validate_provider_override(
            "DiagnosisAgent", diagnosis_provider)

    async def prove_sorry(self, demo: dict, max_iterations: int = 10,
                          workflow_timeout_s: Optional[int] = None,
                          use_diagnosis_agent: bool = False,
                          concurrent_search_count: int = 0) -> dict:
        # Enable MS Agent Framework OTel + JSONL exporter so every agent run,
        # tool call, and LLM completion lands in baselines/traces/<name>.spans.jsonl
        # alongside the higher-level TraceLogger entries.
        otel_session = f"multi_{demo['name']}_{self.provider}_{int(time.time())}"
        otel_path = enable_prover_otel(otel_session)
        print(f"  [OTEL] spans -> {otel_path}")

        filepath = demo["file"]
        sorry_line = demo["line"]

        # Read original content
        original_content = Path(filepath).read_text(encoding="utf-8")
        original_sorry_count = count_real_sorries(original_content)

        # Auto-detect actual sorry line — exclude lines where "sorry" appears
        # only inside comments. A line is "sorry inside comment" when:
        #   - it starts with `--` (line comment), OR
        #   - the `--` token appears BEFORE the first occurrence of `sorry`.
        # Real sorry tactics are bare tokens, possibly followed by a trailing
        # `-- comment`.
        def _is_real_sorry(line: str) -> bool:
            idx = line.find("sorry")
            if idx < 0:
                return False
            comment_idx = line.find("--")
            return comment_idx < 0 or comment_idx > idx

        actual_sorry_lines = [
            i + 1 for i, line in enumerate(original_content.split("\n"))
            if _is_real_sorry(line)
        ]
        if actual_sorry_lines and sorry_line not in actual_sorry_lines:
            sorry_line = min(actual_sorry_lines, key=lambda l: abs(l - sorry_line))
            print(f"  [AutoFix] Configured line {demo['line']} has no sorry. "
                  f"Using closest sorry at line {sorry_line}")

        # F6 (2026-05-15): already-solved fast-path. If the file has no real
        # sorry token at all, the target is already proven — yield immediately
        # instead of looping agents and running a ~300s compile. Mirrors the
        # F5 intractable fast-path. Forensic finding from the DEMO 9 run
        # (Voting.lean L355, sorry already 0): the prover burned a full agent
        # loop + compile on a no-op target.
        if not actual_sorry_lines:
            print(f"\n{'='*70}")
            print(f"ALREADY SOLVED: {demo['name']} — no real sorry in {filepath}")
            print(f"{'='*70}")
            self.trace.log(
                agent="ProverSetup", role="already_solved",
                content=f"{filepath} has 0 real sorry tokens — target already "
                        f"proven, yielding without agent loop or compile",
            )
            return {
                "success": True,
                "proof": None,
                "iterations": 0,
                "attempts": 0,
                "total_s": 0.0,
                "config": f"multi-{self.provider}",
                "sorry_evolution": f"{original_sorry_count} -> {original_sorry_count}",
                "best_sorry": original_sorry_count,
                "already_solved": True,
            }

        # Refuse honest/unprovable sorrys BEFORE spinning up agents.
        refusal = _refuse_honest_sorry(filepath, sorry_line, demo["name"])
        if refusal is not None:
            return refusal

        # P5 (#1453): pre-screen documented-INTRACTABLE targets BEFORE spinning
        # up agents. A KB match skips immediately instead of looping to the cap.
        intractable = _refuse_intractable(filepath, sorry_line, demo["name"])
        if intractable is not None:
            return intractable

        # FX-6b (#1453): refuse in-statement sorrys BEFORE spinning up agents
        # — a specification hole cannot be proved, only mutated.
        in_stmt = _refuse_in_statement_sorry(filepath, sorry_line, demo["name"])
        if in_stmt is not None:
            return in_stmt

        # #12658: refuse a sorry that IS the body of a definition-genre
        # declaration — filling a def body is a design act, not a proof.
        # Pure string scan: fires before the FX-5 probe compile below.
        def_body = _refuse_def_body_sorry(filepath, sorry_line, demo["name"])
        if def_body is not None:
            return def_body

        # FX-5 (#1453): refuse a sorry whose goal is the trivial Prop `True`
        # — a degenerate/placeholder goal the TacticAgent loops on ("task
        # already complete"). One-probe detection, zero false positives.
        true_goal = _refuse_true_placeholder_goal(filepath, sorry_line, demo["name"])
        if true_goal is not None:
            return true_goal

        print(f"\n{'='*70}")
        print(f"MULTI-AGENT PROVER: {demo['name']}")
        print(f"File: {filepath}:{sorry_line}")
        print(f"Original sorry count: {original_sorry_count}")
        print(f"{'='*70}")

        # Extract sorry context
        ctx_data = extract_sorry_block(filepath, sorry_line)
        # Allow DEMO config to override goal (bypass unreliable GoalExtract)
        if demo.get("goal"):
            goal_state = demo["goal"]
            print(f"  Goal OVERRIDE from config: {goal_state[:100]}")
        else:
            goal_state = get_goal_state(filepath, sorry_line)

        sorry_ctx = SorryContext(
            filepath=filepath,
            sorry_line=sorry_line,
            goal_state=goal_state,
            context_before=ctx_data.get("context_before", ""),
            context_after=ctx_data.get("context_after", ""),
            indentation=ctx_data.get("indentation", 0),
            indent_str=ctx_data.get("indent_str", ""),
            full_file=ctx_data.get("full_file", original_content),
        )

        # Create shared proof state
        state = ProofState(
            theorem_statement=demo.get("theorem", demo["name"]),
            theorem_name=demo.get("theorem_name", demo["name"]),
            imports=demo.get("imports"),
            current_goal=goal_state or "",
            max_iterations=max_iterations,
        )

        # Feature 1: Auto-load sibling .lean files at session start.
        # Agents reference files by short name (e.g. "Lemmas.lean"), never by path.
        target_path = Path(filepath).resolve()
        state.target_filepath = str(target_path)
        state.target_filename = target_path.name
        state.remaining_iterations = max_iterations
        parent_dir = target_path.parent
        for sibling in sorted(parent_dir.glob("*.lean")):
            short_name = sibling.name
            try:
                content = sibling.read_text(encoding="utf-8")
                state.loaded_files[short_name] = content
            except OSError:
                pass
        loaded_names = list(state.loaded_files.keys())
        if loaded_names:
            print(f"  [Feature1] Loaded {len(loaded_names)} sibling files: {', '.join(loaded_names)}")

        # Shared KB instance so SearchAgent reads what VerifyExecutor wrote
        # in the same session (otherwise each side instantiates its own and
        # only sees prior-session entries via the JSON file).
        kb = ProofKnowledgeBase()

        # Create per-agent tools
        search_tools = SearchTools(state, filepath, self.trace, kb=kb)
        tactic_tools = TacticTools(state, filepath, sorry_ctx,
                                   demo.get("imports", ""), self.trace)
        tactic_tools._original_sorry_count = original_sorry_count
        critic_tools = CriticTools(state, self.trace)
        coordinator_tools = CoordinatorTools(state, filepath, self.trace)

        # Create 4 specialized agents (with KB context from goal)
        search_agent = create_search_agent(
            search_tools, provider=self.search_provider, goal=goal_state or "")
        tactic_agent = create_tactic_agent(
            tactic_tools, provider=self.tactic_provider, goal=goal_state or "")
        critic_agent = create_critic_agent(critic_tools, provider=self.critic_provider)
        coordinator_agent = create_coordinator_agent(coordinator_tools, provider=self.coordinator_provider)

        # B.7: Create additional SearchAgents for concurrent lemma discovery.
        # Each gets its own SearchTools (independent Mathlib search) but shares
        # the same ProofState so discoveries are visible to all agents.
        extra_search_agents = []
        if concurrent_search_count > 0:
            for i in range(concurrent_search_count):
                extra_tools = SearchTools(state, filepath, self.trace, kb=kb)
                extra_agent = create_search_agent(
                    extra_tools, provider=self.search_provider,
                    goal=goal_state or "",
                    name=f"SearchAgent_{i+2}")
                extra_search_agents.append(extra_agent)
            print(f"  [B.7] {concurrent_search_count} concurrent SearchAgents created")

        # Create optional DirectorAgent (external LLM for strategic guidance)
        director_agent = None
        if self.director_provider:
            try:
                director_agent = create_director_agent(provider=self.director_provider,
                                                        target_file=filepath)
                state._has_director = True  # F12: signal to workflow force-invocation
                print(f"  [DIRECTOR] enabled provider={self.director_provider}")
            except Exception as e:
                print(f"  [DIRECTOR] FAILED to create: {e}")
                director_agent = None

        # F9 (2026-05-17): if no Director is wired, pre-mark the state as
        # "consulted" so the intractable gate degrades gracefully. Without
        # this, sessions launched without --director-provider would loop
        # forever because mark_sorry_intractable would always be refused.
        # The gate only enforces consultation when a Director actually
        # exists to consult.
        if director_agent is None:
            # P4 (#1453): the blanket auto-bypass below satisfies the F9 gate
            # but leaves the abandon decision to the (z.ai) agents — which, on a
            # documented-intractable target, never call mark_sorry_intractable
            # and loop to the iteration cap (forensic: 9/13 director-less runs,
            # ~8.2h wasted). The top-of-function pre-screen already returns early
            # on an exact KB line match; this is the defense-in-depth fallback
            # for the director-less path (catches file-only KB entries and line
            # drift) — apply the SAME KB skip rather than relying on agent
            # self-abandonment. Non-KB targets keep the graceful degradation.
            kb_skip = _refuse_intractable(filepath, sorry_line, demo["name"])
            if kb_skip is not None:
                return kb_skip
            state.director_consulted = True
            print("  [DIRECTOR] not wired - F9 gate auto-bypassed")

        # Feature 3: optional DiagnosisAgent (LLM-powered qualitative
        # verification replacing mechanical VerifyExecutor).
        diagnosis_agent = None
        if use_diagnosis_agent:
            try:
                diagnosis_tools = DiagnosisTools(state, filepath, self.trace)
                diagnosis_agent = create_diagnosis_agent(
                    diagnosis_tools, provider=self.diagnosis_provider)
                print(f"  [DIAGNOSIS] enabled provider={self.diagnosis_provider}")
            except Exception as e:
                print(f"  [DIAGNOSIS] FAILED to create: {e}")
                diagnosis_agent = None

        # Build workflow graph (kb shared with SearchTools)
        workflow_builder = ProofWorkflowBuilder(
            search_agent, tactic_agent, critic_agent, coordinator_agent,
            sorry_ctx, demo.get("imports", ""), self.trace, state=state, kb=kb,
            director_agent=director_agent,
            diagnosis_agent=diagnosis_agent,
            concurrent_search_count=concurrent_search_count,
            extra_search_agents=extra_search_agents if extra_search_agents else None,
            tactic_tools=tactic_tools,
        )
        workflow = workflow_builder.build()

        # Build initial context message
        context_msg = self._build_context_message(demo, ctx_data, goal_state,
                                                   original_sorry_count, sorry_line)

        # F4 (2026-05-11): KB warm-start. Surface up to 5 prior successful
        # proofs whose goal signature overlaps the current goal so the
        # CoordinatorAgent can incorporate them into the attack plan instead
        # of re-deriving familiar shapes from scratch.
        if goal_state:
            try:
                similar = kb.search_similar(goal_state, max_results=5)
                if similar:
                    lines = ["\nPREUVES SIMILAIRES (KB warm-start, "
                             f"{len(similar)} resultats):"]
                    for hit in similar:
                        rel = hit.get("relevance", 0.0)
                        tac = (hit.get("tactic") or "")[:160].replace("\n", " ")
                        f = hit.get("file", "")
                        lines.append(f"  - [{rel:.2f}] {f} -> {tac}")
                    context_msg = context_msg + "\n" + "\n".join(lines)
                    self.trace.log(
                        agent="ProverSetup", role="kb_warm_start",
                        content=f"injected {len(similar)} similar entries "
                                f"(kb_size={kb.size})",
                    )
            except Exception as e:
                self.trace.log(
                    agent="ProverSetup", role="kb_warm_start_error",
                    content=f"warm-start lookup failed: {e}",
                )

        initial_msg = ProofMessage(
            content=context_msg,
            sorry_count=original_sorry_count,
            max_iterations=max_iterations,
            next_agent="coordinator",  # B.3: coordinator sets attack plan first
        )

        # Run workflow with a wall-clock timeout — caps the total session at
        # `max_iterations * 90s` (per-agent timeout) by default, but caller
        # can override.
        import asyncio as _asyncio
        if workflow_timeout_s is None:
            # User mandate 2026-06-21: hard single-sorry nuts (e.g. the
            # Bondareva cone-closed lemma) were STARVED by the old 600s/sorry
            # cap. On demo-55 the agents spent ~90s planning + ~240s on the
            # Director consult, so the FIRST Lean compile only landed at ~615s
            # — past the 600s cap. The session timed out with 0 actual
            # iterations and lost its traces. Long sessions are needed,
            # especially on hard nuts. Crons fire at >= 1h, so a 45-min ceiling
            # leaves comfortable margin for one BG run per cron tick.
            PER_UNIT_S = 2700   # ~45 min (was 600) — room for planning + Director + several compile loops
            CEILING_S = 2700    # hard cap, safe under the >=1h cron cadence
            iteration_cap = max_iterations * PER_UNIT_S
            # P2 (#1453 forensic): per-sorry wall-clock cap still scales with
            # problem size; the CEILING keeps any single BG run under the cron.
            sorry_cap = max(original_sorry_count * PER_UNIT_S, PER_UNIT_S)
            workflow_timeout_s = min(iteration_cap, sorry_cap, CEILING_S)
        # Surface the (build-credited) budget to the agents' time tool so they
        # pace to the real ceiling instead of the 1800s default.
        try:
            state.max_session_seconds = float(workflow_timeout_s)
        except Exception:
            pass
        session_start = time.time()
        self.trace.start_session_span(demo["name"], "multi")
        proof_found = False
        # #5869: provider-outage circuit-breaker verdict, surfaced from the
        # final ProofMessage so the result dict (and *_result.json) can tell
        # "provider was down" apart from "no tactical progress".
        provider_outage = False
        provider_failures = 0
        # P3 (#7477 forensic): default so the result dict is always defined
        # even if the verify block raises before the decomposition-regression
        # check runs.
        decomposition_regression = False
        try:
            # Build-credited wall-clock supervisor (user mandate 2026-06-21:
            # "mettre en pause le timer de mesure pendant les builds"). A single
            # `asyncio.wait_for` would count `lake build` time against the cap,
            # starving the reasoning the agents need on hard nuts. Instead we
            # poll: the effective deadline EXTENDS by the seconds spent compiling
            # since this session started, so `workflow_timeout_s` measures
            # reasoning time, not compile time. Caching (content-hash + olean
            # incremental `-R`) keeps the credited build time small; the credit
            # covers the irreducible compiles that remain.
            # Resolve the SAME LeanVerifier class the tools build through (the
            # package uses a spec-based loader, not a normal import — see
            # verifier.py), so we read the class-level build accumulator instances
            # actually write to.
            from .verifier import _load_lean_verifier_class
            _LeanVerifier = _load_lean_verifier_class()
            _build_at_start = _LeanVerifier._total_build_seconds
            _POLL_S = 30
            _wf_task = _asyncio.ensure_future(workflow.run(initial_msg))
            result = None
            while True:
                try:
                    result = await _asyncio.wait_for(
                        _asyncio.shield(_wf_task), timeout=_POLL_S,
                    )
                    break  # workflow finished on its own
                except _asyncio.TimeoutError:
                    build_s = _LeanVerifier._total_build_seconds - _build_at_start
                    reasoning_s = (time.time() - session_start) - build_s
                    if reasoning_s > workflow_timeout_s:
                        _wf_task.cancel()
                        try:
                            await _wf_task
                        except (_asyncio.CancelledError, Exception):
                            pass
                        raise _asyncio.TimeoutError
                    # else: still within reasoning budget — keep waiting.

            if hasattr(result, 'output') and result.output:
                final_msg = result.output
            else:
                final_msg = initial_msg

            # T3 (#29828): le champ proof_found du flot d'agents n'entre pas
            # dans le verdict -- il n'est qu'une revendication. La decision
            # vient du verrou de l'organe, reconfronte au fichier livre.
            _agent_flow_claim = bool(getattr(final_msg, 'proof_found', False))
            proof_found, _proof_refusal = _proof_verdict_from_organ(
                _agent_flow_claim, tactic_tools)
            if _proof_refusal:
                self.trace.log(
                    "guard-t3", "verdict",
                    f"{_proof_refusal}: the agent flow claimed a proof but "
                    f"no organ-verified proof survives on the delivered "
                    f"file -- the run stays no_progress",
                )
            provider_outage = getattr(final_msg, 'provider_outage', False)
            provider_failures = getattr(final_msg, 'provider_failures', 0)
        except _asyncio.TimeoutError:
            try:
                _bs = _LeanVerifier._total_build_seconds - _build_at_start
                _credit = f"; {_bs:.0f}s build credited"
            except NameError:
                _credit = ""
            print(f"  Workflow reasoning-budget timeout ({workflow_timeout_s}s "
                  f"reasoning{_credit}) — aborting")
            # P5a-search (#7477 forensic): latch the session-level reasoning
            # wall-clock so _derive_result_kind classifies the run
            # reasoning_budget_exceeded (distinct from no_progress). This is
            # the multi-agent capture site (the autonomous path latches at its
            # WALL-CLOCK CAP branch). Distinct from heartbeat_budget_exceeded
            # (compile-level): here the agent loop burned the whole reasoning
            # budget without converging on an edit.
            state.reasoning_budget_exceeded = True
            proof_found = _deadline_keeps_latched_proof(tactic_tools)
            if proof_found:
                print("  Verified proof was latched before the deadline -- kept (#24469)")
        except Exception as e:
            print(f"  Workflow error: {e}")
        finally:
            # Pick the best snapshot to commit, in this priority order:
            #   1. tactic_tools.best_content       (lowest sorry count seen)
            #   2. tactic_tools._last_build_ok_content (latest build-passing edit)
            #   3. original_content                (untouched fallback)
            # The middle option lets us KEEP partial structural progress: even
            # if final sorry count >= original (e.g., decomposition broke 1
            # sorry into 3 sub-sorries that all compile), we want to commit
            # that work instead of throwing it away. The agent is then free
            # to resume from that partial state in a future run.
            total_s = time.time() - session_start
            final_sorry = count_real_sorries(Path(filepath).read_text(encoding="utf-8"))
            structural_progress = False
            # Default value so the success check after finally always has it,
            # even if an exception is raised mid-block before the verify runs.
            final_build_ok = False
            # #1453 iter-2 write-guard latch: True when a run ENDED with MORE
            # sorries than it started and proved nothing (reverted to entry).
            regressed = False

            best_content = getattr(tactic_tools, "best_content", None)
            best_sorry = getattr(tactic_tools, "best_sorry_count",
                                 original_sorry_count)
            last_ok_content = getattr(tactic_tools, "_last_build_ok_content", None)
            last_ok_sorry = getattr(tactic_tools, "_last_build_ok_sorry_count", None)

            if best_content and best_sorry < final_sorry:
                print(f"  Restoring best ({best_sorry} sorry vs {final_sorry})")
                Path(filepath).write_text(best_content, encoding="utf-8")
                final_sorry = best_sorry

            if (final_sorry >= original_sorry_count and not proof_found):
                if last_ok_content and last_ok_content != original_content:
                    print(
                        f"  Keeping last build-passing snapshot "
                        f"({last_ok_sorry} sorry, decomposition progress preserved)"
                    )
                    Path(filepath).write_text(last_ok_content, encoding="utf-8")
                    final_sorry = last_ok_sorry if last_ok_sorry is not None else final_sorry
                    structural_progress = True

            # Conserver la candidate jusqu'au verdict d'admission de l'organe.
            _pending_regression = is_worsened_unproven(
                final_sorry, original_sorry_count, proof_found)
            # MANDATORY final build verification on the committed file. This
            # catches false positives where the snapshot's build_check was
            # bypassed (build_check=False) or stale-cached. Iter 2 of demo 9
            # promoted a `show ?a ≦ ?b -- PROBE` snapshot to best because the
            # agent passed build_check=False; the snapshot guard in tools.py
            # now prevents that, but this verify is the workflow-level safety
            # net the user requested ("les verifs via build devraient faire
            # partie integrante du workflow du prouveur").
            from .verifier import get_verifier
            _gv = get_verifier()
            if _gv is not None:
                type(_gv).invalidate(filepath)
            try:
                # #35514 point 3 : attendre la file (bornee) sur refus
                # retirable avant de conclure a un refus definitif.
                final_verify = _compile_final_verify(
                    tactic_tools,
                    deadline_s=max(0.0, workflow_timeout_s
                                   - (time.time() - session_start)))
            except Exception as _e:
                final_verify = {"overall": False, "level_1_build": False,
                                "errors": [{"message": f"final-verify crashed: {_e}"}]}

            final_build_ok = bool(final_verify.get("level_1_build", False))
            # #18432: UNKNOWN surface, folded into the returned result JSON.
            reverify_unknown = False
            reverify_patch: Optional[str] = None
            reverify_restore_skipped = False
            # #35514 point 3 : refus persistant apres attente = run non
            # mesure (ni succes, ni echec, ni no_progress).
            unmeasured = False
            unmeasured_reason: Optional[str] = None
            if final_verify.get("organ_refused"):
                # #1453 iteration-2 guard: a REGRESSED, unproven candidate is
                # restored even when the scaffold archive failed -- otherwise
                # the aggravated file stays on disk (L2551 4->8).
                _res = _apply_refusal_leg(
                    self.trace, filepath, original_content,
                    f"multi_{demo['name']}_{self.provider}_reverify_unknown.patch",
                    reason="organ_refused",
                    pending_regression=_pending_regression,
                    timeout_s=None,
                    detail=final_verify.get("organ_refused_reason"))
                tactic_tools._best_content = None
                tactic_tools._best_sorry_count = original_sorry_count
                final_build_ok = False
                final_sorry = original_sorry_count
                structural_progress = False
                reverify_unknown = True
                unmeasured = True
                unmeasured_reason = final_verify.get("organ_refused_reason")
                reverify_patch = _res["patch"]
                reverify_restore_skipped = not _res["restored"]
                regressed = _res["regressed"]
            elif _pending_regression:
                print(f"  REGRESSED: sorry {original_sorry_count} -> {final_sorry}; "
                      "restoring the original (#1453).")
                Path(filepath).write_text(original_content, encoding="utf-8")
                final_sorry = original_sorry_count
                structural_progress = False
                regressed = True
                final_build_ok = False
                tactic_tools._best_content = None
                tactic_tools._best_sorry_count = original_sorry_count
            elif not final_build_ok:
                _errs = final_verify.get("errors", [])[:5]
                if _final_verify_is_false_negative(final_verify):
                    # Bug 1b (#6790): level_1_build=False but 0 compile errors
                    # = false-negative verify (worktree manifest warning / cache
                    # state), on content the tool build_check had passed.
                    # Interim guard hardening (msg-20260716T080013-ltad25): do
                    # NOT trust the false-negative premise alone — re-verify the
                    # EXACT on-disk content with an independent fresh build. If
                    # the fresh build compiles clean, the snapshot is genuinely
                    # build-passing -> PRESERVE (DEMO 62: 5-sub-goal decomposition
                    # preserved). If the fresh build FAILS, the false-negative was
                    # misleading and the snapshot is truly broken -> REVERT.
                    print(
                        f"  FINAL VERIFY INCOHERENT: level_1_build=False but 0 "
                        f"compile errors — false-negative verify (worktree "
                        f"manifest warning / cache state). Running independent "
                        f"fresh re-verify of the exact on-disk content before "
                        f"deciding preserve vs revert (#6790 hardening). Raw "
                        f"verify preview: {final_verify_raw[:400]}"
                    )
                    _rv = _consume_reverify_tri_state(
                        filepath, tactic_tools, self.trace, original_content,
                        original_sorry_count, demo["name"], self.provider,
                        final_sorry=final_sorry,
                        structural_progress=structural_progress,
                    )
                    final_build_ok = _rv["final_build_ok"]
                    final_sorry = _rv["final_sorry"]
                    structural_progress = _rv["structural_progress"]
                    reverify_unknown = _rv["unknown"]
                    reverify_patch = _rv["patch"]
                    # Archive impossible -> the UNVERIFIED candidate stays on
                    # disk (final_build_ok False: still never a success).
                    reverify_restore_skipped = (
                        _rv["unknown"] and not _rv["restored"])
                else:
                    print(
                        f"  FINAL VERIFY FAILED ({len(_errs)} compile errors). "
                        f"Reverting to original to avoid leaving the file broken."
                    )
                    Path(filepath).write_text(original_content, encoding="utf-8")
                    final_sorry = original_sorry_count
                    structural_progress = False
                    # Force-clear best snapshot so callers don't claim spurious progress
                    tactic_tools._best_content = None
                    tactic_tools._best_sorry_count = original_sorry_count
            else:
                # Build passed — but a passing build can still hide an IMPLICIT
                # sorry: when the agent replaces an explicit `sorry` with a search
                # tactic (apply?/exact?/solve_by_elim) that finds nothing, Lean
                # emits a "declaration uses sorry" WARNING (not an error), so the
                # build succeeds while the text no longer contains "sorry" (#1500).
                # compile() already folds that warning into
                # final_verify["sorry_count"] (build-aware: max of text + warning
                # counts); the text-only final_sorry read above misses it. Adopt
                # the build-aware count whenever it is higher so the success gate
                # below cannot fire on a vanished-text / implicit sorry.
                _verify_sorry = final_verify.get("sorry_count")
                if isinstance(_verify_sorry, int) and _verify_sorry > final_sorry:
                    print(
                        f"  Build-aware sorry count {_verify_sorry} > text count "
                        f"{final_sorry}: {_verify_sorry - final_sorry} implicit "
                        f"sorry (apply?/exact?/solve_by_elim). Using build-aware "
                        f"count for the success gate (#1500)."
                    )
                    final_sorry = _verify_sorry
                    structural_progress = False
                    # #1453 iter-3 build-aware write-guard: the iter-2 guard
                    # above compared TEXT counts (2==2), so the kept-snapshot
                    # branch persisted a file whose BUILD-aware count actually
                    # grew (2->3, one implicit sorry via apply?/exact?/
                    # solve_by_elim). structural_progress=False alone does not
                    # revert -- the worsened file stays on disk while the run
                    # is merely marked non-success. Re-check the write-guard
                    # with the build-aware count and revert on a genuine rise.
                    if is_worsened_unproven(
                            final_sorry, original_sorry_count, proof_found):
                        print(
                            f"  REGRESSED (build-aware): text count was "
                            f"{original_sorry_count}, build reveals {_verify_sorry}"
                            f" ({_verify_sorry - original_sorry_count} implicit "
                            f"sorry, no proof). Reverting to the entry state -- "
                            f"the harness never persists a build-aware-worsened "
                            f"file (#1453 iter-3 guard)."
                        )
                        Path(filepath).write_text(original_content, encoding="utf-8")
                        final_sorry = original_sorry_count
                        structural_progress = False
                        tactic_tools._best_content = None
                        tactic_tools._best_sorry_count = original_sorry_count

        # Success now also covers structural progress: file changed but
        # compiles, even if sorry count didn't decrease. Provers.py used to
        # treat that as a failure and restore original, which threw away the
        # decomposition the agent had just done.
        # IMPORTANT: success ALSO requires final_build_ok — a sorry-count drop
        # without a real build is the iter 2 false positive we are guarding
        # against. final_build_ok is set above in the mandatory verify.
        # FX-6 (#1453): the drop-based disjuncts additionally require at least
        # one build-verified tactic. A drop with attempts=0 / proof=null is a
        # statement mutation (vacuous theorem), not a proof — restore the
        # original file so the mutated statement is never persisted.
        # (`final_sorry == 0` was subsumed by the drop disjunct: a run always
        # targets a file with >= 1 sorry, so 0 implies a drop.)
        verified_tactic_count = sum(
            1 for a in state.tactic_history if a.success
        )
        # P3 (#7477 forensic): decomposition-regression guard. A net-sorry-
        # INCREASE decomposition with ZERO build-verified tactics is a
        # regression (runaway sub-sorry spraying), not structural progress.
        # Founder: L2551 grew 4->8, verified_tactic_count==0, yet scored
        # structural_progress:true -- mis-leading forensic ROI. Demote it
        # honestly: a decomposition is structural progress ONLY when at least
        # one tactic was build-verified. Same-count (final==original) stays
        # the FX-8 / statement-mutation guard's territory; a drop is never a
        # regression by this signal. Does NOT revert the committed snapshot
        # (reversion is a separate, riskier decision) -- it classifies,
        # surfacing decomposition_regression for forensic ROI. Verified>0
        # decompositions (legitimate restructuring) are untouched.
        decomposition_regression = is_decomposition_regression(
            final_sorry, original_sorry_count, verified_tactic_count)
        if decomposition_regression:
            print(
                f"  DECOMPOSITION_REGRESSION: sorry {original_sorry_count}"
                f" -> {final_sorry} with 0 verified tactic. Net sorry growth"
                f" unproven -- not structural progress (#7477 P3)."
            )
            structural_progress = False
        # FX-8s (#11421): the equality case of the gap P3 closes. P3 demotes a
        # net INCREASE with vtc=0; the structural_progress=True set at the
        # kept-snapshot branch (:898) for final == original also requires at
        # least one build-verified tactic. Same-count + vtc=0 = the agent
        # churned text without proving anything -- not structure.
        same_count_churn = is_same_count_zero_verified(
            final_sorry, original_sorry_count, verified_tactic_count)
        if same_count_churn:
            print(
                f"  SAME_COUNT_ZERO_VERIFIED: sorry {original_sorry_count}"
                f" == {final_sorry} with 0 verified tactic -- snapshot kept"
                f" without proof, not structural progress (#11421)."
            )
            structural_progress = False
        # #17433: guard baseline = COMMITTED sorry count (pre-stub on the
        # calibration path), not the post-stub session count.
        guard_baseline = _guard_baseline_sorry_count(demo, original_sorry_count)
        # FX-13 (#24581): FX-6's premise -- "a drop nobody proved is a
        # mutated statement" -- does not hold when build-verified STRUCTURAL
        # edits authored the drop and the target declaration is provably the
        # same statement, axiom-clean. Only that case is exempted; every
        # other zero-tactic drop still goes through FX-6 unchanged.
        structural_decision = _structural_proof_verdict(
            tactic_tools, filepath, original_content, sorry_line, demo,
            final_sorry, original_sorry_count, final_build_ok, proof_found,
            verified_tactic_count, trace=self.trace)
        structurally_proved = structural_decision.get("status") == "PROVED"
        stmt_mutation = _stmt_mutation_guard(
            final_sorry, guard_baseline, final_build_ok,
            proof_found, verified_tactic_count,
        ) and not structurally_proved
        if stmt_mutation:
            calib_note = (
                "" if guard_baseline == original_sorry_count
                else f" [calibration #17433: guard baseline=committed "
                     f"{guard_baseline}, session-start(stubbed)="
                     f"{original_sorry_count}]"
            )
            guard_msg = (
                f"STMT_MUTATION_FALSE_SUCCESS: sorry {guard_baseline}"
                f" -> {final_sorry} with 0 verified tactic (proof_found="
                f"{proof_found}). The statement was mutated, nothing was "
                f"proved. Restoring original file.{calib_note}"
            )
            print(f"  {guard_msg}")
            # #17433: spans/transcripts never carried the guard stdout —
            # emit the verdict as a trace event so artefact audits can
            # adjudicate post-hoc without the console log.
            self.trace.log("guard-fx6", "verdict", guard_msg)
            Path(filepath).write_text(original_content, encoding="utf-8")
            final_sorry = original_sorry_count
            structural_progress = False
        success = (
            (proof_found
             or (final_sorry < original_sorry_count
                 and verified_tactic_count > 0)
             or structural_progress
             # FX-13 (#24581): structural proof -- a drop authored by
             # build-verified file edits on a textually pristine,
             # axiom-clean target. ``final_build_ok`` below still applies.
             or structurally_proved)
            and final_build_ok
            and not is_worsened_unproven(final_sorry, original_sorry_count, proof_found)
        )
        # #29828 (T1): the gates above each ask a narrower question than "is
        # this verdict earned". Every theorem that lost a sorry must still be
        # the same theorem -- same statement, same context above it, same
        # elaborated type -- or the verdict is refused; a finding that
        # establishes a fact about the file puts the entry content back.
        integrity = {"status": "NOT_EVALUATED", "reason": None}
        if success:
            integrity = _verdict_integrity_gate(
                filepath, original_content, trace=self.trace)
            if integrity.get("status") != "PROVED":
                success = False
                if integrity.get("restore"):
                    Path(filepath).write_text(original_content, encoding="utf-8")
                    final_sorry = original_sorry_count
                    structural_progress = False
        # T2 (#29828): a PROVED verdict carries its measured axioms. FX-13
        # structural verdicts already do (structurally_proved); every other
        # success that asserts the target proved -- a workflow proof, or a
        # sorry drop authored by build-verified tactics -- is probed now, and
        # a fresh axiom or a transitive ``sorryAx`` turns it into a refusal.
        proved_axioms = _proved_axiom_verdict(
            filepath, original_content, sorry_line, demo,
            proved=bool(success and not structurally_proved and (
                proof_found
                or (final_sorry < original_sorry_count
                    and verified_tactic_count > 0))),
            trace=self.trace,
        )
        if proved_axioms.get("status") == "REFUSED":
            success = False
        self.trace.end_session_span(success, f"{original_sorry_count}->{final_sorry}")

        # Persist outcome to cross-session history (best-effort)
        try:
            outcome = "success" if success else "build_fail"
            recent_attempts = [a for a in state.tactic_history[-5:] if a.tactic]
            for att in recent_attempts:
                attempt_history.record_attempt(
                    _PROVER_DIR, filepath, sorry_line,
                    tactic=att.tactic,
                    outcome="success" if att.success else outcome,
                    error_category=getattr(att, "error", None),
                    error_excerpt=(att.error or "")[:200] if att.error else None,
                    session_id=state.session_id,
                )
        except Exception:
            pass

        print(f"\n{'='*60}")
        print(f"RESULT: {'SUCCESS' if success else 'FAILED'}")
        print(f"  Sorry: {original_sorry_count} -> {final_sorry}")
        print(f"  Total time: {total_s:.1f}s")
        print(f"{'='*60}")

        trace_name = f"multi_{demo['name']}_{self.provider}"
        self.trace.save(trace_name)

        # FX-10 (#1453 forensic): normalize the never-updated best_sorry_count
        # sentinel (999, tools.py:681) -- see the autonomous path for rationale.
        _raw_best = tactic_tools.best_sorry_count
        _best_reported = (_raw_best if _raw_best is not None and _raw_best < 900
                          else min(original_sorry_count, final_sorry))

        return {
            "success": success,
            "proof": state.final_proof,
            # FX-9 (#1453, ai-01 L2536 harvest): the multi-agent workflow loops
            # on the message-level iteration counter (workflow.py) but never
            # copies it onto the shared state's iteration field, so the count
            # reported here was stuck at 0 while the workflow looped (observed
            # ``Iterations: 0/12`` with 13 attempts on the L2536 run). The
            # workflow DOES keep ``remaining_iterations`` in sync per step
            # (workflow.py:1167), so the actual loops run is
            # ``max(0, max_iterations - remaining_iterations)``. ``attempts``
            # below carries the tactic count (>= iterations via CriticAgent
            # routing). The autonomous path keeps its own iteration field (it
            # increments it in its own loop).
            "iterations": max(0, max_iterations - state.remaining_iterations),
            "attempts": len(state.tactic_history),
            "total_s": round(total_s, 1),
            "config": f"multi-{self.provider}",
            "sorry_evolution": f"{original_sorry_count} -> {final_sorry}",
            "best_sorry": _best_reported,
            # P6 (#1453 forensic): surface the structural-progress flag so a
            # build-OK / sorry_delta==0 outcome ("proof restructured", e.g. one
            # sorry decomposed into N compiling sub-sorries) is distinguishable
            # from an actual sorry reduction. Without this, both report
            # success=True and consumers cannot tell them apart.
            "structural_progress": structural_progress,
            # #5869: provider-outage circuit-breaker verdict. True when the
            # workflow terminated because the LLM provider failed
            # PROVIDER_OUTAGE_BREAKER consecutive hops (workflow.py) — the run
            # never got to work, which is NOT `no_progress`.
            # `provider_failures` is the total count of failed provider hops
            # (forensic; each hop already covered its in-hop retries).
            "provider_outage": provider_outage,
            "provider_failures": provider_failures,
            # P2a (#7477 forensic): the Coordinator explicitly abandoned the goal
            # via mark_sorry_intractable (after F9 Director + B2 SearchAgent
            # gates). Surfaced so _derive_result_kind classifies the run as
            # correctly_refused (distinct from no_progress) — the agent did the
            # right thing by refusing, it did not just spin to iteration_cap.
            "intractable": getattr(state, "intractable", False),
            "intractable_reason": getattr(state, "intractable_reason", None),
            # P5a (#7477 forensic): latched in TacticTools.compile() via
            # tools._is_heartbeat_timeout. Surfaced so _derive_result_kind
            # classifies the run heartbeat_budget_exceeded (distinct from
            # no_progress) — the target needs a cheaper tactic / higher
            # maxHeartbeats / decomposition, NOT more iterations.
            "heartbeat_budget_exceeded": getattr(state, "heartbeat_budget_exceeded", False),
            # P3 (#7477 forensic): True when the run was a net-sorry-INCREASE
            # decomposition with zero build-verified tactics (runaway sub-sorry
            # spraying), demoted from structural_progress. Distinct from a
            # legitimate decomposition (verified_tactic_count > 0, real
            # restructuring) so forensic ROI ranks these runs honestly instead
            # of counting an unproven sorry-spray as progress.
            "decomposition_regression": decomposition_regression,
            # #1453 iter-2 write-guard: True when the run ended worsened and
            # unproven (sorry delta>0, no proof_found) and the file was
            # reverted to its entry state. Never persisted as success.
            "regressed": regressed,
            # #18432: final re-verify UNKNOWN — success cannot fire
            # (final_build_ok stayed False). Candidate archived as a scaffold
            # patch (path below); restore_skipped means no verified archive
            # was possible and the UNVERIFIED candidate was kept on disk.
            **({"reverify_unknown": True,
                "reverify_scaffold_patch": reverify_patch,
                **({"reverify_restore_skipped": True}
                   if reverify_restore_skipped else {})}
               if reverify_unknown else {}),
            # #35514 point 3 : final verify refuse apres attente bornee —
            # le run sort du denominateur (derive_result_kind -> unmeasured).
            **({"unmeasured": True, "unmeasured_reason": unmeasured_reason}
               if unmeasured else {}),
            # P5a-search (#7477 forensic): session-level reasoning wall-clock
            # latched either in the multi-agent `except _asyncio.TimeoutError`
            # or the autonomous WALL-CLOCK CAP branch. Surfaced so
            # _derive_result_kind classifies the run reasoning_budget_exceeded
            # (distinct from no_progress). getattr-default keeps legacy traces
            # (field absent) falsy -> no_progress, identical to the heartbeat
            # field's legacy-safe contract.
            "reasoning_budget_exceeded": getattr(state, "reasoning_budget_exceeded", False),
            # C3 (#1453 calibration forensic, 2026-09-19): the freeze-loop
            # escalation hardcap terminated the run — the C617 guard forced
            # FREEZE_LOOP_HARDCAP Coordinator handoffs while tactic_history
            # stayed empty (the model cannot tool-call; plan revisions cannot
            # unstick it). Surfaced so run_prover_bg._derive_result_kind
            # classifies the run freeze_loop (distinct from no_progress) —
            # telling a coordinator to change model/provider, NOT more
            # iterations. Founder case: calibration DEMOS 45/41/52 pass 2,
            # qwen2.5:7b — 6 guard firings, 8/8 iterations, 0 attempts.
            # (Autonomous path: always-False via getattr — the guard lives
            # in the multi-agent workflow only; key kept for shape parity.)
            "freeze_loop": getattr(state, "freeze_loop_terminal", False),
            "freeze_loop_escalations": getattr(state, "freeze_loop_escalations", 0),
            # FX-12 (#6790 pathology 3): count of build-verified *structural*
            # edits (file_replace_lines / file_insert_lines whose build_check
            # passed; since passe 36 (#1453) also a file_replace_sorry whose
            # build check passed and lowered the sorry count). Distinct from
            # ``structural_progress`` (a boolean
            # success-gate decision) and from ``iterations``/``attempts``
            # (tactic-submission turns): a run that aborted after 1 build-
            # verified structural edit reports ``iterations=0 / attempts=0
            # / structural_progress=False`` yet made real progress (e.g. a
            # monolithic sorry decomposed into compiling sub-sorries).
            # Surfacing this count lets forensic ROI distinguish "no progress
            # at all" from "structural progress without a tactic".
            "structural_edits": getattr(tactic_tools, "_structural_edits_verified", 0),
            # FX-13 (#24581): verdict of the structural-proof gate. ``True``
            # only when a zero-tactic sorry drop was accepted because
            # build-verified structural edits left the target declaration
            # textually pristine and free of ``sorryAx`` (the c7 #24581
            # baseline). ``NOT_EVALUATED`` = the preconditions were not met
            # and FX-6 decided alone, as before.
            "structural_proof": structurally_proved,
            "structural_proof_decision": structural_decision,
            # T1 (#29828): what the verdict-integrity gate decided, refusal
            # reason included. NOT_EVALUATED when no gate above it said
            # ``success``: a refusal must be readable without the trace.
            "integrity_verdict": integrity.get("status"),
            "integrity_decision": integrity,
            # T2 (#29828): the axiom probe that now runs on every PROVED
            # verdict. ``axiom_verdict`` is NOT_EVALUATED when the run claimed
            # no proof; ``axioms`` is the measured transitive list otherwise.
            "axiom_verdict": proved_axioms.get("status"),
            "axioms": list(proved_axioms.get("axioms") or []),
            "axiom_decision": proved_axioms,
            # FX-6 (#1453): diagnostic fields for the statement-mutation guard.
            "verified_tactic_count": verified_tactic_count,
            **({"flag": "STMT_MUTATION_FALSE_SUCCESS"} if stmt_mutation else {}),
        }

    def _build_context_message(self, demo: dict, ctx_data: dict,
                                goal_state: Optional[str],
                                sorry_count: int, sorry_line: int) -> str:
        parts = [f"Prouve le sorry a la ligne {sorry_line} du fichier {Path(demo['file']).name}."]

        if demo.get("description"):
            parts.append(f"\nDESCRIPTION:\n{demo['description']}")

        if goal_state:
            parts.append(f"\nBUT LEAN (ligne {sorry_line}):\n```\n{goal_state}\n```")

        if ctx_data.get("context_before"):
            parts.append(f"\nCONTEXTE AVANT:\n```\n{ctx_data['context_before'][-500:]}\n```")
        if ctx_data.get("context_after"):
            parts.append(f"\nCONTEXTE APRES:\n```\n{ctx_data['context_after'][:300]}\n```")

        # Auto-discover proven helpers
        try:
            file_text = Path(demo["file"]).read_text(encoding="utf-8")
            proven_helpers = re.findall(r'^(?:theorem|lemma|def)\s+(\w+)', file_text, re.MULTILINE)
            sorry_lines_set = {i + 1 for i, l in enumerate(file_text.split("\n")) if "sorry" in l}
            clean_helpers = []
            for h in proven_helpers[:30]:
                pattern = re.compile(rf'(?:theorem|lemma|def)\s+{re.escape(h)}\b', re.MULTILINE)
                match = pattern.search(file_text)
                if match:
                    start_line = file_text[:match.start()].count("\n") + 1
                    if start_line not in sorry_lines_set:
                        clean_helpers.append(h)
            if clean_helpers:
                parts.append(f"\nHELPERS PROUVES: {', '.join(clean_helpers[:20])}")
        except Exception:
            pass

        parts.append(f"\nSORRY COUNT INITIAL: {sorry_count}")
        parts.append("OBJECTIF: reduire le sorry count ou prouver completement.")

        # Proof scaffolding: pre-written proof attempt from DEMO config
        if demo.get("proof_scaffolding"):
            scaffold = demo["proof_scaffolding"]
            parts.append(
                f"\nPREUVE ECHAFAUDAGE A ESSAYER EN PRIORITE:\n"
                f"Le code suivant est une tentative de preuve pre-ecrite. "
                f"Essaie de l'utiliser en premier avec submit_tactic(). "
                f"Si elle ne compile pas, utilise les erreurs pour adapter.\n"
                f"```\n{scaffold}\n```"
            )

        # Cross-session memory: surface previously failed tactics
        try:
            history = attempt_history.load_history(
                _PROVER_DIR, demo["file"], sorry_line)
            history_block = attempt_history.format_for_agent(history)
            if history_block:
                parts.append("\n" + history_block)
        except Exception:
            pass

        return "\n".join(parts)


class AutonomousProver:
    """Single-agent prover with full file editing powers.

    Uses one Agent with all tools (file editing, compile, search).
    The orchestrator loop: agent acts -> auto-compile -> feedback -> repeat.
    """

    def __init__(self, trace: TraceLogger, provider: str = "openrouter",
                 hitl_enabled: bool = True, hitl_threshold: int = 5):
        self.trace = trace
        self.provider = provider
        self.hitl_enabled = hitl_enabled
        self.hitl_threshold = hitl_threshold
        self.config_label = f"auto-{provider}"

    def prove_sorry(self, demo: dict, max_iterations: int = 10,
                    # agent_timeout_s default was 0 (no timeout), letting a
                    # stuck provider hang indefinitely on a bare prove_sorry()
                    # call (observed: TacticAgent z.ai 1680s, GLM single-call
                    # 1200s+). Normal single-agent call is ~60-120s, so a 900s
                    # hard cap kills pathological hangs with generous headroom.
                    # Routes through the ContextVar-safe asyncio.wait branch
                    # below. Pass agent_timeout_s=0 explicitly to disable.
                    strategic_hints: str = "", agent_timeout_s: int = 900,
                    # c.316 (#1453 forensic): wall-clock cap (seconds) on the
                    # autonomous session. Default None → 45-min CEILING_S
                    # (matches MultiAgentSorryProver.prove_sorry). Pass 0 to
                    # disable (tests / interactive runs). Build time is
                    # credited — see wallclock check inside _run_session.
                    workflow_timeout_s: Optional[float] = None) -> dict:
        # Same OTel wiring as MultiAgentSorryProver — single-agent runs benefit
        # just as much from a durable span log of LLM-tool interactions.
        otel_session = f"auto_{demo['name']}_{self.provider}_{int(time.time())}"
        otel_path = enable_prover_otel(otel_session)
        print(f"  [OTEL] spans -> {otel_path}")

        filepath = demo["file"]
        sorry_line = demo["line"]

        import asyncio
        from agent_framework import Agent

        original_content = Path(filepath).read_text(encoding="utf-8")
        original_sorry_count = count_real_sorries(original_content)

        # Auto-detect actual sorry line — pick NEAREST to configured line
        actual_sorry_lines = [
            i + 1 for i, line in enumerate(original_content.split("\n"))
            if "sorry" in line
        ]
        if actual_sorry_lines and sorry_line not in actual_sorry_lines:
            # Pick the sorry CLOSEST to the configured line, not the first one
            sorry_line = min(actual_sorry_lines, key=lambda l: abs(l - sorry_line))
            print(f"  [AutoFix] Configured line has no sorry. "
                  f"Using closest sorry at line {sorry_line}")

        # F6 (2026-05-15): already-solved fast-path — see MultiAgentSorryProver.
        # No sorry anywhere in the file => target already proven, yield now.
        if not actual_sorry_lines:
            print(f"\n{'='*70}")
            print(f"ALREADY SOLVED: {demo['name']} — no sorry in {filepath}")
            print(f"{'='*70}")
            self.trace.log(
                agent="ProverSetup", role="already_solved",
                content=f"{filepath} has 0 sorry tokens — target already "
                        f"proven, yielding without agent loop or compile",
            )
            return {
                "success": True,
                "proof": None,
                "iterations": 0,
                "attempts": 0,
                "total_s": 0.0,
                "config": self.config_label,
                "sorry_evolution": f"{original_sorry_count} -> {original_sorry_count}",
                "best_sorry": original_sorry_count,
                "already_solved": True,
            }

        # Refuse honest/unprovable sorrys BEFORE spinning up the agent.
        refusal = _refuse_honest_sorry(filepath, sorry_line, demo["name"])
        if refusal is not None:
            return refusal

        # P5 (#1453): pre-screen documented-INTRACTABLE targets BEFORE spinning
        # up the agent. A KB match skips immediately instead of looping to the cap.
        intractable = _refuse_intractable(filepath, sorry_line, demo["name"])
        if intractable is not None:
            return intractable

        # FX-6b (#1453): refuse in-statement sorrys BEFORE spinning up the
        # agent — a specification hole cannot be proved, only mutated.
        in_stmt = _refuse_in_statement_sorry(filepath, sorry_line, demo["name"])
        if in_stmt is not None:
            return in_stmt

        # #12658: refuse a sorry that IS the body of a definition-genre
        # declaration — filling a def body is a design act, not a proof.
        # Pure string scan: fires before the FX-5 probe compile below.
        def_body = _refuse_def_body_sorry(filepath, sorry_line, demo["name"])
        if def_body is not None:
            return def_body

        # FX-5 (#1453): refuse a sorry whose goal is the trivial Prop `True`
        # — a degenerate/placeholder goal the TacticAgent loops on ("task
        # already complete"). One-probe detection, zero false positives.
        true_goal = _refuse_true_placeholder_goal(filepath, sorry_line, demo["name"])
        if true_goal is not None:
            return true_goal

        print(f"\n{'='*70}")
        print(f"AUTONOMOUS PROVER: {demo['name']}")
        print(f"File: {filepath}:{sorry_line}")
        print(f"Config: {self.config_label}")
        print(f"Original sorry count: {original_sorry_count}")
        print(f"Agent timeout: {'none' if agent_timeout_s == 0 else f'{agent_timeout_s}s'}")
        print(f"{'='*70}")

        # Extract sorry context — includes proof_block and goal_hints
        sorry_ctx_data = extract_sorry_block(filepath, sorry_line)
        # Allow DEMO config to override goal (bypass unreliable GoalExtract)
        if demo.get("goal"):
            goal_state = demo["goal"]
            print(f"  Goal OVERRIDE from config: {goal_state[:100]}")
        else:
            goal_state = get_goal_state(filepath, sorry_line)
        indent = sorry_ctx_data.get("indentation", 0)
        goal_hints = sorry_ctx_data.get("goal_hints", "")
        proof_block = sorry_ctx_data.get("proof_block", "")

        # Log goal extraction result
        if goal_state:
            print(f"  Goal extracted: {goal_state[:100]}")
        else:
            print(f"  Goal extraction FAILED (indent={indent}). "
                  f"Using proof block context ({len(proof_block)} chars).")
            if goal_hints:
                print(f"  Goal hints from comments: {goal_hints[:100]}")

        # Create shared state and tactic tools
        state = ProofState(
            theorem_statement=demo.get("theorem", demo["name"]),
            imports=demo.get("imports"),
            max_iterations=max_iterations,
        )

        sorry_ctx = SorryContext(
            filepath=filepath,
            sorry_line=sorry_line,
            goal_state=goal_state,
            indentation=indent,
            indent_str=sorry_ctx_data.get("indent_str", ""),
            full_file=sorry_ctx_data.get("full_file", original_content),
        )

        tactic_tools = TacticTools(
            state, filepath, sorry_ctx,
            demo.get("imports", ""), self.trace,
        )
        tactic_tools._original_sorry_count = original_sorry_count

        # Pre-populate rich state
        hypotheses = extract_hypotheses(filepath, sorry_line)
        sorry_line_set = {i + 1 for i, l in enumerate(original_content.split("\n")) if "sorry" in l}
        local_lemmas = extract_local_lemmas(filepath, sorry_line_set)

        state.available_hypotheses = hypotheses
        state.local_lemmas = local_lemmas
        state.best_sorry_count = original_sorry_count

        if goal_state:
            state.sorry_goals[sorry_line] = goal_state
        state.phase = ProofPhase.SEARCH

        # Decide tools — exclude compile_probe_goal when goal extraction failed
        # (probe takes ~40s per call and always fails, agent has proof block in context)
        skip_goal_probe = goal_state is None

        agent_tools = [
            tactic_tools.file_find_sorry_lines,
            tactic_tools.file_read_lines,
            tactic_tools.file_replace_sorry,
            tactic_tools.file_replace_lines,
            tactic_tools.compile,
            tactic_tools.generate_tactics,
            tactic_tools.submit_tactic,
            tactic_tools.submit_decomposition,
            tactic_tools.get_proof_state,
            tactic_tools.get_available_hypotheses,
        ]
        if not skip_goal_probe:
            agent_tools.append(tactic_tools.compile_probe_goal)

        client = create_client(self.provider, model_key="reasoning")

        agent = Agent(
            client=client,
            instructions=augment_instructions(
                autonomous_prover_instructions(), goal=goal_state or ""
            ),
            tools=agent_tools,
            name="AutonomousProver",
            compaction_strategy=ToolResultCompactionStrategy(
                keep_last_tool_call_groups=3,
            ),
        )

        # Build rich initial context — from Lean-9 notebook pattern
        context_msg = self._build_autonomous_context(
            demo, sorry_line, filepath, goal_state, sorry_ctx_data,
            hypotheses, local_lemmas, original_sorry_count, strategic_hints,
        )

        # Main loop — single event loop for the entire session
        session_start = time.time()
        original_file_content = Path(filepath).read_text(encoding="utf-8")
        compile_data = {}
        final_build_ok = False  # Track build success across iterations
        context_history = [context_msg]  # ACCUMULATE instead of replace
        proof_tactics_found = []  # Lean-9 _proof_tactics_found tracking
        self.trace.start_session_span(demo["name"], self.config_label)

        # c.316 (#1453 forensic): wall-clock cap for the autonomous loop. The
        # multi-agent path has a 45-min reasoning-budget supervisor at
        # provers.py:660+ with build-time credit (PER_UNIT_S=2700, CEILING_S=2700),
        # but AutonomousProver had no equivalent — zai slow calls (600s/iteration)
        # plus DELTA0_HARDCAP that only fires on successful builds burned 5-6h per
        # session (e.g. autonomous_custom_Basic_L308_zai = 21084s, 0 progress).
        # Mirror the multi-agent pattern: per-iteration wall-clock check that
        # terminates the loop if reasoning time exceeds the cap. Build time is
        # CREDITED (deducted from elapsed) so genuine compile waits don't eat
        # the budget — tactic_tools.compile() is the dominant build cost.
        # Default 45-min cap (CEILING_S) — same as MultiAgentSorryProver. Set
        # to 0 to disable (tests / interactive runs); set via env override.
        _AUTONOMOUS_CEILING_S = int(os.environ.get(
            "PROVER_AUTONOMOUS_TIMEOUT_S", "2700"))
        _wallclock_cap = (
            _AUTONOMOUS_CEILING_S if workflow_timeout_s is None
            else min(workflow_timeout_s, _AUTONOMOUS_CEILING_S)
        )
        _session_start = time.time()
        # Track build time so we can credit it. AutonomousProver goes through
        # tactic_tools.compile(), not the verifier's lake-build path, so we sum
        # compile() durations instead of _LeanVerifier._total_build_seconds.
        _build_credit_s = 0.0
        _wallclock_capped = False  # set if wall-clock cap triggers early break
        # FX-11 (#1453 forensic): provider-auth circuit-breaker flag. Set when a
        # PERMANENT (non-retryable) provider error is observed so the outer
        # iteration loop can abort instead of wasting the remaining iterations
        # on a provider that will fail identically every time. Mirrors the
        # _wallclock_capped break pattern + the multi-path provider_outage
        # verdict (#5869, surfaced at provers.py:934).
        _provider_dead = False

        async def _run_session():
            nonlocal compile_data, context_history, proof_tactics_found, final_build_ok
            nonlocal _build_credit_s, _wallclock_capped, _provider_dead
            loop = asyncio.get_event_loop()

            for iteration in range(1, max_iterations + 1):
                # c.316 wall-clock check: terminate if reasoning time exceeds cap.
                # Reasoning time = elapsed_wall - build_time_credited. If exceeded,
                # break cleanly and let the final-verification block run on whatever
                # state we have (best_content / current content). This is the
                # autonomous equivalent of the multi-agent `_asyncio.wait_for`
                # supervisor — but per-iteration polling instead of 30s polling,
                # because the autonomous loop is sequential (no concurrent tasks
                # to shield from cancellation).
                if _wallclock_cap > 0:
                    elapsed = time.time() - _session_start
                    reasoning_s = elapsed - _build_credit_s
                    if reasoning_s > _wallclock_cap:
                        print(
                            f"  WALL-CLOCK CAP: reasoning_s={reasoning_s:.0f}s "
                            f"> cap={_wallclock_cap}s "
                            f"(build_credit={_build_credit_s:.0f}s, "
                            f"iter={iteration}/{max_iterations}). "
                            f"Stopping to preserve budget.",
                            flush=True,
                        )
                        try:
                            self.trace.log(
                                agent="AutonomousProver",
                                role="wallclock_cap",
                                content=(
                                    f"elapsed={elapsed:.0f}s reasoning_s="
                                    f"{reasoning_s:.0f}s build_credit="
                                    f"{_build_credit_s:.0f}s cap={_wallclock_cap}s "
                                    f"iter={iteration}/{max_iterations} "
                                    f"sorry={count_real_sorries(Path(filepath).read_text(encoding='utf-8'))}"
                                ),
                            )
                        except Exception:
                            pass  # Tracing is best-effort, don't fail on log errors
                        # P5a-search (#7477 forensic): mirror of the multi-agent
                        # `except _asyncio.TimeoutError` latch — this is the
                        # autonomous reasoning-wall-clock capture site. The run
                        # spent its reasoning budget without converging on an
                        # edit; surface reasoning_budget_exceeded so the run is
                        # not mislabelled no_progress.
                        state.reasoning_budget_exceeded = True
                        _wallclock_capped = True
                        break
                state.iteration = iteration
                iter_start = time.time()
                print(f"\n--- Iteration {iteration}/{max_iterations} ---", flush=True)

                # Build rich context from state + history — Lean-9 get_context_summary
                state_header = (
                    f"[ETAT SESSION] Phase: {state.phase.value} | "
                    f"Iteration: {iteration}/{max_iterations} | "
                    f"Echecs consecutifs: {state.consecutive_failures}\n"
                    f"Hypotheses: {', '.join(state.available_hypotheses[-10:]) or 'aucune'}\n"
                    f"Lemmes locaux: {', '.join(state.local_lemmas[-15:]) or 'aucun'}\n"
                    f"Best sorry: {state.best_sorry_count}"
                )

                # Feed the FULL accumulated context
                full_context = state_header + "\n\n" + "\n---\n".join(context_history[-3:])

                # Retry with exponential backoff for rate limits (429)
                max_retries = 3
                response = None
                response_text = ""
                for retry in range(max_retries + 1):
                    try:
                        if agent_timeout_s > 0:
                            # ContextVar-safe timeout: do NOT use `asyncio.wait_for`
                            # because the framework's AgentTelemetryLayer sets a
                            # ContextVar Token inside `agent.run`. `wait_for`
                            # spawns a child task with a child Context, and on
                            # timeout the Token.reset propagates through the
                            # outer Context, raising
                            # `ValueError: <Token> was created in a different
                            # Context` (verified via OTel trace
                            # multi_SMOKE_ZERO_ADD_local_*.spans.jsonl,
                            # 2026-05-11, cf. workflow.py L116 NOTE).
                            #
                            # Fix: spawn the task explicitly and use
                            # `asyncio.wait` (which never auto-cancels) + manual
                            # cancel + `await task` so the Token reset runs
                            # inside the task's own Context.
                            agent_task = asyncio.create_task(
                                agent.run(full_context))
                            done, _pending = await asyncio.wait(
                                {agent_task}, timeout=agent_timeout_s)
                            if agent_task in done:
                                response = agent_task.result()
                            else:
                                agent_task.cancel()
                                try:
                                    await agent_task
                                except (asyncio.CancelledError, Exception):
                                    # Cancellation/teardown errors are
                                    # expected — Token reset happens inside
                                    # the task's own Context.
                                    pass
                                raise asyncio.TimeoutError(
                                    f"agent.run exceeded {agent_timeout_s}s")
                        else:
                            response = await agent.run(full_context)
                        break  # Success — exit retry loop
                    except asyncio.TimeoutError:
                        print(f"  Agent timeout ({agent_timeout_s}s)", flush=True)
                        response_text = f"TIMEOUT after {agent_timeout_s}s"
                        break
                    except Exception as e:
                        err_str = str(e)
                        is_rate_limit = "429" in err_str or "Rate limit" in err_str
                        if is_rate_limit and retry < max_retries:
                            wait_s = 30 * (2 ** retry)  # 30s, 60s, 120s
                            print(f"  [RATE LIMIT] 429 — waiting {wait_s}s "
                                  f"(retry {retry+1}/{max_retries})...", flush=True)
                            await asyncio.sleep(wait_s)
                            continue
                        print(f"  Agent error: {e}", flush=True)
                        response_text = err_str
                        break

                # FX-11 (#1453 forensic): a PERMANENT provider-auth/config error
                # (403/401 non-retryable) will fail identically on every iteration.
                # Forensic evidence (baselines/traces/auto_*_mistral*.spans.jsonl,
                # 2026-07): each dead-provider session wasted 4-6 identical
                # `labs_not_enabled` 403s over 15-66s, then the loop continued
                # iterating with response=None — burning the full iteration budget
                # and up to ~900s wall-clock on a provider that never could answer.
                # Break the OUTER loop here (mirroring _wallclock_capped) and let
                # the result dict surface the verdict so forensic can tell
                # "provider dead" from "no tactical progress". Detection is on the
                # error string (response is None here), conservative: only abort on
                # substrings that are definitionally permanent (auth/permission/
                # model-not-found), never on transient/network errors.
                if response is None and response_text:
                    _etx = response_text.lower()
                    if ("labs_not_enabled" in _etx or "403" in _etx
                            or "401" in _etx or "invalid_api_key" in _etx
                            or "model_not_found" in _etx
                            or "permissiondenied" in _etx):
                        _provider_dead = True
                        print(f"  [PERMANENT PROVIDER ERROR] auth/config error "
                              f"(non-retryable: {response_text[:120].strip()}) "
                              f"— aborting session after iter {iteration}/"
                              f"{max_iterations} to avoid "
                              f"{max_iterations - iteration} more identical "
                              f"failure iterations.", flush=True)
                        break

                if response is not None:
                    has_msgs = hasattr(response, 'messages')
                    n_msgs = len(response.messages) if has_msgs and response.messages else 0
                    response_text = ""
                    if has_msgs and n_msgs > 0:
                        last = response.messages[-1]
                        response_text = last.text if hasattr(last, 'text') else str(last)
                    self.trace.log_agent_response(
                        agent="AutonomousProver", response=response,
                        duration_s=time.time() - iter_start,
                        iteration=iteration,
                    )

                # Update state from LLM response — Lean-9 _update_state_from_response
                self._update_state_from_response(state, response_text, proof_tactics_found)

                # Auto-compile after each iteration
                current_sorry = count_real_sorries(Path(filepath).read_text(encoding="utf-8"))
                # c.316 build-time accounting: wrap compile() so the wall-clock
                # cap credits build time (matches MultiAgent pattern at
                # provers.py:692 where _build_at_start = verifier-total-build).
                _compile_started = time.time()
                compile_str = tactic_tools.compile()
                _build_credit_s += time.time() - _compile_started
                try:
                    compile_data = json.loads(compile_str)
                except json.JSONDecodeError:
                    compile_data = {}
                current_sorry = compile_data.get("sorry_count", current_sorry)

                # Build-success gate: sorry reduction only counts if build passes
                build_ok = compile_data.get("success", False)
                final_build_ok = build_ok

                # Auto-restore: if sorry regressed from best, restore best content
                if (tactic_tools.best_content
                        and current_sorry > tactic_tools.best_sorry_count
                        and tactic_tools.best_sorry_count <= original_sorry_count):
                    print(f"  AUTO-RESTORE: {current_sorry} sorry > best {tactic_tools.best_sorry_count}. "
                          f"Restoring.", flush=True)
                    Path(filepath).write_text(tactic_tools.best_content, encoding="utf-8")
                    current_sorry = tactic_tools.best_sorry_count

                # Auto-restore: if sorry decreased but build FAILS, revert the edit
                if not build_ok and current_sorry < original_sorry_count:
                    print(f"  BUILD-FAIL RESTORE: sorry {original_sorry_count}->{current_sorry} "
                          f"but build failed. Reverting.", flush=True)
                    Path(filepath).write_text(original_file_content, encoding="utf-8")
                    current_sorry = original_sorry_count
                    state.consecutive_failures += 1

                # Update state — only count progress if build passes
                elif build_ok and current_sorry < state.best_sorry_count:
                    # Force-save best_content from file (in case tool-level save
                    # was skipped due to build_check=False or other code path)
                    tactic_tools._best_content = Path(filepath).read_text(encoding="utf-8")
                    tactic_tools._best_sorry_count = current_sorry
                    state.best_sorry_count = current_sorry
                    state.consecutive_failures = 0
                    print(f"  PROGRESS SAVED: sorry {original_sorry_count}->{current_sorry} "
                          f"(best_content captured, {len(tactic_tools._best_content)} chars)",
                          flush=True)
                elif current_sorry > state.best_sorry_count:
                    state.consecutive_failures += 1
                else:
                    state.consecutive_failures += 1

                state.last_compile_errors = compile_data.get("errors", [])

                # Re-extract hypotheses if file changed
                if current_sorry != original_sorry_count:
                    new_hyps = extract_hypotheses(filepath, sorry_line)
                    if new_hyps:
                        state.available_hypotheses = new_hyps

                # Re-extract sorry goals for all remaining sorry lines
                sorry_line_set_new = {i + 1 for i, l in enumerate(
                    Path(filepath).read_text(encoding="utf-8").split("\n")) if "sorry" in l}
                state.local_lemmas = extract_local_lemmas(filepath, sorry_line_set_new)

                # Cumulative file size guard — detect multi-edit rewrites that bypass per-edit guard
                current_content = Path(filepath).read_text(encoding="utf-8")
                original_len = len(original_file_content)
                current_len = len(current_content)
                if original_len > 0:
                    cumulative_ratio = abs(current_len - original_len) / original_len
                    if cumulative_ratio > 0.5:
                        print(f"  CUMULATIVE SIZE GUARD: file changed {cumulative_ratio:.0%} "
                              f"({current_len} vs {original_len} chars). RESTORING original.", flush=True)
                        Path(filepath).write_text(original_file_content, encoding="utf-8")
                        current_sorry = original_sorry_count
                        state.best_sorry_count = min(state.best_sorry_count, original_sorry_count)

                # Phase transitions — from Lean-9 ProofPhase routing
                if compile_data.get("success") and current_sorry == 0:
                    state.phase = ProofPhase.COMPLETE
                elif compile_data.get("success") and current_sorry < original_sorry_count:
                    state.phase = ProofPhase.TACTIC_GEN  # Keep attacking
                elif not compile_data.get("success"):
                    if state.consecutive_failures >= 3:
                        state.phase = ProofPhase.REFINEMENT
                    else:
                        next_phase = PHASE_TRANSITIONS.get(state.phase, ProofPhase.TACTIC_GEN)
                        state.phase = next_phase

                # Delta-0 stagnation guard (P2, #1453 forensic):
                # The multi-agent path has DELTA0_STAGNATION_HARDCAP=6 in
                # workflow.py:223-237, but the autonomous loop had no equivalent.
                # Forensic: custom_Basic_L308 burned 5.9h with 7 identical
                # compiles. A hardcap at 6 stops pathological burners.
                DELTA0_HARDCAP = 6
                if tactic_tools._consecutive_delta0 >= DELTA0_HARDCAP:
                    print(f"  DELTA0 STAGNATION: {tactic_tools._consecutive_delta0} "
                          f"compiles without progress (hardcap={DELTA0_HARDCAP}). "
                          f"Stopping to preserve budget.", flush=True)
                    break

                # P4 (#1453 forensic, c.317b): BUILD-FAIL stagnation guard.
                # The P2 guard above only fires on the SUCCESS branch of compile()
                # — _record_sorry_count is gated on success=True (tools.py:1822).
                # When every iteration is a BUILD-FAIL (provider stuck editing the
                # file without compiling, or a single bad edit cascade that breaks
                # every subsequent build), _consecutive_delta0 stays 0 forever and
                # this guard never fires. Mirror the B2_RETROSPECTIVE.md B2c
                # _cumulative_fails pattern (multi-agent path workflow.py) for
                # the autonomous path. Threshold 12 ≈ 12 × ~90s/compile = ~18 min
                # of stuck BUILD-FAIL signal — short enough to fail-fast, long
                # enough to absorb normal provider flakiness. Audit pattern L386
                # (c.316): post-fix #6096 added a wall-clock cap but did NOT audit
                # whether the existing stagnation guards cover the BUILD-FAIL case.
                # This branch closes the audit gap.
                FAIL_STREAK_HARDCAP = 12
                if tactic_tools._consecutive_compile_fail >= FAIL_STREAK_HARDCAP:
                    print(f"  BUILD-FAIL STAGNATION: {tactic_tools._consecutive_compile_fail} "
                          f"consecutive compile() failures (hardcap={FAIL_STREAK_HARDCAP}). "
                          f"Stopping to preserve budget — provider stuck on edits that "
                          f"break the build.", flush=True)
                    try:
                        self.trace.log(
                            agent="AutonomousProver", role="buildfail_stagnation",
                            content=(f"P4 BUILD-FAIL stagnation: "
                                     f"consecutive_compile_fail="
                                     f"{tactic_tools._consecutive_compile_fail} >= "
                                     f"{FAIL_STREAK_HARDCAP}; stopping"),
                        )
                    except Exception:
                        pass  # tracing best-effort
                    break

                # B.9: HITL — ask for human hint when stuck
                if self.hitl_enabled and state.consecutive_failures >= self.hitl_threshold:
                    print(f"\n  [HITL] {state.consecutive_failures} echecs consecutifs. "
                          f"Demande d'aide humaine...", flush=True)
                    self.trace.log(
                        agent="AutonomousProver", role="hitl",
                        content=f"consecutive_failures={state.consecutive_failures}, asking human",
                    )
                    try:
                        hint = input(
                            f"  [HITL] Indice ou direction ? "
                            f"(Entrée=continuer, 'stop'=arrêter) : "
                        ).strip()
                    except (EOFError, KeyboardInterrupt):
                        hint = ""

                    if hint.lower() == "stop":
                        print("  [HITL] Arrêt demandé par l'utilisateur.", flush=True)
                        break
                    if hint:
                        context_history.append(
                            f"INDICE HUMAIN (priorité maximale):\n{hint}"
                        )
                        state.consecutive_failures = 0
                        print(f"  [HITL] Indice injecté. Reset consecutive_failures.", flush=True)

                self.trace.log(
                    agent="AutonomousProver", role="iteration",
                    content=f"iter={iteration}, sorry={current_sorry}, phase={state.phase.value}",
                    duration_s=time.time() - iter_start,
                )

                print(f"  Sorry: {current_sorry}/{original_sorry_count} "
                      f"Phase: {state.phase.value} "
                      f"({time.time() - iter_start:.1f}s)", flush=True)

                # Check termination
                if current_sorry == 0 and compile_data.get("success"):
                    print(f"  ALL SORRY ELIMINATED!", flush=True)
                    state.set_proof_complete("full_file_proof")
                    break

                if current_sorry < original_sorry_count:
                    print(f"  PROGRESS: sorry {original_sorry_count} -> {current_sorry}")
                    # Early stop: if sorry decreased and build passes, stop to
                    # preserve progress. The caller can re-invoke for next sorry.
                    if build_ok and current_sorry < original_sorry_count:
                        print(f"  EARLY STOP: progress made (sorry {original_sorry_count}->{current_sorry}). "
                              f"Stopping to preserve.", flush=True)
                        break

                # Build ACCUMULATED feedback — never lose history
                feedback_parts = []

                if compile_data.get("success"):
                    feedback_parts.append("COMPILATION: SUCCES")
                else:
                    errors = compile_data.get("errors", [])
                    if errors:
                        err_summary = "\n".join(
                            f"  L{e['line']}: {e['message'][:150]}" for e in errors[:8]
                        )
                        feedback_parts.append(f"COMPILATION: {len(errors)} ERREURS:\n{err_summary}")

                feedback_parts.append(f"Sorry count: {current_sorry}/{original_sorry_count}")
                feedback_parts.append(f"Phase: {state.phase.value}")

                # Append tactic history context — full history with backtracking
                if state.tactic_history:
                    failed = [a for a in state.tactic_history if not a.success]
                    succeeded = [a for a in state.tactic_history if a.success]

                    # Failed tactics: what to AVOID (full list)
                    if failed:
                        fail_log = "\n".join(
                            f"  FAIL: {a.tactic[:100]}"
                            + (f" → {a.error[:80]}" if a.error else "")
                            for a in failed[-10:]
                        )
                        feedback_parts.append(
                            f"TENTATIVES ECHOUEES (ne PAS reessayer ces tactiques):\n{fail_log}"
                        )

                    # Succeeded tactics: what WORKED
                    if succeeded:
                        ok_log = "\n".join(
                            f"  OK: {a.tactic[:100]}" for a in succeeded[-5:]
                        )
                        feedback_parts.append(f"Tactiques reussies:\n{ok_log}")

                    # Summary
                    feedback_parts.append(
                        f"Bilan: {len(succeeded)} reussites, {len(failed)} echecs "
                        f"sur {len(state.tactic_history)} tentatives"
                    )

                # Append to history (don't replace)
                context_history.append("\n".join(feedback_parts))

        try:
            asyncio.run(_run_session())
        except RuntimeError:
            # Fallback: reuse existing event loop if nested call
            loop = asyncio.get_event_loop()
            loop.run_until_complete(_run_session())
        except Exception as e:
            print(f"  Autonomous session error: {e}")

        total_s = (datetime.now() - state.start_time).total_seconds()
        final_sorry = count_real_sorries(Path(filepath).read_text(encoding="utf-8"))

        # Restore best state if worse — but validate first (P2, V5).
        # best_content was captured when sorry decreased AND build passed,
        # but intermediate edits or merge artifacts can corrupt it. Without
        # validation, we restore a non-compiling file and the final verify
        # may not catch it (only runs when final_sorry < original).
        # Forensic: Demo16 CYCLE78, best_state restore produced 2→2 but
        # build FAILED — the 2-sorry state was an earlier broken snapshot.
        _validation_refused = None
        if tactic_tools.best_content and tactic_tools.best_sorry_count < final_sorry:
            print(f"  Validating best state ({tactic_tools.best_sorry_count} vs {final_sorry})...",
                  flush=True)
            Path(filepath).write_text(tactic_tools.best_content, encoding="utf-8")
            _validate_result = _compile_final_verify(
                tactic_tools,
                deadline_s=max(0.0, _wallclock_cap
                               - (time.time() - _session_start)))
            if _validate_result.get("success", False):
                final_sorry = tactic_tools.best_sorry_count
                print(f"  Best state validated (build OK, sorry={final_sorry})", flush=True)
            elif _validate_result.get("organ_refused"):
                _validation_refused = _validate_result
            else:
                _v_errs = _validate_result.get("error_count", "?")
                print(f"  Best state FAILED build ({_v_errs} errors). "
                      f"Falling back to original.", flush=True)
                Path(filepath).write_text(original_file_content, encoding="utf-8")
                final_sorry = original_sorry_count

        # P4 fix (2026-05-23): NEVER revert a file solely because sorry_count
        # increased. Strategic decomposition (1 sorry → 2 sub-sorries) is valid
        # when the file compiles. Only revert on BUILD FAILURE (compile errors).
        # Forensic: Director L147 run reverted a compiling file (0 errors, sorry
        # 4→5) losing strategic decomposition progress.

        # Final verification build — catch false positives (0 sorry but unsolved goals)
        # P4: Run on ALL files, not just sorry-reduced ones.
        final_verify_ok = False
        # #18432: UNKNOWN surface, folded into the returned result JSON.
        reverify_unknown = False
        reverify_patch: Optional[str] = None
        reverify_restore_skipped = False
        # #35514 point 3 : refus persistant apres attente = run non mesure.
        unmeasured = False
        unmeasured_reason: Optional[str] = None
        print("  Final verification build...", flush=True)
        verify_result = _compile_final_verify(
            tactic_tools,
            deadline_s=max(0.0, _wallclock_cap - (time.time() - _session_start)),
            premier=_validation_refused)
        # P4 fuller fix (#7477 forensic, #6790 '(b)/(c) await'): gate the
        # build-OK verdict on the authoritative ": error:" substring contract
        # (#6831) -- not on level_1_build alone, which is manifest/cache-
        # sensitive (DEMO 62 L2892 2026-07-16). A sorry increase from
        # strategic decomposition must NOT trigger revert if the build passes.
        # _evaluate_final_verify promotes _parse_lean_errors to primary and
        # no longer reads level_1_build at all (fully demoted, no cross-check).
        #
        # #18432 carve-out: on a WALL-CLOCK TIMEOUT the raw output is empty
        # and parses to zero errors, so _evaluate_final_verify would return
        # True — the vacuous-success twin of the multi-agent revert bug: an
        # UNVERIFIED file preserved on the absence of a verdict. Gate the
        # marker first; the UNKNOWN branch below restores + saves the patch.
        if verify_result.get("wall_clock_timeout") or verify_result.get("organ_refused"):
            final_verify_ok = False
        else:
            final_verify_ok = _evaluate_final_verify(verify_result)
        final_build_ok = final_verify_ok
        # Update final_sorry from compile result (includes implicit sorry detection)
        final_sorry = verify_result.get("sorry_count", final_sorry)
        if not final_verify_ok:
            if verify_result.get("wall_clock_timeout") or verify_result.get("organ_refused"):
                # #18432: UNKNOWN — verified-archive then restore (or keep
                # the candidate on disk when no archive is possible). No
                # post-revert re-verify: the on-disk file is the known entry
                # state; re-building it would only burn another wall-clock
                # budget for no new information.
                _r = _consume_autonomous_final_unknown(
                    self.trace, filepath, original_file_content,
                    original_sorry_count, demo["name"], self.provider,
                    verify_result.get("timeout_s"),
                    reason=("organ_refused" if verify_result.get("organ_refused")
                            else "wall_clock_timeout"),
                    detail=verify_result.get("organ_refused_reason"),
                )
                reverify_unknown = True
                if verify_result.get("organ_refused"):
                    unmeasured = True
                    unmeasured_reason = verify_result.get("organ_refused_reason")
                reverify_patch = _r["patch"]
                reverify_restore_skipped = not _r["restored"]
                final_sorry = _r["final_sorry"]
            else:
                errors = verify_result.get("errors", [])
                unsolved = [e for e in errors if "unsolved" in e.get("message", "")]
                if unsolved:
                    print(f"  FALSE POSITIVE: {len(unsolved)} unsolved goals despite "
                          f"{final_sorry} sorry. Reverting to original.", flush=True)
                    Path(filepath).write_text(original_file_content, encoding="utf-8")
                    final_sorry = original_sorry_count
                else:
                    print(f"  Build failed ({verify_result.get('error_count', '?')} errors), "
                          f"reverting.", flush=True)
                    Path(filepath).write_text(original_file_content, encoding="utf-8")
                    final_sorry = original_sorry_count
                print("  Final verification build (post-revert)...", flush=True)
                verify_result = _compile_final_verify(
                    tactic_tools,
                    deadline_s=max(0.0, _wallclock_cap
                                   - (time.time() - _session_start)))
                # P4 fuller fix: same primary/subordinate split on the post-revert
                # re-verify -- a false-negative must not force a second revert.
                # #18432: same carve-out — a post-revert timeout has empty
                # output and would read as a vacuous True. The on-disk file
                # is already the original (nothing to save); do NOT trust a
                # verdict that never existed.
                if verify_result.get("wall_clock_timeout") or verify_result.get("organ_refused"):
                    print("  Post-revert verification produced no verdict — "
                          "no compile verdict on the restored original; "
                          "leaving it in place (#18432).", flush=True)
                    if verify_result.get("organ_refused"):
                        unmeasured = True
                        unmeasured_reason = verify_result.get("organ_refused_reason")
                    final_verify_ok = False
                    final_sorry = original_sorry_count
                else:
                    final_verify_ok = _evaluate_final_verify(verify_result)
                    final_sorry = verify_result.get("sorry_count", final_sorry)
                    if not final_verify_ok:
                        errors = verify_result.get("errors", [])
                        unsolved = [e for e in errors if "unsolved" in e.get("message", "")]
                        if unsolved:
                            print(f"  FALSE POSITIVE: {len(unsolved)} unsolved goals despite "
                                  f"{final_sorry} sorry. Reverting to original.", flush=True)
                            # BUGFIX (2026-05-12 ai-01): previous version did
                            # `Path(filepath).write_text(Path(filepath).read_text(...), ...)`
                            # which is a no-op (reads then writes the SAME file content),
                            # so the broken/unsolved-goal file was committed to disk
                            # despite the "Reverting" message. Restore from
                            # `original_file_content` captured at session start.
                            Path(filepath).write_text(original_file_content, encoding="utf-8")
                            final_sorry = original_sorry_count
                        else:
                            print(f"  Build failed ({verify_result.get('error_count', '?')} errors), "
                                  f"reverting.", flush=True)

        # P4: success also covers structural progress (sorry increase from
        # strategic decomposition) as long as the file builds. Decision is
        # extracted to a pure helper so the increase-case is unit-testable
        # (#1483). final_build_ok == final_verify_ok here (set at line ~1102).
        # FX-6 (#1453): same statement-mutation guard as the multi-agent path —
        # a sorry drop with zero build-verified tactic is a mutated statement,
        # not a proof: restore the original file and fail the session.
        verified_tactic_count = sum(
            1 for a in state.tactic_history if a.success
        )
        # #17433: guard baseline = COMMITTED sorry count (pre-stub on the
        # calibration path), not the post-stub session count.
        guard_baseline = _guard_baseline_sorry_count(demo, original_sorry_count)
        # FX-13 (#24581): same structural-proof gate as the multi-agent path.
        # ``original_file_content`` is this path's entry snapshot (see its
        # definition: the post-stub content on the calibration path).
        structural_decision = _structural_proof_verdict(
            tactic_tools, filepath, original_file_content, sorry_line, demo,
            final_sorry, original_sorry_count, final_build_ok, False,
            verified_tactic_count, trace=self.trace)
        structurally_proved = structural_decision.get("status") == "PROVED"
        stmt_mutation = _stmt_mutation_guard(
            final_sorry, guard_baseline, final_build_ok,
            proof_found=False, verified_tactic_count=verified_tactic_count,
        ) and not structurally_proved
        if stmt_mutation:
            calib_note = (
                "" if guard_baseline == original_sorry_count
                else f" [calibration #17433: guard baseline=committed "
                     f"{guard_baseline}, session-start(stubbed)="
                     f"{original_sorry_count}]"
            )
            guard_msg = (
                f"STMT_MUTATION_FALSE_SUCCESS: sorry {guard_baseline}"
                f" -> {final_sorry} with 0 verified tactic. The statement was "
                f"mutated, nothing was proved. Restoring original file."
                f"{calib_note}"
            )
            print(f"  {guard_msg}")
            # #17433: emit the verdict as a trace event (spans/transcripts
            # never carried the guard stdout).
            self.trace.log("guard-fx6", "verdict", guard_msg)
            Path(filepath).write_text(original_file_content, encoding="utf-8")
            final_sorry = original_sorry_count
        success, structural_progress_autonomous = _autonomous_success_gate(
            final_sorry, original_sorry_count, final_build_ok,
            verified_tactic_count=verified_tactic_count,
            structurally_proved=structurally_proved,
        )
        # #29828 (T1): same verdict-integrity gate as the multi-agent path.
        integrity = {"status": "NOT_EVALUATED", "reason": None}
        if success:
            integrity = _verdict_integrity_gate(
                filepath, original_file_content, trace=self.trace)
            if integrity.get("status") != "PROVED":
                success = False
                if integrity.get("restore"):
                    Path(filepath).write_text(original_file_content, encoding="utf-8")
                    final_sorry = original_sorry_count
                    structural_progress_autonomous = False
        # T2 (#29828): mirror of the multi-agent gate -- a PROVED verdict
        # carries its measured axioms. A structural decomposition is not a
        # PROVED verdict (its sorries are still open); an FX-13 structural
        # proof already carries its list.
        proved_axioms = _proved_axiom_verdict(
            filepath, original_file_content, sorry_line, demo,
            proved=bool(success and not structurally_proved
                        and final_sorry < original_sorry_count
                        and verified_tactic_count > 0),
            trace=self.trace,
        )
        if proved_axioms.get("status") == "REFUSED":
            success = False
        self.trace.end_session_span(success, f"{original_sorry_count}->{final_sorry}")

        # Persist outcome to cross-session history (best-effort, never raises)
        try:
            outcome = "success" if success else (
                "unmeasured" if unmeasured else (
                    "build_fail" if not final_build_ok else "no_progress"
                )
            )
            recent_attempts = [a for a in state.tactic_history[-5:] if a.tactic]
            for att in recent_attempts:
                attempt_history.record_attempt(
                    _PROVER_DIR, filepath, sorry_line,
                    tactic=att.tactic,
                    outcome="success" if att.success else outcome,
                    error_category=getattr(att, "error", None),
                    error_excerpt=(att.error or "")[:200] if att.error else None,
                    session_id=state.session_id,
                )
        except Exception:
            pass

        print(f"\n{'='*60}")
        print(f"RESULT: {'SUCCESS' if success else 'FAILED'}")
        print(f"  Sorry: {original_sorry_count} -> {final_sorry}")
        print(f"  Total time: {total_s:.1f}s")
        print(f"{'='*60}")

        trace_name = f"auto_{demo['name']}_{self.provider}"
        self.trace.save(trace_name)

        # FX-10 (#1453 forensic): _best_sorry_count defaults to 999 (tools.py:681)
        # and is only lowered on a build-verified improvement. With 0 verified
        # tactics it stays 999, polluting forensic stats (analyze_traces reads it
        # as a real count). When unset, report the session floor min(original,
        # final) -- never the sentinel. Verified: autonomous_*_HashlifeCorrectness_L2536
        # (sorry 4->4, iter 3, best_sorry 999 -> should report 4).
        _raw_best = tactic_tools.best_sorry_count
        _best_reported = (_raw_best if _raw_best is not None and _raw_best < 900
                          else min(original_sorry_count, final_sorry))

        return {
            "success": success,
            "proof": state.final_proof,
            "iterations": state.iteration,
            "attempts": len(state.tactic_history),
            "total_s": round(total_s, 1),
            "config": self.config_label,
            "sorry_evolution": f"{original_sorry_count} -> {final_sorry}",
            "best_sorry": _best_reported,
            # P6 (#1453 forensic): same flag as MultiAgentSorryProver — already
            # computed by _autonomous_success_gate, now surfaced so a build-OK /
            # sorry_delta>=0 "proof restructured" outcome is distinguishable
            # from a real sorry reduction in the result JSON.
            "structural_progress": structural_progress_autonomous,
            # FX-11 (#1453 forensic): provider-auth circuit-breaker verdict (cf
            # multi-path provider_outage at provers.py:934). True when the session
            # aborted because the LLM provider returned a PERMANENT auth/config
            # error (403/401 — e.g. labs_not_enabled, invalid_api_key,
            # model_not_found). Forensic: such a run never got to work, which is
            # NOT `no_progress` / `structural_progress` — it must be filtered out
            # of progress metrics.
            "provider_outage": _provider_dead,
            # #18432: final verification UNKNOWN — success cannot fire
            # (final_build_ok stayed False). Mirror of the multi-agent
            # result-dict fields; restore_skipped = no verified archive
            # possible, UNVERIFIED candidate kept on disk.
            **({"reverify_unknown": True,
                "reverify_scaffold_patch": reverify_patch,
                **({"reverify_restore_skipped": True}
                   if reverify_restore_skipped else {})}
               if reverify_unknown else {}),
            # #35514 point 3 : final verify refuse apres attente bornee —
            # le run sort du denominateur (derive_result_kind -> unmeasured).
            **({"unmeasured": True, "unmeasured_reason": unmeasured_reason}
               if unmeasured else {}),
            # P5a (#7477 forensic): latched in TacticTools.compile() via
            # tools._is_heartbeat_timeout. Surfaced so _derive_result_kind
            # classifies the run heartbeat_budget_exceeded (distinct from
            # no_progress) — the target needs a cheaper tactic / higher
            # maxHeartbeats / decomposition, NOT more iterations.
            "heartbeat_budget_exceeded": getattr(state, "heartbeat_budget_exceeded", False),
            # P5a-search (#7477 forensic): session-level reasoning wall-clock
            # (latched at the autonomous WALL-CLOCK CAP branch). Surfaced so
            # _derive_result_kind classifies reasoning_budget_exceeded. Mirror
            # of the multi-agent result-dict field; getattr-default keeps
            # legacy traces falsy -> no_progress.
            "reasoning_budget_exceeded": getattr(state, "reasoning_budget_exceeded", False),
            # C3 (#1453 calibration forensic, 2026-09-19): the freeze-loop
            # escalation hardcap terminated the run — the C617 guard forced
            # FREEZE_LOOP_HARDCAP Coordinator handoffs while tactic_history
            # stayed empty (the model cannot tool-call; plan revisions cannot
            # unstick it). Surfaced so run_prover_bg._derive_result_kind
            # classifies the run freeze_loop (distinct from no_progress) —
            # telling a coordinator to change model/provider, NOT more
            # iterations. Founder case: calibration DEMOS 45/41/52 pass 2,
            # qwen2.5:7b — 6 guard firings, 8/8 iterations, 0 attempts.
            # (Autonomous path: always-False via getattr — the guard lives
            # in the multi-agent workflow only; key kept for shape parity.)
            "freeze_loop": getattr(state, "freeze_loop_terminal", False),
            "freeze_loop_escalations": getattr(state, "freeze_loop_escalations", 0),
            # FX-12 (#6790 pathology 3): count of build-verified *structural*
            # edits (file_replace_lines / file_insert_lines whose build_check
            # passed; since passe 36 (#1453) also a file_replace_sorry whose
            # build check passed and lowered the sorry count). Distinct from
            # ``structural_progress`` (boolean success
            # gate) and ``iterations``/``attempts`` (tactic-submission turns):
            # a run that aborted after a build-verified structural edit reports
            # ``iterations=0 / attempts=0 / structural_progress=False`` yet
            # made real progress. Surfacing this count lets forensic ROI
            # distinguish "no progress at all" from "structural progress
            # without a tactic" (cf multi-path comment at provers.py:1062).
            "structural_edits": getattr(tactic_tools, "_structural_edits_verified", 0),
            # FX-13 (#24581): mirror of the multi-agent fields -- see there.
            "structural_proof": structurally_proved,
            "structural_proof_decision": structural_decision,
            # T1, T2 (#29828): mirror of the multi-agent fields -- see there.
            "integrity_verdict": integrity.get("status"),
            "integrity_decision": integrity,
            "axiom_verdict": proved_axioms.get("status"),
            "axioms": list(proved_axioms.get("axioms") or []),
            "axiom_decision": proved_axioms,
            # FX-6 (#1453): diagnostic fields for the statement-mutation guard.
            "verified_tactic_count": verified_tactic_count,
            **({"flag": "STMT_MUTATION_FALSE_SUCCESS"} if stmt_mutation else {}),
        }

    def _build_autonomous_context(self, demo: dict, sorry_line: int,
                                  filepath: str, goal_state: Optional[str],
                                  ctx_data: dict, hypotheses: list,
                                  local_lemmas: list, sorry_count: int,
                                  strategic_hints: str) -> str:
        """Build rich initial context for the autonomous prover agent.

        Includes goal state, proof block, hypotheses, local lemmas, and
        goal hints from comments — from Lean-9 notebook rich context pattern.
        """
        parts = [f"Prouve le sorry a la ligne {sorry_line} du fichier {Path(filepath).name}."]

        if demo.get("description"):
            parts.append(f"\nDESCRIPTION:\n{demo['description']}")

        # Goal state — extracted or heuristic
        if goal_state:
            parts.append(f"\nBUT LEAN (ligne {sorry_line}):\n```\n{goal_state}\n```")
        else:
            # No goal extracted — use proof block + comments as context
            goal_hints = ctx_data.get("goal_hints", "")
            proof_block = ctx_data.get("proof_block", "")
            if goal_hints:
                parts.append(f"\nINDICES DE BUT (commentaires au-dessus du sorry):\n{goal_hints}")
            if proof_block:
                # Show the enclosing proof block so agent can reason about the goal
                block_lines = proof_block.split("\n")
                if len(block_lines) > 40:
                    block_lines = block_lines[:20] + ["  ... (tronqué) ..."] + block_lines[-20:]
                parts.append(f"\nBLOC DE PREUVE (contexte du sorry):\n```\n" + "\n".join(block_lines) + "\n```")
                parts.append("NOTE: Le but Lean exact n'a pas pu etre extrait (sorry profondement imbrique). "
                             "Utilise le bloc de preuve et les commentaires pour deduire le but.")

        # Context before/after
        if ctx_data.get("context_before"):
            parts.append(f"\nCONTEXTE AVANT:\n```\n{ctx_data['context_before'][-500:]}\n```")
        if ctx_data.get("context_after"):
            parts.append(f"\nCONTEXTE APRES:\n```\n{ctx_data['context_after'][:300]}\n```")

        # Available hypotheses
        if hypotheses:
            parts.append(f"\nHYPOTHESES DISPONIBLES: {', '.join(hypotheses[-15:])}")

        # Local lemmas (proven in same file, no sorry)
        if local_lemmas:
            parts.append(f"\nLEMMES LOCAUX PROUVES: {', '.join(local_lemmas[:20])}")

        # Definition lookup — extract definitions of types/functions in the goal
        try:
            file_text = Path(filepath).read_text(encoding="utf-8")
            goal_text = goal_state or ""
            # Find identifiers in goal that look like custom definitions
            for name in re.findall(r'\b([a-z_]\w*)\b', goal_text):
                if name in ("by", "exact", "sorry", "have", "obtain", "intro",
                            "fun", "lambda", "forall", "exists", "and", "or",
                            "not", "true", "false", "unit", "prop", "type"):
                    continue
                # Check if it's defined in the file
                def_match = re.search(
                    rf'^(def {re.escape(name)}\b.+?(?=^def |^theorem |^lemma |^end |\Z))',
                    file_text, re.MULTILINE | re.DOTALL,
                )
                if def_match:
                    defn = def_match.group(1).strip()
                    if len(defn) > 500:
                        defn = defn[:500] + "\n  ..."
                    parts.append(f"\nDEFINITION de {name}:\n```\n{defn}\n```")
        except Exception:
            pass

        # Def type warnings — guide prover to avoid unfold/anonymous constructor issues
        try:
            def_warnings = build_def_type_warnings(filepath, goal_state or "")
            if def_warnings:
                parts.append(f"\n{def_warnings}")
        except Exception:
            pass

        if strategic_hints:
            parts.append(f"\nCONSEILS STRATEGIQUES:\n{strategic_hints}")

        # Proof scaffolding: pre-written proof attempt from DEMO config
        if demo.get("proof_scaffolding"):
            scaffold = demo["proof_scaffolding"]
            parts.append(
                f"\nPREUVE ECHAFAUDAGE A ESSAYER EN PRIORITE:\n"
                f"Le code suivant est une tentative de preuve pre-ecrite. "
                f"Essaie de l'utiliser en premier avec file_replace_sorry(). "
                f"Si elle ne compile pas, utilise les erreurs pour adapter.\n"
                f"```\n{scaffold}\n```"
            )

        # B.4: Top-down decomposition hints for complex goals
        try:
            from .lean_utils import suggest_decomposition
            decomps = suggest_decomposition(goal_state or "")
            if decomps:
                decomp_hints = "\n".join(
                    f"  - {d['name']}: {d['hint']}" for d in decomps
                )
                parts.append(
                    f"\nDECOMPOSITION RECOMMANDÉE (objectif complexe détecté):\n"
                    f"{decomp_hints}\n"
                    f"Utilise submit_decomposition() ou have-Steps pour décomposer AVANT d'essayer une preuve directe."
                )
        except Exception:
            pass

        parts.append(f"\nSORRY COUNT INITIAL: {sorry_count}")
        parts.append("OBJECTIF: reduire le sorry count ou prouver completement.")
        parts.append("Commence par find_sorry_lines() puis propose une tactique.")

        # Cross-session memory: surface previously failed tactics
        try:
            history = attempt_history.load_history(
                _PROVER_DIR, filepath, sorry_line)
            history_block = attempt_history.format_for_agent(history)
            if history_block:
                parts.append("\n" + history_block)
        except Exception:
            pass

        return "\n".join(parts)

    @staticmethod
    def _update_state_from_response(state: ProofState, response: str,
                                    proof_tactics_found: list):
        """Parse LLM response to auto-update shared state.

        From Lean-9 notebook _update_state_from_response pattern:
        - Detect discovered lemmas
        - Track proof tactics found
        - Detect proof completion signals
        """
        if not response:
            return

        response_lower = response.lower()

        # Track proof tactics mentioned — Lean-9 proof_patterns
        proof_patterns = [
            (r'\bsimp\b', 'simp'),
            (r'\brfl\b', 'rfl'),
            (r'\bomega\b', 'omega'),
            (r'\bring\b', 'ring'),
            (r'\blinarith\b', 'linarith'),
            (r'\bexact\b', 'exact'),
            (r'\brw\b', 'rw'),
            (r'\binduction\b', 'induction'),
            (r'\bcases\b', 'cases'),
            (r'\bconstructor\b', 'constructor'),
            (r'\bnorm_cast\b', 'norm_cast'),
            (r'\bpush_cast\b', 'push_cast'),
            (r'\bdecide\b', 'decide'),
        ]

        for pattern, tactic_name in proof_patterns:
            if re.search(pattern, response, re.IGNORECASE):
                if tactic_name not in proof_tactics_found:
                    proof_tactics_found.append(tactic_name)
                    state.tactic_history.append(TacticAttempt(
                        tactic=f"[mentioned] {tactic_name}",
                        success=False,
                        explanation=response[:100],
                    ))

        # Detect proof completion signals — Lean-9 proof_complete_signals
        proof_complete_signals = [
            "proof complete", "proof is complete", "proof found",
            "qed", "verified", "goals accomplished",
            "la preuve est terminee", "la preuve est cloturee",
            "preuve reussie", "all sorry eliminated",
        ]
        if any(signal in response_lower for signal in proof_complete_signals):
            if proof_tactics_found and not state.final_proof:
                state.final_proof = proof_tactics_found[0]

        # Detect Lean-style proof block in response
        code_block_match = re.search(r'```lean\n(.*?)```', response, re.DOTALL)
        if code_block_match:
            code_content = code_block_match.group(1)
            if ":= by" in code_content or ":= rfl" in code_content:
                for pattern, tactic_name in proof_patterns:
                    if re.search(pattern, code_content, re.IGNORECASE):
                        if not state.final_proof:
                            state.final_proof = code_content.strip()[:200]
                        break
