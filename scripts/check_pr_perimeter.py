#!/usr/bin/env python3
"""check_pr_perimeter.py -- perimeter truth-source for PR reviews (#11268).

Why this exists
---------------
On PR #11227 (merged ``4f5354f25``) the Hermes review asserted:

    « Périmètre : 2 fichiers twins uniquement, aucune autre modification. »

The effective file list (``gh pr view 11227 --json files``) had **3** files,
one of them ``.github/workflows/lean-knot.yml`` moving ``sorry-baseline:
"16" -> "14"``. The change itself was good (it ratchets a reduction down),
but the *class* of defect is not: a reviewer who certifies "nothing else"
without reading the file list would let the same review pass over a
**loosened** baseline -- and a loosened gate never goes red, that is its
entire effect. A perimeter assertion not derived from the effective file
list is a null instrument: "nothing else found" and "did not look" render
the same sentence.

What it does (issue #11268 acceptance 1-3)
------------------------------------------
1. Enumerates the effective file list of a PR (``gh pr view --json files``).
2. Names every ``.github/workflows/**`` file in a dedicated section -- that
   surface changes what CI applies to every subsequent PR, so it is always
   called out, even when the change is benign.
3. Detects baseline / threshold / ratchet moves in the diff and reports
   their direction. ``sorry-baseline`` (lower = tighter) and
   ``DENSITY_THRESHOLD`` (higher = tighter) get an automatic verdict;
   other numeric keys matching the generic pattern are reported with
   ``DIRECTION-A-QUALIFIER`` for the reviewer to judge. A removal of a
   baseline line counts as LOOSEN (gate gone), an addition as TIGHTEN.
4. ``--assert "<review sentence>"`` confronts a draft perimeter assertion
   with the effective list: a claimed file count that mismatches, or an
   exclusivity claim ("uniquement", "only", ...) that does not name a
   touched workflow, FAILS (exit 1). This is the non-regression property:
   a review claiming "2 files only" over a 3-file PR with a workflow can
   no longer be produced unnoticed.
5. ``--scan-thread`` (the wiring into the review path, acceptance 4): fetches
   the PR body + top-level reviews and confronts EVERY perimeter assertion
   found there with the effective list. Wired by
   ``.github/workflows/perimeter-review-guard.yml`` on ``pull_request`` +
   ``pull_request_review`` -- the moment such a review is submitted or
   edited, the check re-runs on the same head and goes red on a false
   assertion, so the PR cannot stand merged with one. Baseline moves are
   reported with direction but do not block in this mode (the reviewer
   applies #11268-3 on unjustified loosening; the output names the move).
6. (#13637) The API's file list is base-tip -> head, so a branch that merged
   ``main`` gets ``main``'s own changes attributed to it (measured on #13601:
   04-7 showed ``+2708/-2708`` although the PR did not touch it). Files the
   head already agrees with main on are subtracted from the effective list
   and reported separately ("dont M charriés d'une base vieille de X") --
   the perimeter is the PR's OWN contribution. ``is_pr_own_file`` exposes the
   predicate for the collision checks that re-implement it by hand.

Exit codes
----------
0 = perimeter reported, assertion (if any) consistent, no unjustified
    loosening detected.
1 = assertion mismatch, unnamed workflow under an exclusivity claim, or a
   LOOSEN move without ``--baseline-justified`` (the reviewer must either
   write the justification in the PR or post CHANGES_REQUESTED).
2 = gh/API error (missing PR, network...). Never silently pass: a perimeter
   check that succeeds when it could not look is the original defect again.

Usage
-----
    python scripts/check_pr_perimeter.py 11334
    python scripts/check_pr_perimeter.py 11227 --assert "2 fichiers twins uniquement"
    python scripts/check_pr_perimeter.py <PR#> --scan-thread
    python scripts/check_pr_perimeter.py <PR#> --baseline-justified "accepted debt, see #N"

The pure core (assertion checking, baseline parsing, perimeter extraction) is
unit-tested without network in ``scripts/tests/test_check_pr_perimeter.py``;
the gh wiring is exercised on real PRs (see the PR that introduced this file).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
import unicodedata
from dataclasses import dataclass, field
from typing import Optional

# #26364 (tranche T7) : la COUCHE DE DECISION de la confrontation
# d'assertion (le compte revendique, la somme additive, la voie en mots, la
# frontiere d'exclusivite, la forme des messages) sort dans
# `scripts/ci/pr_perimeter_assertion.py` : l'organe ne doit pas grossir
# (cliquet de taille `scripts/ci/script_size_ceilings.d/`).
try:
    import pr_perimeter_assertion
except ImportError:  # meme shim que nit_markers (tests hors scripts/ci/)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import pr_perimeter_assertion

# Le vocabulaire et les predicats que la couche de decision partage avec
# l'organe sont RELUS ici, depuis le module pur : une seule definition, deux
# consommateurs -- jamais deux copies qui divergeraient. Les re-exports
# marques F401 sont la compatibilite de surface (la suite de tests
# existante atteint ces symboles par l'organe) ; les predicats que seul le
# module des candidats consomme ne sont plus importes ici.
from pr_perimeter_assertion import (  # noqa: E402
    COMPARISON_PREFIX,  # noqa: F401
    COUNT_CLAIM,  # noqa: F401
    WORKFLOW_PREFIX,
    WORD_FORM_TRIGGERS,  # noqa: F401
    _additive_line_sum,  # noqa: F401
    _count_is_exempt,  # noqa: F401
    _has_exclusivity,  # noqa: F401
    _has_strong_scope,  # noqa: F401
    _word_form_count,  # noqa: F401
    _word_form_is_indef_non_pr_subject,  # noqa: F401
)

# #31348 : le MASQUE des rubriques exclues (`_EXCLUDED_SCOPE_HEADING`,
# `_strip_closed_inline_comments`, `_mask_excluded_sections`) et le
# detecteur de fence dont il depend (`_fence_line_indices`) sortent dans
# `scripts/ci/pr_perimeter_mask.py` : le cliquet de taille
# `scripts/ci/script_size_ceilings.d/` redevient un signal utile.
#
# Le masque est RELU ici, depuis le module pur : une seule definition, deux
# consommateurs -- jamais deux copies qui divergeraient.
try:
    from pr_perimeter_mask import (  # noqa: E402
        _fence_line_indices,
        _mask_excluded_sections,
        # re-export : la suite de tests atteint le helper par l'organe.
        _strip_closed_inline_comments,  # noqa: F401
    )
except ImportError:  # meme shim que pr_perimeter_assertion (tests hors scripts/ci/)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    from pr_perimeter_mask import (  # noqa: E402
        _fence_line_indices,
        _mask_excluded_sections,
        _strip_closed_inline_comments,  # noqa: F401
    )

# #26364 (tranche T7) : la COUCHE DE DECISION du CANAL sort dans
# `scripts/ci/pr_perimeter_signal.py` -- le BLOQUANT ou le SIGNAL de chaque
# probleme (#11648, #11985, #13946), le reglement de la NON-MESURE (#14292),
# le CODE DE SORTIE et la FORME du rapport. L'organe ne decide plus : il
# mesure (reseau), confront (module pur) et imprime.
try:
    import pr_perimeter_signal
except ImportError:  # meme shim que pr_perimeter_mask (tests hors scripts/ci/)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import pr_perimeter_signal

# Les symboles de la decision sont RELUS ici, depuis le module pur : une
# seule definition, deux consommateurs -- jamais deux copies qui
# divergeraient. Les trois re-exports sont la compatibilite de surface
# (la suite de tests existante atteint ces symboles par l'organe).
from pr_perimeter_signal import (  # noqa: E402
    COUNT_MISMATCH_PREFIX,  # noqa: F401
    _format_signal_explanation,  # noqa: F401
    _is_downgradable_mismatch as is_downgradable_mismatch,  # noqa: F401
    _unmeasurable_reason as unmeasurable_perimeter,  # noqa: F401
)

# #26364 (tranche T7) : la COUCHE DE DECISION des CANDIDATS sort dans
# `scripts/ci/pr_perimeter_candidates.py` -- l'EXTRACTION des
# revendications de perimetre (le compte annonce, le marqueur
# d'exclusivite et ses formes citees), le CONTEXTE qui les accompagne
# (paragraphe #13335, bloc #13791), l'INCIDENTALITE d'un compte
# (#11712), la SUPERSESSION des revisions (#11648-b1), la REGLE #11985 et
# l'ouverture de fence orpheline (#11678, #11723). L'organe ne fait plus
# que RELIRE ces symboles : une seule definition, deux consommateurs.
try:
    from pr_perimeter_candidates import (  # noqa: E402
        Candidate,
        select_candidates,
        # re-export : la suite de tests existante atteint ces symboles par
        # l'organe.
        _count_is_incidental,  # noqa: F401
        _extract_line_candidates,  # noqa: F401
        _is_incidental_assertion,  # noqa: F401
        _paragraph_block,  # noqa: F401
        _paragraph_prefix,  # noqa: F401
        extract_perimeter_assertions,  # noqa: F401
        extract_perimeter_assertions_with_block,  # noqa: F401
        extract_perimeter_assertions_with_context,  # noqa: F401
    )
except ImportError:  # meme shim que pr_perimeter_signal (tests hors scripts/ci/)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    from pr_perimeter_candidates import (  # noqa: E402
        Candidate,
        select_candidates,
        _count_is_incidental,  # noqa: F401
        _extract_line_candidates,  # noqa: F401
        _is_incidental_assertion,  # noqa: F401
        _paragraph_block,  # noqa: F401
        _paragraph_prefix,  # noqa: F401
        extract_perimeter_assertions,  # noqa: F401
        extract_perimeter_assertions_with_block,  # noqa: F401
        extract_perimeter_assertions_with_context,  # noqa: F401
    )


# Keys whose direction is known by construction. value: "lower" means a lower
# number is tighter (sorry-baseline: accepting MORE sorries = looser);
# "higher" means a higher number is tighter (a density floor).
KNOWN_BASELINE_KEYS: dict[str, str] = {
    "sorry-baseline": "lower",
    "DENSITY_THRESHOLD": "higher",
}

# Generic safety net: any other line that looks like a tunable gate knob and
# carries a number is reported for the reviewer to qualify by hand. NB: no
# leading \b on the alternatives — `_cap` sits mid-word (`parallel_cap:`) and
# `_` is itself a word char, so a leading boundary can never match there.
GENERIC_KNOB = re.compile(r"(?i)(baseline|threshold|ratchet|_cap\b|\bcap\b)")


@dataclass
class BaselineMove:
    file: str
    key: str
    old: Optional[int]
    new: Optional[int]
    direction: str  # TIGHTEN | LOOSEN | DIRECTION-A-QUALIFIER

    def render(self) -> str:
        rng = f"{self.old} -> {self.new}" if (self.old is not None and self.new is not None) else (
            f"{self.old} -> (absent)" if self.old is not None else f"(absent) -> {self.new}"
        )
        return f"  {self.file}: {self.key} = {rng}  [{self.direction}]"


@dataclass
class Report:
    files: list[dict] = field(default_factory=list)
    moves: list[BaselineMove] = field(default_factory=list)
    problems: list[str] = field(default_factory=list)
    # #13637: files the API attributes to the PR but that main itself changed
    # and the branch merged -- NOT the PR's own work. They are subtracted from
    # `files` (the effective perimeter) and named separately so a cardinal that
    # changes is explained, not silently masked.
    carried: Optional["CarriedNote"] = None


@dataclass
class CarriedNote:
    """#13637: partition of the API file list between the PR's own contribution
    and files carried from a stale main the branch merged.

    ``propres`` is what the PR actually changes; ``charries`` is what the API
    reports but the head already agrees with main on. ``base_age_hours`` is the
    age of the branch's divergence point from main (stale-base indicator, None
    when unresolvable).
    """

    propres: list[dict] = field(default_factory=list)
    charries: list[dict] = field(default_factory=list)
    base_age_hours: Optional[int] = None


def partition_propres(files: list[dict], carried_paths: set[str]) -> tuple[list[dict], list[dict]]:
    """#13637: partition ``files`` (the API list) into the PR's own contributions
    and the carried files. Pure -- ``carried_paths`` is the set of paths already
    classified by the caller (``_classify_carried``). Order-preserving: a
    rounding of the perimeter reorders nothing, so diff-reading reviewers keep
    their anchors.
    """
    propres: list[dict] = []
    charries: list[dict] = []
    for f in files:
        (charries if f.get("path") in carried_paths else propres).append(f)
    return propres, charries


def extract_baseline_moves(diff_text: str) -> list[BaselineMove]:
    """Parse a unified diff into baseline moves.

    Works per-file section (``diff --git a/X b/Y`` header), pairing removed
    and added lines that carry the same key. Kept deliberately line-based:
    baseline knobs are single-line assignments in both yml and py.
    """
    moves: list[BaselineMove] = []
    current_file = ""
    per_file: dict[str, dict[str, list[int]]] = {}

    for line in diff_text.splitlines():
        m = re.match(r'^diff --git a/(.+?) b/(.+)$', line)
        if m:
            current_file = m.group(2)
            continue
        if line.startswith(("+++", "---")) or not line.startswith(("+", "-")):
            continue
        sign = "+" if line.startswith("+") else "-"
        content = line[1:]
        for key, _direction in KNOWN_BASELINE_KEYS.items():
            km = re.search(re.escape(key) + r'[^\d]*(\d+)', content)
            if not km:
                continue
            bucket = per_file.setdefault(current_file, {}).setdefault(key, [])
            bucket.append((sign, int(km.group(1))))
        # generic knob net (unknown direction), only for lines NOT already a known key
        if not any(k in content for k in KNOWN_BASELINE_KEYS) and GENERIC_KNOB.search(content):
            gm = re.search(r'(\d+)', content)
            if gm:
                bucket = per_file.setdefault(current_file, {}).setdefault(
                    f"(generic) ligne: {content.strip()[:70]}", []
                )
                bucket.append((sign, int(gm.group(1))))

    for file, keys in per_file.items():
        for key, entries in keys.items():
            removed = [v for s, v in entries if s == "-"]
            added = [v for s, v in entries if s == "+"]
            known = key in KNOWN_BASELINE_KEYS and not key.startswith("(generic)")
            if removed and added:
                old, new = removed[0], added[0]
                if not known:
                    direction = "DIRECTION-A-QUALIFIER"
                elif KNOWN_BASELINE_KEYS[key] == "lower":
                    direction = "TIGHTEN" if new < old else ("LOOSEN" if new > old else "NO-CHANGE")
                else:
                    direction = "TIGHTEN" if new > old else ("LOOSEN" if new < old else "NO-CHANGE")
                moves.append(BaselineMove(file, key, old, new, direction))
            elif removed and not added:
                # a baseline line deleted without replacement: the gate is gone
                moves.append(BaselineMove(file, key, removed[0], None, "LOOSEN" if known else "DIRECTION-A-QUALIFIER"))
            elif added and not removed:
                moves.append(BaselineMove(file, key, None, added[0], "TIGHTEN" if known else "DIRECTION-A-QUALIFIER"))
    return moves


def check_assertion(
    files: list[dict], assertion: str, block: str = "", body_hint: str = ""
) -> list[str]:
    """Confront a perimeter assertion with the effective file list.

    #26364 (tranche T7) : la DECISION vit dans
    `scripts/ci/pr_perimeter_assertion.py` -- le compte revendique, la somme
    additive, la voie en mots, la frontiere d'exclusivite et la forme des
    messages. Cette fonction n'en est plus que le point d'entree : elle
    passe les memes arguments et rend les memes messages, octet pour octet.
    """
    return pr_perimeter_assertion.evaluate_assertion(
        files, assertion, block, body_hint
    )


def _check_unterminated_fence(text: str) -> bool:
    """Return True iff a fence was opened but never closed before EOF.

    CommonMark renders an unterminated fence to EOF, which is correct
    behaviour at the rendering layer. Downstream of the perimeter scan, it
    is a silent-no-op: every line after the orphan opener is excluded from
    candidacy, and the gate becomes a no-op for the rest of the body. Issue
    #11678 makes this distinction visible: "no candidates found" is no
    longer indistinguishable from "no candidates read". This wraps
    `_fence_line_indices` and discards the index set AND the opener line
    (#11723), keeping the boolean for callers that only need "is there an
    orphan" -- callers that need to localize it read `_fence_line_indices`
    directly.
    """
    _, unterminated = _fence_line_indices(text)
    return unterminated is not None


def _render_carried_note(carried: Optional[CarriedNote]) -> list[str]:
    """#13637 step 1+3: explain the subtracted carried files and surface the
    stale-base signal. A cardinal that changes must say WHY, not move silently
    -- otherwise the defect is displaced, not closed. The stale-base note is
    free signal: API count − propre count is a more direct stale-base indicator
    than `base-stale-14d`."""
    if carried is None or not carried.charries:
        return []
    m = len(carried.charries)
    age = carried.base_age_hours
    if age is not None:
        age_txt = f"~{age} h" if age < 48 else f"~{age // 24} j"
        note = f"  — dont {m} charrié(s) d'une base vieille de {age_txt}, non compté(s)"
    else:
        note = f"  — dont {m} charrié(s) de main, non compté(s)"
    lines = [note]
    lines.append(
        "  — charrié(s) de main (la tête est déjà d'accord avec main, la PR ne les "
        "modifie pas) : " + ", ".join(f["path"] for f in carried.charries)
    )
    lines.append(
        "  -> STALE-BASE : l'écart liste API − périmètre propre ("
        f"{m}) signale une base en retard sur un main actif ; la liste effective "
        "ci-dessus ne compte que les fichiers que la PR modifie réellement."
    )
    return lines


def format_report(report: Report, assertion: Optional[str], carried: Optional[CarriedNote] = None) -> str:
    # Default to the field the report carries; an explicit override lets callers
    # display a partition they computed themselves (e.g. in tests).
    if carried is None:
        carried = report.carried
    lines = []
    head = f"Périmètre effectif : {len(report.files)} fichier(s)"
    lines.append(head)
    lines.extend(_render_carried_note(carried))
    for f in sorted(report.files, key=lambda x: x["path"]):
        lines.append(f"  {f.get('additions', '?')}+/{f.get('deletions', '?')}-  {f['path']}")
    wf = [f for f in report.files if f["path"].startswith(WORKFLOW_PREFIX)]
    lines.append("")
    if wf:
        lines.append("WORKFLOWS CI TOUCHÉS (s'appliquent à toutes les PRs suivantes) :")
        for f in wf:
            lines.append(f"  - {f['path']}")
    else:
        lines.append("Workflows CI touchés : aucun.")
    lines.append("")
    if report.moves:
        lines.append("MOUVEMENTS DE BASELINE / SEUIL :")
        lines.extend(m.render() for m in report.moves)
    else:
        lines.append("Mouvements de baseline/seuil : aucun.")
    if assertion:
        lines.append("")
        lines.append(f"Assertion confrontée : « {assertion} »")
        if report.problems:
            lines.append("ÉCARTS :")
            lines.extend(f"  !! {p}" for p in report.problems)
        else:
            lines.append("Assertion cohérente avec la liste effective.")
    return "\n".join(lines)


def _run_gh_rc(args: list[str]) -> tuple[int, str, str]:
    """Run ``gh`` and return ``(returncode, stdout, stderr)`` without exiting.

    Callers that must inspect a failure (rather than lose the guard to it)
    use this; ``_run_gh`` keeps the fail-closed past behaviour for everything
    else.
    """
    gh = shutil.which("gh")
    if not gh:
        print("gh introuvable", file=sys.stderr)
        sys.exit(2)
    proc = subprocess.run(
        [gh, *args], capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    return proc.returncode, proc.stdout, proc.stderr


# Signatures of a TRANSIENT, positively recognised `gh` transport failure.
#
# The budget is shared by account, so a fleet burst exhausts it for every
# caller at once (measured 2026-09-21: four `perimeter review guard` runs on
# four distinct heads in three hours, all refused). `#17229` measured the
# `user ID` spelling and the `installation` one, this file's runs the
# `site ID installation` one -- one regex covers the three.
#
# NARROW ON PURPOSE. Only a recognised signature downgrades; any other `gh`
# failure stays fail-closed (exit 2). A guard that downgrades on "something
# went wrong" is indistinguishable from a disarmed guard.
_TRANSIENT_GH_SIGNATURES = (
    re.compile(r"API rate limit (?:already )?exceeded", re.IGNORECASE),
)


def _is_transient_gh_failure(stderr: str) -> bool:
    """True when ``stderr`` PROVES a transient transport failure.

    Proves, not suspects: an unrecognised failure must not downgrade, or the
    fail-closed contract documented on ``_run_gh_rc`` silently disappears.
    """
    return any(p.search(stderr or "") for p in _TRANSIENT_GH_SIGNATURES)


# Signature of a `gh` RENDERING refusal -- NOT a transport failure.
#
# Newer `gh` refuses to PRINT a diff whose payload carries terminal escape
# sequences ("the diff contains terminal escape sequences; pass
# --allow-escape-sequences to output it anyway"). One committed artefact
# carrying ANSI colour codes is enough to trigger it -- measured 2026-10-29
# on #22341: 11 ESC bytes in the diff, all of them from a captured CI log
# (`scripts/results/3d_enveloppe_8go/traces/3d02-enveloppe.log`, a raw
# papermill trace kept as evidence).
#
# The refusal is a limit of the RENDERER: the diff exists, GitHub computes
# it, and the very same bytes are readable over a transport that has no
# renderer. Treating that refusal like an unreadable PR made the guard
# answer "PERIMETRE NON MESURABLE" on a PR whose perimeter it could read
# perfectly well -- an UNKNOWN verdict produced by a PRINTING limit.
#
# NARROW ON PURPOSE, like the transient signatures above: only this
# recognised signature opens a fallback transport. Every other `gh pr diff`
# failure stays fail-closed (exit 2).
_ESCAPE_SEQUENCE_GH_SIGNATURE = re.compile(
    r"contains terminal escape sequences", re.IGNORECASE
)


# Signature of a `gh pr diff` SIZE refusal -- the sibling of the 300-FILE cap
# handled in `_pr_diff_text` (#14911), on the SIZE axis.
#
# GitHub refuses to COMPUTE a diff that exceeds its size budget and answers
# `HTTP 406: PullRequest.diff too_large` -- measured 2026-11-07 on #24992, whose
# full patch was 20 988 lines, over the 20 000-line budget of the REST diff.
#
# The two caps were treated ASYMMETRICALLY: the file-count cap returned an
# empty diff + a warning (the guard continued), the size cap fell through to
# `sys.exit(2)` ("PERIMETRE NON MESURABLE") -- so the guard LOST a measurement
# it could make by another route. The blocking perimeter checks read the
# paginated `/pulls/<pr>/files` list, which carries no size cap; the unified
# diff only serves baseline-move detection, which is ADVISORY (it never blocks
# in `--scan-thread`, the CI wiring). Losing it costs the reader one line of
# context, not a verdict.
#
# NARROW ON PURPOSE, like its siblings: only these recognised signatures
# degrade to an empty diff. Every other `gh pr diff` failure stays
# fail-closed (exit 2).
_DIFF_SIZE_CAP_SIGNATURES = (
    "too_large",
    "diff too large",
    "diff is too large",
    "exceeded the maximum diff size",
)


# Signature of a `gh pr diff` COMPUTATION refusal -- the third member of the
# family, after the 300-FILE cap (#14911) and the SIZE cap (#25085).
#
# GitHub declines to COMPUTE the diff at all and answers
# `HTTP 422: Server Error: Sorry, this diff is taking too long to generate`,
# with `PullRequest.diff not_available` in the payload -- measured 2026-11-27
# on #28393 (97 files, 30 audio notebooks renamed, base64 outputs sitting on
# single lines of 850 KB to 3.84 MB; blobs up to 23.5 MB). The SAME command
# surfaces under a second spelling on a runner (`stream error: stream ID 3;
# CANCEL; received from peer`): three attempts, two heads, same refusal, so a
# mere re-run does not lift it.
#
# The refusal says nothing about the PERIMETER: `GET /pulls/N/files` returned
# all 97 files in 0.9 s while the diff was still refused. The blocking
# perimeter checks read that paginated list; the unified diff only serves the
# baseline-move detection, which is ADVISORY in `--scan-thread` (the CI
# wiring, l.2876). So the guard degrades exactly like its two siblings instead
# of answering "PERIMETRE NON MESURABLE" on a PR whose perimeter it reads
# perfectly well.
#
# The TRANSPORT spelling is deliberately NOT recognised: `stream error ...
# CANCEL; received from peer` names the stream that closed, not the failure
# that closed it -- it can carry this refusal or another one, and recognising
# it would widen the net past what was measured.
_DIFF_TIME_CAP_SIGNATURES = (
    "is taking too long to generate",
    "PullRequest.diff not_available",
)


def _exit_unmeasurable(reason: str) -> None:
    """Exit with the non-measurable verdict, mirroring ``#14292``.

    An unreadable PR is the ABSENCE of measurement, not a measurement of
    zero: confronting a body count against a read that never happened can
    only fabricate a verdict. ``#14576`` ratified exactly this consequence
    for the EMPTY-list cause (verdict named, exit 0, detection kept visible);
    a refused read is the same absence by a different cause, so it takes the
    same consequence. Printing it as "your assertion contradicts your files"
    (what the workflow wrapper used to do with any non-zero code) sends the
    author to debug a defect that was never measured.
    """
    print("")
    print(f"PERIMETRE NON MESURABLE: {reason}")
    print("  -> verdict UNKNOWN, pas une contradiction de perimetre ;")
    print("     aucune assertion n'a ete confrontee (lecture refusee).")
    sys.exit(0)


def _run_gh(args: list[str]) -> str:
    rc, stdout, stderr = _run_gh_rc(args)
    if rc != 0:
        print(f"gh error: {stderr.strip()[:400]}", file=sys.stderr)
        if _is_transient_gh_failure(stderr):
            _exit_unmeasurable(
                "le budget d'API GitHub est epuise (lecture refusee, "
                "aucune mesure effectuee)"
            )
        sys.exit(2)
    return stdout


def _pr_diff_text(pr: int) -> str:
    """The PR unified diff, for baseline-move detection only.

    ``gh pr diff`` asks GitHub to compute the whole diff, which is capped at
    300 files (HTTP 406) -- a hard crash on legitimate large PRs such as a
    data migration that touches >1000 registry files (#14911). Baseline moves
    are ADVISORY (they never block in ``--scan-thread``, the CI wiring): when
    the diff is unavailable because of the size cap we return an empty diff
    (moves == []) and warn -- the blocking perimeter checks run off the
    paginated ``/pulls/<pr>/files`` list, which has no such cap and is
    unaffected. Any other ``gh pr diff`` failure stays fail-closed.

    The SIZE cap is the sibling of the file-count cap, and is degraded the same
    way (#25085): GitHub refuses to compute a diff beyond its size budget
    (``HTTP 406: PullRequest.diff too_large`` -- measured 2026-11-07 on
    #24992, 20 988 lines), and the guard used to answer "PERIMETRE NON
    MESURABLE" on a PR whose perimeter it could read perfectly well through
    the paginated file list. Only the advisory baseline-move detection is lost,
    and the warning says so.

    The COMPUTATION refusal is the third member of the family, degraded the
    same way (#28874): GitHub declines to compute the diff at all and answers
    ``HTTP 422: this diff is taking too long to generate`` /
    ``PullRequest.diff not_available`` -- measured 2026-11-27 on #28393, where
    ``/pulls/28393/files`` returned all 97 files in 0.9 s. A re-run does not
    lift it (three attempts, two heads). Its transport-level spelling
    (``stream error ... CANCEL``) is left unrecognised on purpose: see
    ``_DIFF_TIME_CAP_SIGNATURES``.

    One failure is a RENDERING refusal, not an unreadable diff: a payload
    carrying terminal escape sequences (ANSI colour codes inside a committed
    artefact -- measured 2026-10-29 on #22341). The bytes are readable over a
    transport that has no renderer, so the measurement is retried there
    instead of being declared impossible (#22341).
    """
    rc, stdout, stderr = _run_gh_rc(["pr", "diff", str(pr)])
    if rc == 0:
        return stdout
    if "maximum number of files" in (stderr or ""):
        print(
            f"::warning::gh pr diff {pr} indisponible (diff > 300 fichiers) : "
            "detection des baseline-moves retractee a vide ; le perimetre est lu "
            f"via /pulls/{pr}/files pagine (sans ce plafond).",
            file=sys.stderr,
        )
        return ""
    if any(sig in (stderr or "") for sig in _DIFF_SIZE_CAP_SIGNATURES):
        print(
            f"::warning::gh pr diff {pr} indisponible (diff au-dela du plafond de "
            "TAILLE de l'API) : detection des baseline-moves retractee a vide ; "
            f"le perimetre est lu via /pulls/{pr}/files pagine (sans ce plafond).",
            file=sys.stderr,
        )
        return ""
    if any(sig in (stderr or "") for sig in _DIFF_TIME_CAP_SIGNATURES):
        print(
            f"::warning::gh pr diff {pr} indisponible (GitHub a refuse de "
            "CALCULER le diff) : detection des baseline-moves retractee a vide ; "
            f"le perimetre est lu via /pulls/{pr}/files pagine (la liste des "
            "fichiers reste lisible et sans ce plafond).",
            file=sys.stderr,
        )
        return ""
    if _ESCAPE_SEQUENCE_GH_SIGNATURE.search(stderr or ""):
        diff = _pr_diff_text_without_renderer(pr)
        if diff is not None:
            print(
                f"::warning::gh pr diff {pr} refuse d'imprimer un diff porte par des "
                "sequences d'echappement ; diff relu par un transport sans rendu.",
                file=sys.stderr,
            )
            return diff
    print(f"gh error: {(stderr or '').strip()[:400]}", file=sys.stderr)
    if _is_transient_gh_failure(stderr):
        _exit_unmeasurable(
            "le budget d'API GitHub est epuise pendant la lecture du diff "
            "(aucune mesure effectuee)"
        )
    sys.exit(2)


def _pr_diff_text_without_renderer(pr: int) -> Optional[str]:
    """The same unified diff, over transports that have NO renderer.

    Two of them, in order:

    1. ``gh pr diff --allow-escape-sequences`` -- the flag newer ``gh``
       offers for exactly this refusal. Older ``gh`` does not know it and
       answers "unknown flag", which is a miss, not a failure.
    2. ``gh api repos/<owner>/<repo>/pulls/<pr>`` with the diff Accept
       header -- the raw unified diff, no ``pr diff`` renderer.

       Whether THAT transport needs ``--allow-escape-sequences`` depends
       on the ``gh`` version, and both cases are measured (2026-10-29,
       #22341) rather than assumed:

       - ``gh`` 2.102.0 (new, the CI runner): refuses the API call too
         ("the response contains terminal escape sequences; pass
         --allow-escape-sequences to output it anyway") and honours the
         same flag -- with it, rc=0 and a diff byte-identical to
         transport 1;
       - ``gh`` 2.83.2 (old): does NOT know the flag ("unknown flag"),
         but does NOT refuse either -- the flag-less API call returns
         rc=0 with the 69 672-byte diff and its 11 ESC bytes.

       So the flag is tried FIRST (new ``gh``), and the flag-less call
       is the fallback for an old ``gh`` that answers "unknown flag" --
       a MISS, not a failure, exactly like transport 1.

    Returns None when every transport misses: the caller then keeps the
    fail-closed verdict (exit 2) it would have had without this function.
    """
    attempts = [["pr", "diff", "--allow-escape-sequences", str(pr)]]
    try:
        repo = json.loads(
            _run_gh(["repo", "view", "--json", "nameWithOwner"])
        )["nameWithOwner"]
    except (SystemExit, ValueError, KeyError, TypeError):
        repo = None
    if repo:
        api_base = [
            "api",
            f"repos/{repo}/pulls/{pr}",
            "-H",
            "Accept: application/vnd.github.v3.diff",
        ]
        attempts.append([*api_base, "--allow-escape-sequences"])
        attempts.append(list(api_base))
    for args in attempts:
        rc, stdout, stderr = _run_gh_rc(args)
        if rc == 0:
            return stdout
        print(
            f"gh error ({' '.join(args[:3])}): {(stderr or '').strip()[:200]}",
            file=sys.stderr,
        )
    return None


def _normalize_rest_files(items: list[dict]) -> list[dict]:
    """Map REST pulls/files items onto the ``path``/``additions``/``deletions``
    shape the rest of the guard reads (``gh pr view --json files`` field names)."""
    return [
        {
            "path": it.get("filename"),
            "additions": it.get("additions"),
            "deletions": it.get("deletions"),
        }
        for it in (items or [])
    ]


def _branch_ref_exists(ref: str) -> bool:
    """True when ``ref`` (e.g. ``origin/main``) resolves locally."""
    proc = subprocess.run(
        ["git", "rev-parse", "--verify", "--quiet", ref],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    return proc.returncode == 0


def _pr_head_sha(pr: int) -> Optional[str]:
    try:
        return json.loads(_run_gh(["pr", "view", str(pr), "--json", "headRefOid"]))["headRefOid"]
    except SystemExit:
        return None


def _pr_base_ref(pr: int) -> Optional[str]:
    try:
        return json.loads(_run_gh(["pr", "view", str(pr), "--json", "baseRefName"]))["baseRefName"]
    except SystemExit:
        return None


def _resolve_base_pair(pr: int) -> tuple[Optional[str], Optional[str]]:
    """Return (head_sha, base_ref) or (None, None). ``base_ref`` is the local
    ``origin/<baseRefName>``, fetched if the checkout lacks it (a PR runner
    checks out the merge ref but may not have the base branch fetched)."""
    head = _pr_head_sha(pr)
    base = _pr_base_ref(pr)
    if not head or not base:
        return None, None
    ref = f"origin/{base}"
    if not _branch_ref_exists(ref):
        subprocess.run(
            ["git", "fetch", "origin", base],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if not _branch_ref_exists(ref):
            return None, None
    return head, ref


def _base_age_hours(base_ref: str, head: str) -> Optional[int]:
    """Age in whole hours of the branch's divergence point from main (the
    merge-base date). None when unresolvable -- the carried note then omits the
    age rather than inventing one."""
    mb = subprocess.run(
        ["git", "merge-base", base_ref, head],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if mb.returncode != 0 or not mb.stdout.strip():
        return None
    d = subprocess.run(
        ["git", "show", "-s", "--format=%ct", mb.stdout.strip()],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if d.returncode != 0 or not d.stdout.strip():
        return None
    try:
        ts = int(d.stdout.strip())
    except ValueError:
        return None
    return max(0, (int(time.time()) - ts)) // 3600


def _decode_nul_paths(raw: bytes) -> set[str]:
    """Decode ``git ... --name-only -z`` output without quotePath escaping.

    Git's line-oriented output quotes non-ASCII paths when ``core.quotePath`` is
    enabled (the Linux default). Comparing those escaped lines with UTF-8 paths
    returned by the GitHub API wrongly classifies the files as carried from
    main. NUL-delimited output preserves the path bytes; invalid UTF-8 is an
    error so the caller can retain every API path via its fail-safe.
    """
    if not raw:
        return set()
    return {
        item.decode("utf-8")
        for item in raw.split(b"\0")
        if item
    }


# #28843 : Windows borne la ligne de commande de CreateProcess a 32 767
# caracteres. Au-dela, Popen leve OSError (WinError 206) AVANT tout code de
# retour : la liste des chemins d'une PR de renommage (~360 fichiers suffisent,
# mesuree a 46 718 caracteres sur 508 chemins) rendait donc l'organe inutilisable
# sur un siege Windows. Budget sous la limite, avec la marge des prefixes.
_PATHSPEC_BUDGET_WINDOWS = 30_000
_DIFF_PATHSPEC_PREFIX = ["git", "diff", "--name-only", "-z"]


def _chunk_pathspecs(base_ref: str, head: str, paths: list[str], budget: int) -> list[list[str]]:
    """#28843: split ``paths`` into chunks whose command line stays under ``budget``.

    ``subprocess.list2cmdline`` is the function ``Popen`` applies itself on
    Windows, so the measured length is the one the kernel sees. A single path
    longer than the budget stays alone in its chunk: the caller's ``OSError``
    fail-safe then covers it rather than silently dropping it.
    """
    prefix = _DIFF_PATHSPEC_PREFIX + [base_ref, head, "--"]
    chunks: list[list[str]] = []
    current: list[str] = []
    for path in paths:
        if current and len(subprocess.list2cmdline(prefix + current + [path])) > budget:
            chunks.append(current)
            current = [path]
        else:
            current.append(path)
    if current:
        chunks.append(current)
    return chunks


def _changed_paths(base_ref: str, head: str, paths: list[str]) -> Optional[set[str]]:
    """#28843: union of ``git diff --name-only -z`` over command-line-sized chunks.

    None on any failure (git error, ``OSError`` from an over-long command line,
    undecodable output) so the caller keeps its documented fail-safe.
    """
    if sys.platform == "win32":
        chunks = _chunk_pathspecs(base_ref, head, paths, _PATHSPEC_BUDGET_WINDOWS)
    else:
        chunks = [paths]
    changed: set[str] = set()
    try:
        for chunk in chunks:
            proc = subprocess.run(
                _DIFF_PATHSPEC_PREFIX + [base_ref, head, "--"] + chunk,
                capture_output=True,
            )
            if proc.returncode != 0:
                return None
            changed |= _decode_nul_paths(proc.stdout)
    except (OSError, UnicodeDecodeError):
        return None
    return changed


def _classify_carried(pr: int, files: list[dict]) -> CarriedNote:
    """#13637: partition ``files`` (the API list) into the PR's own contribution
    and the carried files.

    GitHub's ``/pulls/N/files`` diffs the base tip -> head, so a branch that
    merged ``main`` has ``main``'s own changes attributed to it (#13601: 04-7
    showed as ``+2708/-2708`` although the PR did not touch it). A file is the
    PR's OWN work iff the head differs from main on it; ``git diff
    origin/<base> <head> -- p`` empty => carried.

    Fail-safe: on any resolution failure (base ref unfetchable, head unknown,
    git error, ``OSError`` raised by an over-long command line) returns an
    empty ``charries`` -- no file is ever wrongly excluded, the fallback is the
    pre-fix behaviour. The pathspec list is chunked on Windows so that a large
    PR is measured instead of falling back (#28843).
    """
    if not files:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    head, base_ref = _resolve_base_pair(pr)
    if not head:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    api_paths = sorted({f["path"] for f in files if f.get("path")})
    if not api_paths:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    changed = _changed_paths(base_ref, head, api_paths)
    if changed is None:
        return CarriedNote(propres=files, charries=[], base_age_hours=None)
    carried = set(api_paths) - changed
    propres, charries = partition_propres(files, carried)
    return CarriedNote(
        propres=propres, charries=charries, base_age_hours=_base_age_hours(base_ref, head)
    )


def is_pr_own_file(pr: int, path: str, head: Optional[str] = None, base_ref: str = "origin/main") -> Optional[bool]:
    """#13637 step 2: the exposed callable predicate.

    True when ``path`` is the PR's OWN contribution (the head differs from main
    on it); False when carried (the head already agrees with main -- main
    changed it and the branch merged it); None when the predicate cannot be
    resolved. This is what collision checks re-implement by hand on
    ``--json files`` today; call this instead.
    """
    if head is None:
        head = _pr_head_sha(pr)
    if head is None:
        return None
    if not _branch_ref_exists(base_ref):
        refreshed = _resolve_base_pair(pr)
        if parsed := refreshed[1]:
            base_ref = parsed
        else:
            return None
    proc = subprocess.run(
        ["git", "diff", "--quiet", base_ref, head, "--", path],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode == 1:
        return True
    if proc.returncode == 0:
        return False
    return None


def fetch_report(pr: int) -> Report:
    # ``gh pr view --json files`` caps at 100 entries (single page), so the
    # guard used to confront bodies against a TRUNCATED list on >100-file PRs:
    # #13357 carries 148 real files, the capped list read 100, and the honest
    # body count failed against the truncation -- an unwinnable guard. The
    # REST endpoint paginates; ``--paginate`` without ``-q`` merges the pages
    # into one JSON array (same pattern as candidate_delivered.py, #10488).
    repo = json.loads(
        _run_gh(["repo", "view", "--json", "nameWithOwner"])
    )["nameWithOwner"]
    items = json.loads(_run_gh([
        "api", f"repos/{repo}/pulls/{pr}/files", "--paginate",
    ]))
    files = _normalize_rest_files(items)
    # #13637: subtract files carried from a stale main the branch merged. The
    # effective perimeter is the PR's OWN contribution. A cardinal that changes
    # is explained in the rendered output (see _render_carried_note), not
    # silently masked.
    carried = _classify_carried(pr, files)
    if carried.charries:
        files = carried.propres
    diff = _pr_diff_text(pr)
    return Report(files=files, moves=extract_baseline_moves(diff), carried=carried)


def fetch_review_thread(pr: int) -> list[dict]:
    """PR body + top-level review bodies -- the surfaces that carry perimeter assertions.

    Inline review comments are deliberately not scanned (v1): the perimeter
    statement lives in the review body or the PR body. ``gh pr view --json
    reviews`` returns the review objects with body/state/author.

    Each item carries ``source`` -- "body" or "thread" -- which decides whether
    a false assertion BLOCKS or merely SIGNALS (#11648-b2), and ``ts`` so that
    an author's later assertion can supersede their earlier one (#11648-b1).
    """
    meta = json.loads(
        _run_gh(["pr", "view", str(pr), "--json", "body,reviews,author"])
    )
    pr_author = (meta.get("author") or {}).get("login", "pr-author")
    items: list[dict] = [{
        "kind": "PR body",
        "author": pr_author,
        "body": meta.get("body") or "",
        "source": "body",
        "ts": "",
    }]
    for rv in meta.get("reviews") or []:
        items.append({
            "kind": f"review ({rv.get('state')})",
            "author": rv.get("author", {}).get("login", "?"),
            "body": rv.get("body") or "",
            "source": "thread",
            "ts": rv.get("submittedAt") or "",
        })
    return items


def main() -> int:
    ap = argparse.ArgumentParser(description="Perimeter truth-source for PR reviews (#11268)")
    ap.add_argument("pr", type=int, help="PR number")
    ap.add_argument("--assert", dest="assertion", help="draft perimeter assertion to confront")
    ap.add_argument(
        "--scan-thread",
        action="store_true",
        help="scan the PR body + top-level reviews for perimeter assertions and "
             "confront each with the effective file list (the wiring that makes "
             "a false assertion -- #11227's '2 fichiers twins uniquement' -- "
             "impossible to leave unblocked, #11268-4). Baseline moves are "
             "reported with direction but do NOT block here: the output names "
             "them and the reviewer applies CHANGES_REQUESTED on unjustified "
             "loosening.",
    )
    ap.add_argument(
        "--baseline-justified",
        dest="justified",
        help="written justification accepting a LOOSEN move (else exit 1)",
    )
    args = ap.parse_args()

    report = fetch_report(args.pr)
    detected: list[str] = []
    if args.assertion:
        detected.extend(check_assertion(report.files, args.assertion))
    candidates: list[Candidate] = []
    findings: list[tuple[Candidate, list[str]]] = []
    orphan_opener: int | None = None
    if args.scan_thread:
        candidates, body_orphan = select_candidates(
            fetch_review_thread(args.pr), n_files=len(report.files)
        )
        if body_orphan is not None:
            orphan_opener = body_orphan
        for cand in candidates:
            # #13946 : le texte COMPLET du body est passe en `body_hint`
            # pour que le repli « touche N » cherche dans les paragraphes --
            # la declaration du perimetre est souvent dans un paragraphe
            # different de la prevision hors scope. Le repli n'est consulte
            # que lorsque COUNT_CLAIM et la voie en mots echouent apres le
            # filtre hors scope.
            findings.append(
                (
                    cand,
                    check_assertion(
                        report.files,
                        cand.text,
                        block=cand.block,
                        body_hint=cand.body_text,
                    ),
                )
            )

    # #26364 (tranche T7) : la DECISION -- le canal de chaque probleme, le
    # reglement de la non-mesure (#14292), le code de sortie et la forme du
    # rapport -- vit dans `scripts/ci/pr_perimeter_signal.py`. L'organe
    # mesure (reseau), confront (module pur) et imprime.
    verdict = pr_perimeter_signal.decide_verdict(
        detected_problems=detected,
        findings=findings,
        moves=report.moves,
        files=report.files,
        carried=report.carried,
        candidates=candidates,
        orphan_opener=orphan_opener,
        justified=bool(args.justified),
        scan_thread=bool(args.scan_thread),
    )

    report.problems = verdict.report_problems
    print(format_report(report, args.assertion))
    for ligne in verdict.unmeasurable_lines():
        print(ligne)
    for ligne in verdict.signal_lines():
        print(ligne)
    for ligne in verdict.fence_lines():
        print(ligne)
    for ligne in verdict.verdict_lines():
        print(ligne)
    return verdict.exit_code


if __name__ == "__main__":
    sys.exit(main())
