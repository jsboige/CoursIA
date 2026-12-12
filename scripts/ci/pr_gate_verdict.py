#!/usr/bin/env python3
"""La couche de DECISION du verdict de la porte de fusion (#26364, T7).

scripts/pr_gate.py parle au reseau (les lectures gh api), a l'horloge
(time.sleep), au disque (le resume d'etape) et au journal (print). Ce module
ne parle a PERSONNE : il classe des checks DEJA LUS et rend un verdict -- un
code de sortie, une NATURE, un DETAIL -- sans jamais lire l'heure, toucher le
disque ou parler a GitHub.

Ce qui est decide ici
---------------------
* le PLI : le check-run le plus recent par nom de check, avec le repli
  skipped qui ne remplace jamais un verdict reel (#25510, #11869) ;
* le CLASSEMENT des checks en quatre seaux : en vol (pending), rouges (bad),
  verts (ok) et consultatifs (advisory) -- regle 6, #10435, #14976 ;
* les ANNOTATIONS portees par les seaux : la conclusion d'un rouge, la duree
  OBSERVEE d'un check qui n'a jamais conclu (#15905), le couple
  status/conclusion d'un check en vol (#14976) ;
* le VERDICT : le code de sortie, la NATURE du verdict et le DETAIL du
  message -- regle 1, #13510, #11751, #14976, #15693, #15905.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie a la ligne de commande et ne publie rien. pr_gate.main reste le seul
point d'entree, et le seul a parler au reseau, a l'horloge, au disque et au
journal.

Le VOCABULAIRE des formes de verdict (PASS -- , FAIL -- , ...) reste dans
l'organe : c'est lui que le selecteur du balayage
(.github/workflows/pr-gate-stale-sweep.yml) relit dans sa SOURCE. Ce module
ne connait donc que des DETAILS : la FORME, elle, est posee par l'organe qui
rend le verdict.

Ce qui reste dans l'organe
--------------------------
* la LECTURE des checks (GitHub) et la BOUCLE d'attente (horloge) ;
* l'IMPRESSION des advisory et des lignes de journal ;
* le VOCABULAIRE des conclusions (CONCLUSION_OK, CONCLUSION_BAD,
  CONCLUSION_UNCONCLUDED) : l'organe le POSE -- un test l'epingle a sa source
  (scripts/ci/tests/test_always_on_body_split.py) -- et le module l'APPLIQUE.
  Une seule definition, jamais deux.

Le contrat de la porte est INCHANGE : memes arguments, memes codes de sortie,
memes sorties sur les memes entrees.
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from datetime import datetime
from typing import Mapping, Sequence

try:  # #29389 : le plafond declare d'une jambe de matrice se resout par son
    # nom declare (scripts/ci/matrix_legs.py), module PUR lui aussi.
    from matrix_legs import resolve_declared_limit
except ImportError:  # pragma: no cover - meme repli que gh_identity
    try:
        from ci.matrix_legs import resolve_declared_limit
    except ImportError:  # pragma: no cover
        from scripts.ci.matrix_legs import resolve_declared_limit

# Substring that marks a check as advisory (see rule 6). Matched
# case-insensitively anywhere in the check name, because GitHub renders a job as
# "<workflow> / <job>" and the marker sits in the job half. This is the
# convention already in use across .github/workflows -- e.g. "CJK residue
# advisory (label, non-blocking)" -- so no separate registry has to be kept in
# sync with the workflows.
ADVISORY_MARKER = "advisory"


# --- le pli : le check-run le plus recent par nom ---------------------------


def _is_skipped(check: Mapping[str, object]) -> bool:
    """Whether the entry is a SKIPPED job (a job-level guard, a `paths:` filter).

    A skipped job measured NOTHING about the code: it is the absence of a
    verdict, not a verdict. It must therefore never be read as the newest
    opinion about the name it carries (#25510, tranche T-C).
    """
    if str(check.get("conclusion") or "").lower() == "skipped":
        return True
    return str(check.get("status") or "").lower() == "skipped"


def dedupe_latest(checks: Sequence[dict]) -> list[dict]:
    """Keep only the most recent entry per check name.

    GitHub leaves superseded and re-run attempts visible on the same SHA. Judging
    all of them makes a benign concurrency cancellation indistinguishable from a
    real failure. Ordering key is `started_at` then `id`, both monotonic per name;
    entries missing both keep their input order as a last resort.

    THE SKIPPED FALLBACK (#25510, tranche T-C). A `skipped` entry never replaces
    an EARLIER non-skipped entry of the same name, on the same head. A skipped
    job says nothing about the code, and `skipped` counts as a PASS
    (`CONCLUSION_OK`): under a plain latest-wins fold, a job skipped by a
    guard -- a title edit, a `paths:` filter -- emits a `skipped` NEWER than
    the real verdict and would WHITEN a red PR. The failure mode was already
    documented from the other side in
    `scripts/tests/test_pr_gate_edited_trigger.py` (#16624): a job-level guard
    on `edited` emits a verdict-shaped check-run, and under latest-wins that
    is the newest verdict for the name.

    The accepted side effect is fail-closed: after a base change that takes
    the job out of the diff, a red stays displayed until the next push.

    ORDER. The nature of the entry heads the ordering key, so the fold does
    not depend on the order in which the entries arrive: the REST endpoint
    `commits/<sha>/check-runs` returns them from the MOST RECENT to the OLDEST
    (measured on three heads: 31, 53 and 70 runs, decreasing ids), and no
    caller re-sorts them. A fold that kept "the first seen" would therefore
    have kept the skip.

    PREMISE -- the rendered check-run `name` identifies the job uniquely. This
    premise is enforced by `scripts/ci/check_unique_check_run_names.py` and its
    CI guard (workflow `unique-check-run-names-guard.yml`). When the premise
    fails, the fold collapses two distinct workflows' verdicts onto the same
    bucket and the most-recent wins regardless of consequence: a real FAIL
    can be swallowed under a sibling SUCCESS that started later (#11869,
    measured on `cf968dcf`: `notebook-papermill-ratchet` FAILed at 22:12:53Z
    under two sibling successes at 22:08:46Z and 22:13:25Z -- PR gate
    reported PASS). Do NOT extend this function to dedupe by (workflow, name)
    as a substitute for fixing the name collision -- the unit of judgement
    is the JOB, and the job's name must identify it on its own.

    NOTE: the monotonicity premise holds at the check-run level
    (`commits/<sha>/check-runs` — a rerun creates a fresh entry, larger id AND
    started_at), NOT at the `actions/runs` level, where an attempt=2 of an old
    run keeps a smaller id while starting later. dedupe_latest is only fed by
    the former (#11416).
    """
    best: dict[str, tuple[tuple, dict]] = {}
    for index, check in enumerate(checks):
        name = check.get("name") or ""
        # THE SKIPPED FALLBACK (#25510, T-C) : la NATURE est en TETE de la cle.
        # Un `skipped` mesure rien et compte comme un PASS : il ne doit donc
        # jamais remplacer un verdict reel du meme nom. La nature en tete rend
        # le repli INDEPENDANT DE L'ORDRE d'arrivee -- ce qui compte, parce que
        # `commits/<sha>/check-runs` rend les entrees du PLUS RECENT au PLUS
        # ANCIEN (mesure sur 3 tetes : 31, 53 et 70 runs, ids decroissants),
        # alors que les tests historiques fournissaient l'ordre croissant.
        key = (not _is_skipped(check),
               check.get("started_at") or "",
               check.get("id") or 0,
               index)
        current = best.get(name)
        if current is None:
            best[name] = (key, check)
            continue
        if key >= current[0]:
            best[name] = (key, check)
    return [entry[1] for entry in best.values()]


# --- la decision consultative (regle 6) -------------------------------------


def is_advisory(name: str, workflow_name: str = "") -> bool:
    """True when the check declares itself non-blocking by name (rule 6).

    Two signals, both case-insensitive substring matches against the
    ADVISORY_MARKER:

    - the *job* name (`name`) -- the conventional path; ~30 of the
      repository's advisory workflows carry ``advisory`` in the job name;
    - the *workflow* name (`workflow_name`) -- catches the three workflows
      whose workflow name carries the marker but whose job name does not
      (measured 2026-08-25: ``Bash Syntax Advisory`` / ``syntax-check``,
      ``machine-dep-timing-advisory`` / ``machine-dep-timing``,
      ``Translation parity gate (advisory)`` / ``parity``). Without this
      second path, the gate misclassifies these as blocking on every PR
      -- PRs #12524 and #12783 were stuck open 44h/9h on this defect
      before the fix.

    The REST check-runs API does not surface ``workflow_name``; the script
    therefore derives it from the on-disk workflow YAMLs (see
    ``derive_advisory_jobs``). The fallback to ``name`` alone is preserved
    so unit tests that pass only ``name`` keep working.
    """
    low = (name or "").lower()
    if ADVISORY_MARKER in low:
        return True
    return ADVISORY_MARKER in (workflow_name or "").lower()


def is_advisory_name(name: str, advisory_jobs: frozenset[str]) -> bool:
    """Whether `name` is routed to the advisory bucket by `classify`.

    Extracted so `classify` and `unconcluded_with_inflight_successor` cannot
    drift: the advisory test consults the job name (conventional path) AND,
    when the job name alone does not match, the workflow-name roster. A second
    copy of this rule would eventually disagree with the first, and the
    disagreement would show up as an advisory check holding the gate open.
    """
    workflow_label = "advisory" if name in advisory_jobs else ""
    return bool(is_advisory(name, workflow_label) or workflow_label)


# --- la duree observee (#15905) ----------------------------------------------


def _parse_ts(value: object) -> datetime | None:
    """Parse a check-run timestamp (ISO-8601, ``Z`` suffix), or None."""
    if not isinstance(value, str) or not value:
        return None
    try:
        return datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None


def _check_duration(check: dict) -> float | None:
    """Seconds between ``started_at`` and ``completed_at``, or None.

    None when either stamp is missing or unparseable. The gate reports a
    duration only when it can actually read one (#15905): a fabricated or
    defaulted duration would be worse than none, because the whole point is to
    let a reader compare it against the declared wall.
    """
    started = _parse_ts(check.get("started_at"))
    finished = _parse_ts(check.get("completed_at"))
    if started is None or finished is None:
        return None
    delta = (finished - started).total_seconds()
    return delta if delta >= 0 else None


def _format_duration(seconds: float) -> str:
    """Human duration, e.g. ``20m21s`` / ``1h02m``.

    Kept to the second: the margin #15905 is about is one to five minutes
    against a 20-minute wall, which a coarse "20 minutes" would erase.
    """
    total = max(0, int(round(seconds)))
    hours, rest = divmod(total, 3600)
    minutes, secs = divmod(rest, 60)
    if hours:
        return f"{hours}h{minutes:02d}m"
    return f"{minutes}m{secs:02d}s"


# --- le classement des checks ------------------------------------------------


def _pending_label(name: str, status: str, conclusion: str) -> str:
    """Render a pending constituent with its observed status/conclusion couple.

    #14976 acceptance 3: a STARVED message that names `X` without saying what X
    actually reported is indistinguishable from a real wedge. The frozen record
    that cost the 90-minute diagnosis on #14967 (`Detect notebook changes`
    [`in_progress/success`]) looked identical to a slow-but-alive check until
    the couple was printed.
    """
    return f"{name} [{status or 'none'}/{conclusion or 'none'}]"


def classify(
    checks: Sequence[dict],
    self_name: str,
    advisory_jobs: frozenset[str] = frozenset(),
    *,
    ok_conclusions: frozenset[str],
    bad_conclusions: frozenset[str],
    unconcluded_conclusions: frozenset[str],
) -> tuple[list[str], list[str], list[str], list[str]]:
    """Split settled checks into (pending, bad, ok, advisory) name lists.

    `self_name` is excluded so the gate never waits on itself. Matching is a
    prefix test because GitHub renders a job inside a workflow as
    "<workflow> / <job>", and the gate is required under its workflow name.

    Advisory checks (rule 6) are diverted into their own list -- annotated with
    what they actually reported -- and never reach `pending` or `bad`. They are
    kept separate rather than merged into `ok` so a caller can print "advisory
    X failed" instead of silently rewriting a failure into a pass.

    `bad` entries carry their conclusion as a suffix ("name (conclusion)",
    #15693) so `verdict` can separate real reds from checks that never
    concluded without re-reading the check set.

    `advisory_jobs` is the roster of job names whose parent workflow carries
    the advisory marker but the job itself does not (e.g.
    ``machine-dep-timing`` -> ``machine-dep-timing-advisory``); the gate would
    otherwise misclassify them as blocking on every PR. Derived from the
    on-disk workflow YAMLs via ``derive_advisory_jobs``; tests that do not care
    pass the empty frozenset, which is the historical behaviour.

    Treatment of an IN_PROGRESS / QUEUED check (issue #10435, acceptance 2) --
    a *required* check still in flight is treated exactly like an advisory in
    flight: it lands in ``pending`` and the wait loop in ``wait_and_decide``
    keeps polling until it reaches a terminal conclusion. The verdict returned
    before the wait budget runs out is therefore "timed out waiting for
    <name>", not "FAIL -- failing checks" (see ``verdict``). This choice --
    bounded wait rather than re-queue or deferred verdict -- is what makes a
    stale rollup recoverable by a plain ``gh run rerun``: the next run re-polls,
    sees the now-terminal check, and settles. The defect #10435 documents is
    NOT that classify mishandles in-flight checks (it waits on them correctly)
    but that the *workflow trigger* never asks it to look again -- that trigger
    fix lives in pr-gate.yml, not here.

    #14976 nuance: `conclusion` is authoritative. A check-run can carry a
    terminal conclusion while `status` is still `in_progress` (frozen record,
    measured on #14967). Such a check is SETTLED by its conclusion -- never
    held in `pending` because of a stale status. `status` only decides when
    `conclusion` is null, and then the check is pending regardless (see
    ``_pending_label`` for why the observed couple is carried into the wait
    log and the starvation message).

    Le vocabulaire des conclusions est RECU, pas defini ici : l'organe le
    pose -- et un test l'epingle a sa source
    (scripts/ci/tests/test_always_on_body_split.py) -- et le module
    l'APPLIQUE. Une seule definition, jamais deux.
    """
    pending: list[str] = []
    bad: list[str] = []
    ok: list[str] = []
    advisory: list[str] = []

    for check in dedupe_latest(checks):
        name = check.get("name") or "<unnamed>"
        if name == self_name or name.startswith(f"{self_name} /"):
            continue

        status = (check.get("status") or "").lower()
        conclusion = (check.get("conclusion") or "").lower()

        # `is_advisory` consults the job name (conventional path) AND, when the
        # job name alone does not match, the workflow-name roster (recover the
        # three workflows whose job name does not carry the marker even though
        # the workflow does). Both signals are substring checks against the
        # ADVISORY_MARKER -- case-insensitive.
        if is_advisory_name(name, advisory_jobs):
            if conclusion not in ok_conclusions:
                state = conclusion or status or "no verdict"
                advisory.append(f"{name} ({state})")
            else:
                ok.append(name)
            continue

        # #14976: conclusion is authoritative. A check-run can freeze at
        # `status=in_progress` while already carrying a terminal conclusion --
        # measured on #14967, `Detect notebook changes` sat at
        # `in_progress/success` 90 min past its own job's `completed_at`,
        # confirmed on two endpoints. The old status-first test (status
        # pending OR no conclusion) polled that green job until the budget
        # burned and verdicted STARVED on a PR where nothing was red. Status
        # only speaks when conclusion is null -- and then the check is pending
        # regardless of what `status` claims.
        if not conclusion:
            pending.append(_pending_label(name, status, conclusion))
        elif conclusion in ok_conclusions:
            ok.append(name)
        elif conclusion in bad_conclusions:
            # #15693: carry the conclusion so `verdict` can separate real
            # reds from checks that never concluded (same annotation style
            # as the advisory list below -- the bare name loses exactly the
            # information the published message needs).
            #
            # #15905: an unconcluded check also carries its OBSERVED DURATION
            # when the two stamps are readable -- that is what lets `verdict`
            # tell "hit its declared wall" from "no verdict, cause unknown".
            # Real reds keep the bare conclusion: their repair does not depend
            # on how long they ran.
            annotation = f"{name} ({conclusion})"
            if conclusion in unconcluded_conclusions:
                observed = _check_duration(check)
                if observed is not None:
                    annotation = (
                        f"{name} ({conclusion}, {_format_duration(observed)})"
                    )
            bad.append(annotation)
        else:
            # Unknown conclusion: bias to fail (rule 1). A conclusion GitHub
            # adds later must not silently become a pass.
            bad.append(f"{name} (unknown conclusion '{conclusion}')")

    return sorted(pending), sorted(bad), sorted(ok), sorted(advisory)


# --- le verdict ---------------------------------------------------------------


@dataclass(frozen=True)
class Outcome:
    """Ce que la porte decide : un code, une nature de verdict, un detail.

    code est le code de sortie du verdict ; kind la NATURE du verdict (la
    FORME qui le rend -- "FAIL -- ", "STARVED -- " -- est une affaire
    d'organe) ; detail ce qui suit la forme, le texte que l'operateur lit.
    """

    code: int
    kind: str = ""
    detail: str = ""




# Suffix added by `classify` to every CONCLUSION_BAD entry ("name
# (conclusion)"). Used by `_split_bad` to route each entry to its clause
# without re-reading the check set; anchored at end-of-string because the
# annotation is always the LAST parenthesised group of the entry.
_UNCONCLUDED_SUFFIX_RE = re.compile(
    r" \((?:cancelled|timed_out|stale|startup_failure)"
    r"(?:, (?:\d+m\d{2}s|\d+h\d{2}m))?\)$"
)

# Same annotation, with the optional duration CAPTURED (#15905). `verdict`
# needs the observed duration to tell a wall hit from an unknown-cause
# cancellation, and the annotation is the only carrier (`classify` returns
# plain strings, by design -- see its docstring).
_UNCONCLUDED_ENTRY_RE = re.compile(
    r"^(?P<name>.+) \((?P<conclusion>cancelled|timed_out|stale|startup_failure)"
    r"(?:, (?P<duration>\d+m\d{2}s|\d+h\d{2}m))?\)$"
)


def _parse_duration(text: str) -> int | None:
    """Seconds from the human duration this module renders. None if malformed.

    Round-trips ``_format_duration``. The `XhYYm` shape is minute-granular, so
    a sub-minute remainder is lost for jobs past the hour -- irrelevant when
    the comparison is against a wall declared in whole minutes.
    """
    match = re.fullmatch(r"(?:(\d+)h(\d{2})m|(\d+)m(\d{2})s)", text)
    if match is None:
        return None
    if match.group(1) is not None:
        return int(match.group(1)) * 3600 + int(match.group(2)) * 60
    return int(match.group(3)) * 60 + int(match.group(4))


def _parse_bad_entry(entry: str) -> tuple[str, str, int | None] | None:
    """Split an unconcluded annotation into (name, conclusion, seconds).

    None when the entry is not an unconcluded annotation at all (a bare name,
    a real red, or an unknown conclusion) -- the caller treats those as the
    real reds they are.
    """
    match = _UNCONCLUDED_ENTRY_RE.match(entry)
    if match is None:
        return None
    raw_duration = match.group("duration")
    seconds = _parse_duration(raw_duration) if raw_duration else None
    return match.group("name"), match.group("conclusion"), seconds


def _split_bad(bad: Sequence[str]) -> tuple[list[str], list[str]]:
    """Split annotated `bad` entries into (real reds, never-concluded).

    Real reds are `failure`/`action_required` (and unknown conclusions, which
    rule 1 refuses) -- the lane has code work. Never-concluded are the four
    CONCLUSION_UNCONCLUDED members -- nothing was measured about the code and
    the repair is a rerun (#15693 three-state refinement).
    """
    failed: list[str] = []
    unconcluded: list[str] = []
    for entry in bad:
        if _UNCONCLUDED_SUFFIX_RE.search(entry):
            unconcluded.append(entry)
        else:
            failed.append(entry)
    return failed, unconcluded


def _split_timed_out(
    unconcluded: Sequence[str],
    declared_timeouts: "Mapping[str, int] | None",
) -> tuple[list[str], list[str]]:
    """Split unconcluded entries into (hit-its-declared-wall, cause unknown).

    #15905: GitHub renders a ``timeout-minutes`` breach as ``conclusion:
    cancelled``, so the conclusion alone cannot tell a job that ran into its
    own wall from one killed by a runner famine. The discriminator is the pair
    (observed duration, declared limit), both of which must be READ -- when
    either is unavailable the entry stays in the unknown bucket. The gate
    reports what it read and never guesses a cause.

    The wall-hit entries come back with the limit appended, so the published
    message names both numbers: an annotation carrying only a duration leaves
    the reader to guess which wall it hit.
    """
    if not declared_timeouts:
        return [], list(unconcluded)
    timed_out: list[str] = []
    unknown: list[str] = []
    for entry in unconcluded:
        parsed = _parse_bad_entry(entry)
        if parsed is None:
            unknown.append(entry)
            continue
        name, _conclusion, seconds = parsed
        limit = resolve_declared_limit(name, declared_timeouts)
        if seconds is not None and limit is not None and seconds >= limit * 60:
            timed_out.append(f"{entry[:-1]}, declared timeout-minutes: {limit})")
        else:
            unknown.append(entry)
    return timed_out, unknown


def verdict(
    pending: Sequence[str],
    bad: Sequence[str],
    settled: bool,
    *,
    declared_timeouts: "Mapping[str, int] | None" = None,
) -> Outcome:
    """Final decision. Returns the outcome: a code, a kind and a detail.

    `settled` is False when the wait loop ran out of time. Unsettled is a
    failure even with zero bad checks: we do not know, therefore we refuse.

    #13510: a starvation (still-pending constituents, nothing red) is marked
    `STARVED` in the message -- the exit code stays 1 (rule 1: never pass on
    unknown), but the driver renders it as CANCELLED, not FAILURE, so the
    stale-sweep re-drives the leg instead of a human reading a red lie.

    #14976 acceptance 4: each pending constituent renders as ``name [status/
    conclusion]`` (see ``_pending_label``), so a green-but-wedged record
    (`Detect notebook changes [in_progress/success]`) is distinguishable from
    a slow-but-alive one. The message also names the repair gesture -- rerun
    the CHILD run carrying the frozen check-run, never the aggregator gate --
    because that is what actually clears the wedge (#14967 measured it).

    #15905: `declared_timeouts` (job name -> `timeout-minutes`, from
    `derive_declared_timeouts`) splits the unconcluded clause in two. A job
    whose observed duration reached its declared wall is reported as such --
    with both numbers -- and no longer as a check that "never concluded", and
    the phrase "this is not a code failure" is gone: a timeout *can* be code
    that is too slow, and the gate cannot tell from a check-run. When the
    mapping is absent or the limit is unknown the entry stays in the
    unknown-cause clause, which now reports the duration and prescribes the
    CHILD rerun without asserting anything about the code. The fail-closed
    rule is untouched: every branch here still exits 1.

    Note (#11751): the wait loop now re-reads the check set one last time at
    the deadline; an empty `pending` AND empty `bad` at that point is treated
    as `settled=True` BEFORE this function is reached, so this `not settled`
    branch with an empty `pending` should be unreachable in practice. The
    diagnostic message no longer prints `(none listed)` -- it now states the
    case explicitly, so a regression that re-introduces the phantom FAIL does
    not look like a benign display issue.
    """
    if bad:
        # #15693: one FAIL prefix, clauses with OPPOSITE repairs. A real
        # red names the check under "failing checks" (the historical phrase --
        # greppable, and what the log annotation has carried since #15472).
        # A check that never concluded is named separately with its repair
        # gesture: "failing checks: X" on a cancelled X told #15548's lane
        # its code was broken when the runner famine had eaten the verdict.
        failed, unconcluded = _split_bad(bad)
        # #15905: a third clause. A job that ran into its declared
        # `timeout-minutes` is NOT a check that "never concluded" -- it
        # concluded by hitting its own wall (six measured at 20m21s-20m25s
        # against a 20m wall). It gets its own clause, its own repair, and it
        # reports the duration and the limit instead of asserting a cause the
        # gate cannot establish from a check-run alone.
        timed_out, unconcluded = _split_timed_out(unconcluded, declared_timeouts)
        parts = []
        if failed:
            parts.append("failing checks: " + ", ".join(failed))
        if timed_out:
            parts.append(
                "checks that hit their declared timeout-minutes: "
                + ", ".join(timed_out)
                + " -- rerunning the gate re-reads the same frozen check-run:"
                " rerun the CHILD run that owns the job (gh run rerun <id>),"
                " never the gate (#15905)"
            )
        if unconcluded:
            parts.append(
                "checks that never concluded (rerun the CHILD run -- the cause"
                " is not established from the check-run alone): "
                + ", ".join(unconcluded)
            )
        return Outcome(code=1, kind="fail", detail="; ".join(parts))
    if not settled:
        if pending:
            return Outcome(
                code=1,
                kind="starved",
                detail=(
                    "timed out waiting for: " + ", ".join(pending)
                    + " -- a constituent showing a terminal conclusion above is "
                    "wedged, not slow: rerun its CHILD run (gh run rerun <id>), "
                    "never the gate (#14976)"
                ),
            )
        return Outcome(
            code=1,
            kind="fail",
            detail="timed out with empty wait set (gate bug, see #11751)",
        )
    if pending:
        return Outcome(
            code=1,
            kind="fail",
            detail="still pending at settle time: " + ", ".join(pending),
        )
    return Outcome(code=0, kind="pass", detail="no failing checks")
