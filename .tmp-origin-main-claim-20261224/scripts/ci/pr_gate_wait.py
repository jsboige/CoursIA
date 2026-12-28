#!/usr/bin/env python3
"""La couche de DECISION de l'attente de la porte de fusion (#26364, T7).

`scripts/pr_gate.py` parle au reseau (les lectures `gh api`), a l'horloge
(`time.sleep`, `time.monotonic`, `time.time`) et au journal (`print`). Ce
module ne parle a aucun des trois : il calcule des DECISIONS a partir de
donnees recues en parametre, et rend des objets que l'organe applique
ensuite.

Ce qui est decide ici
---------------------
* la re-tentative apres une lecture transitoirement illisible -- famille de
  quota (installation / utilisateur) ou bruit generique -- avec ses trois
  bornes : le plafond de tentatives consecutives, le plafond CUMULE de
  300 s de repli, et le reset annonce plus lointain que la porte ne peut
  pas attendre ;
* l'arbitrage de la RE-LECTURE au deadline (le phantom-FAIL, #11751) ;
* le compteur de la file saturee (STARVED, #13363) ;
* les messages que ces decisions produisent.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie et AUCUN verdict. Le verdict reste rendu par `pr_gate.verdict`, la
sortie de la porte par `pr_gate.main`. Une decision dit CE QUI doit etre
fait ; l'organe qui l'applique reste le seul a parler au reseau.

Les bornes consommees par ces decisions (le nombre de tentatives, l'echelle
de repli, le plafond de 300 s) sont DEFINIES ici et reprises par
`scripts/pr_gate.py` : une seule definition, jamais deux.

Le recit des incidents -- dates, mesures, jobs -- vit dans
`docs/reference/pr_gate_wait_decision.md` ; ici restent les invariants et
l'issue qui les a motives.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

# --- les bornes que les decisions consomment --------------------------------
#
# Consecutive retries, not a total: the counter is reset by a successful read.
# A single hiccup is what was measured -- all four PRs died on the first error.
# A run of this many in a row is an exhausted quota rather than a hiccup, and
# the gate should stop spending its budget on it.
MAX_CONSECUTIVE_TRANSIENT_RETRIES = 5

# The escalating SPACING of the quota family (seconds). The bound that bites
# is QUOTA_MAX_WAIT_SEC below, never the end of this tuple.
QUOTA_BACKOFF_SEC = (30.0, 120.0, 300.0, 600.0, 900.0)

# The far-reset bound. Sleeping to an ANNOUNCED reset only pays when the
# reset is close: the sleep holds a runner, and the verdict is already
# decided. 300 s is the middle stage of the escalating schedule above -- a
# reset within it is a wait the gate already accepts, anything farther is a
# runner held for a verdict already decided.
QUOTA_MAX_WAIT_SEC = 300.0

# Who holds the bucket, for the retry log line only (never for a decision).
_QUOTA_HOLDER = {
    "installation": "GitHub App quota",
    "user": "token holder quota",
}


def quota_inconclusive_message(
    exc: BaseException, transient_reads: int, family: str = "installation"
) -> str:
    """The bound message of a quota family -- ONE format per family.

    Two exits render this message: the bound itself (attempt cap or
    deadline reached) and the far-reset early exit in the wait loop. A
    single builder keeps them byte-identical, so the replay chain (the
    INCONCLUSIVE verdict of `main`, the stale sweep, the picker) never
    meets two formats for one state.

    `family` defaults to `"installation"` so every historical caller keeps
    the exact bytes it used to emit; the user bucket (read back by
    `pr_gate.parse_inconclusive_message` as `quota-user`) differs only in
    the name it carries.
    """
    return (
        f"{exc} -- {transient_reads} {family}-quota read failure(s) "
        "in a row: the check state stayed unreadable (rule 1)"
    )


# --- la re-tentative ---------------------------------------------------------


@dataclass(frozen=True)
class RetryDecision:
    """What the wait loop does with a state it could not read.

    `kind` :
      * `"retry"` -- sleep `wait_sec`, then read again ;
      * `"inconclusive"` -- the quota family is at its bound: the verdict is
        the REPLAYABLE INCONCLUSIVE, never a PASS ;
      * `"fatal"` -- the state stays unreadable with no quota family: the
        gate fails (rule 1).

    `log` is the line to journal (empty when the decision says nothing),
    `raise_message` the message of the exception to raise, `family` the
    exhausted bucket (None for a generic transient), and
    `quota_fallback_sleeped` the cumulative no-reset backoff AFTER the
    decision.
    """

    kind: str
    wait_sec: float = 0.0
    log: str = ""
    raise_message: str = ""
    family: "str | None" = None
    quota_fallback_sleeped: float = 0.0


def transient_retry_bound(
    exc: BaseException,
    family: "str | None",
    transient_reads: int,
    now_ts: float,
    deadline: float,
) -> "RetryDecision | None":
    """The bounds that END the wait on an unreadable state.

    None when the retry is allowed. Otherwise the decision that ends it:
    the consecutive-attempt cap, or the absolute deadline.

    The direction is the one rule 1 fixes -- an unreadable state is a
    failure, never a pass. A quota family renders the REPLAYABLE
    INCONCLUSIVE (exit 3) rather than a content FAIL, so an infrastructure
    outage is never hunted as a defect of the PR.
    """
    if transient_reads <= MAX_CONSECUTIVE_TRANSIENT_RETRIES and now_ts < deadline:
        return None
    if family:
        return RetryDecision(
            kind="inconclusive",
            raise_message=quota_inconclusive_message(exc, transient_reads, family),
            family=family,
        )
    return RetryDecision(
        kind="fatal",
        raise_message=(
            f"{exc} -- {transient_reads} transient read failure(s) in a row: "
            "the check state stayed unreadable (rule 1)"
        ),
    )


def quota_retry_timing(
    exc: BaseException,
    family: str,
    transient_reads: int,
    now_ts: float,
    deadline: float,
    epoch_ts: float,
    quota_fallback_sleeped: float,
) -> RetryDecision:
    """The spacing of a quota family, and the two exits that do NOT sleep.

    `epoch_ts` is the EPOCH reading of the announced reset (the
    `x-ratelimit-reset` header is an epoch instant, seconds since 1970).
    It is NEVER subtracted from the monotonic `now_ts`: the two scales are
    never mixed -- doing so measured a duration of ~1,79e9 s for every reset
    and made the "wait for a near reset" branch unreachable.

    Three exits :
      * a reset announced FARTHER than QUOTA_MAX_WAIT_SEC : do not sleep,
        render INCONCLUSIVE now and release the runner ;
      * a no-reset fallback whose CUMULATIVE sleep would cross
        QUOTA_MAX_WAIT_SEC : same exit, same reason ;
      * otherwise : sleep the announced remaining time (bounded by the
        absolute deadline) or the escalating backoff, and read again.
    """
    stage = min(transient_reads - 1, len(QUOTA_BACKOFF_SEC) - 1)
    reset_at = getattr(exc, "reset_epoch", None)
    if reset_at is not None and reset_at > epoch_ts:
        reset_in = reset_at - epoch_ts
        if reset_in > QUOTA_MAX_WAIT_SEC:
            return RetryDecision(
                kind="inconclusive",
                log=(
                    f"[pr-gate] {family}-quota 403 -- announced "
                    f"reset {reset_in:.0f}s away "
                    f"(> {QUOTA_MAX_WAIT_SEC:.0f}s): "
                    "rendering INCONCLUSIVE now and releasing the "
                    "runner; pr-gate-stale-sweep replays this leg "
                    "after the hourly reset"
                ),
                raise_message=quota_inconclusive_message(
                    exc, transient_reads, family
                ),
                family=family,
                quota_fallback_sleeped=quota_fallback_sleeped,
            )
        wait_sec = min(reset_in, max(deadline - now_ts, 0.0))
    else:
        wait_sec = min(QUOTA_BACKOFF_SEC[stage], max(deadline - now_ts, 0.0))
        if quota_fallback_sleeped + wait_sec > QUOTA_MAX_WAIT_SEC:
            return RetryDecision(
                kind="inconclusive",
                log=(
                    f"[pr-gate] {family}-quota 403 (no announced "
                    f"reset) -- cumulative no-reset backoff would "
                    f"reach {quota_fallback_sleeped + wait_sec:.0f}s "
                    f"(> {QUOTA_MAX_WAIT_SEC:.0f}s cap): "
                    "rendering INCONCLUSIVE now and releasing the "
                    "runner; pr-gate-stale-sweep replays this leg"
                ),
                raise_message=(
                    quota_inconclusive_message(exc, transient_reads, family)
                    + " -- cumulative no-reset fallback cap reached"
                ),
                family=family,
                quota_fallback_sleeped=quota_fallback_sleeped,
            )
        quota_fallback_sleeped += wait_sec
    return RetryDecision(
        kind="retry",
        wait_sec=wait_sec,
        log=(
            f"[pr-gate] {family}-quota 403 "
            f"({_QUOTA_HOLDER.get(family, family)}, "
            "shared, hourly reset -- not a check verdict), backoff "
            f"retry {transient_reads}/"
            f"{MAX_CONSECUTIVE_TRANSIENT_RETRIES} in "
            f"{wait_sec:.0f}s: {exc}"
        ),
        family=family,
        quota_fallback_sleeped=quota_fallback_sleeped,
    )


def generic_retry_timing(
    exc: BaseException,
    transient_reads: int,
    poll_sec: float,
    quota_fallback_sleeped: float,
) -> RetryDecision:
    """The hiccup cadence: a generic transient keeps the poll spacing.

    Only the quota signature earns the long backoff -- a 503 without the
    `for installation` marker keeps the historical spacing and message.

    The cumulative no-reset fallback sleep is CARRIED, never erased. It
    measures the runner's cumulative spend, not the last decision's: a
    generic hiccup between two quota backoffs must not restart the
    escalation, and above all must not hand the gate a fresh accumulator
    that lets the cumulative cap be crossed without ever being reached.
    The parameter is therefore REQUIRED -- a caller that does not state
    the accumulator cannot silently reset it.
    """
    return RetryDecision(
        kind="retry",
        wait_sec=poll_sec,
        log=(
            f"[pr-gate] transient API error, retry {transient_reads}/"
            f"{MAX_CONSECUTIVE_TRANSIENT_RETRIES} in {poll_sec:.0f}s: {exc}"
        ),
        quota_fallback_sleeped=quota_fallback_sleeped,
    )


# --- la re-lecture au deadline ------------------------------------------------


@dataclass(frozen=True)
class DeadlineDecision:
    """Which branch the re-read at the deadline takes.

    `kind` :
      * `"canary"` -- the platform delivered nothing: the delivery canary
        fires (rule 8) ;
      * `"settled"` -- everything settled in the gap between the last poll
        and the deadline (phantom-FAIL recovered, #11751) ;
      * `"red"` -- a red observed by the re-read ;
      * `"empty_wait_set"` -- nothing to wait for AND the deadline fired
        without a settle: unreachable under the current classification, kept
        loud ;
      * `"starved"` -- still pending at the deadline.

    `log` is the line to journal before the verdict, `canary` the verdict
    of the delivery canary when it fires, and `message` the verdict of the
    unreachable branch.
    """

    kind: str
    log: str = ""
    canary: "tuple[int, str] | None" = None
    message: str = ""


def decide_deadline(
    pending: Sequence[str],
    bad: Sequence[str],
    ok: Sequence[str],
    canary: "tuple[int, str] | None" = None,
) -> DeadlineDecision:
    """The arbitration of the re-read at the deadline.

    The deadline is a SIGNAL TO LOOK AGAIN, not a verdict in itself: the last
    read may be stale by a few seconds (#11751). The re-read decides, and
    this function only says WHICH branch that decision takes.

    The canary is consulted only on a set with nothing left to wait for --
    the same condition the organ applies, so the two cannot drift.
    """
    if not pending and not bad:
        if canary is not None:
            return DeadlineDecision(
                kind="canary",
                log=f"[pr-gate] {canary[1]}",
                canary=canary,
            )
        return DeadlineDecision(
            kind="settled",
            log=(
                f"[pr-gate] settled at deadline: {len(ok)} check(s) "
                "green (phantom-FAIL recovered, #11751)"
            ),
        )
    if bad:
        return DeadlineDecision(kind="red")
    if not pending:
        return DeadlineDecision(
            kind="empty_wait_set",
            log=(
                "[pr-gate] FAIL -- timed out with empty wait set (gate bug, "
                "see #11751): this should be unreachable; the constituent "
                "set is empty AND the deadline fired without settle."
            ),
            message=(
                "FAIL -- timed out with empty wait set (gate bug, see #11751)"
            ),
        )
    return DeadlineDecision(kind="starved")


# --- la stabilisation et la file saturee --------------------------------------


def advance_quiet_streak(
    pending: Sequence[str], quiet_streak: int, settle_polls: int
) -> tuple[int, bool]:
    """The settle floor: `settle_polls` consecutive polls with nothing pending.

    A single quiet poll is not enough: a workflow queued milliseconds ago has
    not surfaced yet and would be invisible.

    Returns the new streak and whether the set has SETTLED.
    """
    if pending:
        return 0, False
    streak = quiet_streak + 1
    return streak, streak >= settle_polls


def advance_all_queued_streak(streak: int, all_queued: bool) -> int:
    """The saturated-queue counter: +1 while the queue is parked, 0 otherwise.

    A single in-progress constituent (a runner picked the job up) resets the
    streak, and so does an empty pending set -- evidence older than the
    current poll never triggers the early exit.
    """
    return streak + 1 if all_queued else 0


# --- les messages -------------------------------------------------------------
#
# Une seule source par message : le texte lu par l'operateur ne peut pas
# deriver de la decision qu'il decrit.


def holding_message(inflight: Sequence[str]) -> str:
    """The line that names the superseded checks whose successor is coming."""
    return (
        f"[pr-gate] holding: {len(inflight)} cancelled check(s) whose "
        "replacement run already exists -- waiting for its check-run: "
        f"{', '.join(inflight[:6])}"
        f"{' ...' if len(inflight) > 6 else ''}"
    )


def join_pending(pending: Sequence[str], inflight: Sequence[str]) -> list[str]:
    """Join the superseded checks to the set the gate waits for.

    The existing settle/deadline machinery then treats them as "not yet
    decided" rather than as a verdict. No new branch is introduced.
    """
    return sorted(set(pending) | set(inflight))


def settled_message(green: int) -> str:
    """The line that names a settled set."""
    return f"[pr-gate] settled: {green} check(s) green"


def waiting_message(pending: Sequence[str]) -> str:
    """The line that names what the gate is waiting for."""
    return (
        f"[pr-gate] waiting on {len(pending)} check(s): "
        f"{', '.join(pending[:6])}{' ...' if len(pending) > 6 else ''}"
    )


def starved_pool_message(streak: int) -> str:
    """The line that names the early exit on a saturated pool."""
    return (
        f"[pr-gate] every pending constituent queued with no "
        f"runner for {streak} poll(s) -- early "
        "STARVED instead of polling a parked queue (#13363)"
    )


def starved_pool_verdict(pending: Sequence[str]) -> str:
    """The verdict of the early exit on a saturated pool.

    It starts with "STARVED" so the self-cancel of `main` and the stale
    sweep's cancelled-leg remedy apply unchanged -- the same terminal state
    as the deadline STARVED, reached earlier.
    """
    return (
        "STARVED -- every pending constituent is queued with "
        "no runner (pool saturated): "
        + ", ".join(pending)
        + " -- waiting cannot change the verdict until a "
        "constituent starts; the stale sweep re-drives this "
        "gate when runners free up (#13363)"
    )
