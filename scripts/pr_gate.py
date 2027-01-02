#!/usr/bin/env python3
"""pr_gate.py -- the single requerrable check for `main` (issue #9819).

## Why this exists

`main` REQUIRES exactly one status check, and it is this one. Measured
firsthand 2026-08-25 (as `jsboige` -- the read returns 404 under `myia-ai-01`,
which is a question, not an absence):

    gh api repos/jsboige/CoursIA/branches/main/protection
        required_status_checks.contexts -> ["PR gate"]   strict -> false
        enforce_admins                  -> false
    gh api repos/jsboige/CoursIA/rulesets                   -> []

The paragraph below describes the state BEFORE this check was wired, and is
kept because it is the reason the design is what it is. It is no longer a
description of `main`: since #9819 landed, a PR whose `PR gate` is red reports
`BLOCKED`, not `UNSTABLE`.

Two consequences the wiring makes load-bearing, both measured under a deep
queue on 2026-08-25:

  - `PR gate` being required means that when it cannot render a verdict --
    queued behind ~2450 runs, or timed out at its 12-minute bound -- NOTHING
    merges, including PRs whose every other check is green. That is a
    deadlock, not slowness.
  - `enforce_admins: false` is the release valve: an admin can `gh pr merge
    --admin` when the verdict is unobtainable. It is the only one.

## The state this check was built for (2026-08-07)

At the time, a PR whose CI was red reported `UNSTABLE` (mergeable), never
`BLOCKED`. The
only thing standing between a red build and `main` is a human reading
`gh pr checks` at ~180 merges/day. On 2026-08-07 that failed: #9762 was merged
with `ci / Lean CI (grothendieck_lean) -> fail` AND a body that declared its own
build gate as still running. `main` stayed red for ~5 hours.

## Why the obvious fix does not work

"Just mark `Lean CI (grothendieck_lean)` as required" DEADLOCKS the repository.
GitHub counts a check that never started as **pending, forever** -- there is no
`skipped` state for a workflow whose `paths:` filter did not match. Requiring a
path-filtered check makes every PR that does not touch that path unmergeable.

The only object that can be required without that trap is a check that runs on
**every** PR and always reaches a verdict. That is this one.

## What it does

Waits for every other check on the head SHA to settle, then fails if any of
them failed. One name to require; it covers whatever CI happens to exist,
now and later, with no per-workflow wiring to maintain.

## The decision layer (#26364, T7)

This organ is the only one that talks to GitHub, to the clock, to the disk
and to the log. What it DECIDES now lives in pure modules next door, each
carrying its own tests:

  * `scripts/ci/pr_gate_wait.py` -- the decisions of the WAIT (retry
    bounds, the re-read at the deadline, the saturated queue);
  * `scripts/ci/pr_gate_main.py` -- the decisions of the GATE itself
    (verdict kinds, merge floor, self-cancellation, argument contract);
  * `scripts/ci/pr_gate_verdict.py` -- the decisions of the VERDICT (the
    classification of the checks -- rule 6 is RESOLVED here, #10435, #14976
    -- and the final verdict -- #13510, #11751, #15693, #15905).

The contract of the gate is unchanged: same arguments, same exit codes, same
output on the same inputs. What is left here is the reading of the checks,
the wait loop, the publication and the vocabulary of the verdict forms
(`PASS -- `, `FAIL -- `, ...), which the stale sweep's selector re-reads in
this file's SOURCE.

## Publication (#15693)

A verdict this script computes is worthless if only the job log carries it:
the surface a lane reads on a red PR is the required check's
`output.summary`, which measured `null` while the cause (`pr_gate.py`'s own
verdict string) lived only in the log -- 5/5 red PRs in the issue, plus a
re-measurement of #15724, #15720, #15718.

**The obvious mechanism does not work, and that is measured, not assumed.**
Writing `$GITHUB_STEP_SUMMARY` renders a summary on the run page but does
NOT populate the auto check-run's `output.summary`: on this file's own red
gate (run 34681884304) the step summary renders while
`gh api .../check-runs/<id> --jq .output.summary` returns `null`; the
SUCCESSFUL sweep job (103506691766) writes the same organ and is null too;
and a scan of 1098 `github-actions` check-runs over 40 main commits finds
ZERO with a non-null summary. Every check-run that does carry one was
created by the Checks API (POST) -- e.g. the shadow aggregator's
`fast-lane (ombre): *`. POSTing a twin bearing THIS required name is not an
option either: it lands in a foreign suite and GitHub ANDs the two, which is
why the stale-sweep re-runs the original run instead of posting beside it
(78 PRs blocked, #11519).

So the verdict is published on two surfaces: the step summary
(`write_step_summary`, the run page) and, for the check-run itself,
:func:`publish_check_run_output`, which PATCHes our own check-run's
`output` in place -- the only write that reaches the required leg, and one
that needs a GitHub App token (a PAT is refused), hence the job's own.

The FAIL message separates three states with opposite repairs: real reds
("failing checks"), checks that never concluded (cancelled/timed_out/stale/
startup_failure -- nothing was measured about the code, so rerun), and the
DWELL floor (head timestamp + earliest lift time, no action). Advisory
non-green checks are listed as not blocking. The fail-closed RULES are
untouched: an unconcluded check still fails the gate (rule 1/3), only the
message stops misattributing the repair. The `workflow_run` sweep path keeps
POSTing its own check-run with its output fields (`--post-check-run`),
exactly as before.

## Design rules that matter

1. **Bias to fail.** Timeout, API error, or a check with no verdict => exit 1.
   A gate that passes when it does not know is not a gate. This is deliberate
   and is the single most important property of the file. #13510 refines the
   RENDERING, not the rule: a timeout with nothing red (starvation, not
   failure) still exits 1 but cancels its own run, so the leg concludes
   CANCELLED -- the PR stays BLOCKED (never passes on unknown), yet the log
   does not claim a failure that never happened and the stale-sweep re-drives
   it like any other cancelled gate leg (#11862). The INCONCLUSIVE quota
   verdict (exit 3, #26542) gets the same rendering (#27768): unknown is not
   false. `neutral` is deliberately NOT used for either -- the job's own
   check-run takes its conclusion from the step's exit status (the runner
   maps any non-zero exit to FAILURE; `continue-on-error` renders SUCCESS, a
   false green), and our own readers count `neutral` as GREEN
   (`check_run_state.GREEN`), so a neutral gate leg would merge PRs whose
   checks were never read.
2. **Latest run per workflow wins.** GitHub's concurrency groups cancel
   superseded runs, and re-runs leave the old attempt visible. Without
   de-duplication, one benign `cancelled` from a superseded run would block a
   perfectly good PR (observed on `main`: `Quarto Pages Deploy` cancelled on
   401a68cd8 while the same SHA was otherwise green). We keep only the newest
   run per workflow name and judge that one.
3. **`cancelled` on the newest run fails.** After de-duplication, a cancelled
   run means no verdict was produced. Per rule 1 that is a failure, not a pass.
4. **Self-exclusion.** The gate never waits for itself.
5. **Legacy commit statuses count too.** Some integrations post statuses, not
   check runs; both are unioned.
6. **Advisory checks are reported, never blocking.** A job whose name says
   `advisory` is by construction a signal-carrier: its verdict belongs in a
   label, not in a merge decision (7 of the 53 jobs in `.github/workflows`
   are named that way, 5 of them spelling out "label, non-blocking"). Because
   this gate aggregates *whatever CI exists*, letting an advisory failure
   through would silently promote every advisory guard into a hard gate --
   the exact opposite of what its author declared. Measured on 2026-08-08:
   #10063 and #10080 were both `BLOCKED` with `PR gate -> FAILURE`, and in
   #10063's case the advisory job had merely crashed on an unbound shell
   variable before emitting any verdict at all. An advisory check therefore
   never enters `pending` (a hung one must not hold the repo) nor `bad`; it
   is listed separately and printed, so the signal stays visible in the log
   while the decision stays clean.
7. **Fork PRs short-circuit to PASS.** Issue #10072 -- student PRs from a
   fork have no internal convention to police, and `.claude/rules/student-pr-
   reviews.md` explicitly allows admin merges on red CI for that class of PR.
   The workflow passes `--is-fork` for `head.repo.fork == true`; the script
   then skips polling entirely and reports PASS. The "verdict on every PR"
   invariant is preserved (GitHub sees a real success line) without ever
   deciding the student's CI.
8. **Delivery canary.** A settled check set containing NONE of the always-on
   workflows means CI was never created for the PR -- the 2026-08-06 (#9858)
   partial-delivery failure mode, where `pr-gate` ran and stabilised on a near-
   empty bouquet while the rest of CI sat uncreated. The always-on roster is
   DERIVED from `.github/workflows` (jobs whose workflow fires on `pull_request`
   with no `paths:` filter), never hardcoded; the canary fires only at settle
   time and judges on observed NAMES so advisory always-on jobs (diverted out of
   `ok` by rule 6) still count as delivered. An empty set is no longer a pass:
   it is indistinguishable from a partial delivery, and rule 1 says refuse.

Exit codes: 0 = every settled check is non-failing AND the platform delivered
            its always-on bouquet (or the PR is from a fork, out-of-scope per
            #10072).
            1 = at least one failure, the state could not be established, or the
            platform never delivered the PR (#9858 canary).

Run locally against any PR head:

    python scripts/pr_gate.py --repo jsboige/CoursIA --sha <head-sha> --timeout-min 1
    python scripts/pr_gate.py --repo jsboige/CoursIA --sha <head-sha> --is-fork
"""
from __future__ import annotations

import argparse
import copy
import json
import os
import re
import subprocess
import sys

try:
    import gh_identity
except ImportError:  # charge via importlib dans les tests (hors scripts/)
    # #13737 tranche 2 : gh_identity est reloge dans scripts/ci/.
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import gh_identity
try:
    # #29389 : un job en matrice (`Scripts Tests (CPU) (1)`) porte un nom
    # qui n'est plus celui du job declare dans le YAML. `matrix_legs` resout
    # l'observation vers son job declare, pour que l'annotation « a atteint
    # son plafond declare » reste exacte sur une jambe de matrice.
    from matrix_legs import (COORDINATEUR, CONTEXTE_DU_LOT, base_leg_name,
                             sans_jambes_jugees_par_le_lot)
except ImportError:  # pragma: no cover - meme repli que gh_identity
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    from matrix_legs import (COORDINATEUR, CONTEXTE_DU_LOT, base_leg_name,
                             sans_jambes_jugees_par_le_lot)
try:
    # #26364 (T7) : la COUCHE DE DECISION de l'attente est un module voisin,
    # `scripts/ci/pr_gate_wait.py` -- des fonctions pures, sans reseau ni
    # horloge, epinglees par des tests sur fixtures enregistrees. L'organe
    # garde le contrat de la CLI et reste le seul a parler au reseau.
    import pr_gate_wait
except ImportError:  # pragma: no cover - meme repli que gh_identity
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import pr_gate_wait
try:
    # #26364 (T7) : la COUCHE DE DECISION de la PORTE elle-meme est un
    # module voisin, `scripts/ci/pr_gate_main.py` -- les verdicts, le
    # plancher de merge, l'auto-annulation et le contrat des arguments, en
    # fonctions pures. L'organe garde les effets (reseau, horloge, disque,
    # journal) et la seule ligne de commande.
    import pr_gate_main
except ImportError:  # pragma: no cover - meme repli que gh_identity
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import pr_gate_main
try:
    # #26364 (T7) : la COUCHE DE DECISION du VERDICT est un module
    # voisin, scripts/ci/pr_gate_verdict.py -- le classement des checks
    # (regle 6, #10435, #14976) et le verdict final (#13510, #11751,
    # #15693, #15905), en fonctions pures. L'organe garde la recuperation
    # GitHub, la boucle d'attente et les effets.
    import pr_gate_verdict
except ImportError:  # pragma: no cover - meme repli que gh_identity
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import pr_gate_verdict
try:
    # #32688 : la DETECTION du marqueur de saut de CI est un module voisin,
    # scripts/ci/pr_gate_skip_token.py -- des fonctions pures (chaine en,
    # reponse out). Le canary de la regle 8 s'en sert pour NOMMER la cause
    # quand le message du commit de tete la porte (sujet OU corps).
    import pr_gate_skip_token
except ImportError:  # pragma: no cover - meme repli que gh_identity
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import pr_gate_skip_token
import time
import traceback
from pathlib import Path
from typing import Iterable, Mapping, Sequence

try:  # Used only by the rule-8 delivery canary (derive_always_on_jobs).
    import yaml  # type: ignore
except ImportError:  # pragma: no cover - environment problem, canary self-disables
    yaml = None  # type: ignore

# A check that reached one of these has produced a verdict we accept.
CONCLUSION_OK = frozenset({"success", "neutral", "skipped"})

# A check that reached one of these has produced a verdict we reject.
# `cancelled` is here on purpose (see rule 3 in the module docstring): after
# de-duplication it can no longer mean "superseded", only "no verdict".
CONCLUSION_BAD = frozenset(
    {"failure", "timed_out", "cancelled", "action_required", "stale", "startup_failure"}
)

# Four of the six CONCLUSION_BAD members mean the check MEASURED NOTHING about
# the code (cancelled by runner famine, timed out, stale, never started). The
# other two (failure, action_required) are real reds. #15693: the published
# verdict separates the two -- "failing checks: X" on a cancelled X asserts
# something false about the code and invites fixing what is not broken
# (measured on #15548: the lane investigated an infra famine while its real
# blocker, already repaired 18 min earlier, went unread). The fail-closed RULE
# is untouched: an unconcluded check still fails the gate (rule 1/3); only the
# MESSAGE stops lying about which gesture repairs it (rerun, not a code fix).
CONCLUSION_UNCONCLUDED = frozenset(
    {"cancelled", "timed_out", "stale", "startup_failure"}
)

DEFAULT_SELF_NAME = "PR gate"

# Substring that marks a check as advisory (see rule 6). Matched
# case-insensitively anywhere in the check name, because GitHub renders a job as
# "<workflow> / <job>" and the marker sits in the job half. This is the
# convention already in use across `.github/workflows` -- e.g. "CJK residue
# advisory (label, non-blocking)" -- so no separate registry has to be kept in
# sync with the workflows.
#
# #15976 : ce marqueur et le predicat `is_advisory` plus bas sont EPINGLES --
# un test compare leur AST a la copie INLINE que porte le selecteur du
# balayage (.github/workflows/pr-gate-stale-sweep.yml, qui tourne sans
# checkout et ne peut donc pas importer ce module). Ils restent POSES ici,
# dans l'organe : le module de decision ne les redefinit pas.
ADVISORY_MARKER = "advisory"

# Les checks dont le verdict vit dans la **REVIEW**, pas dans le check-run.
#
# Mesure du 2026-12-15 (4 PRs nb_coder : #32186, #32207, #32256, #32259) :
# le check `copilot-pull-request-reviewer` est en `failure` alors que son job
# n'a jamais demarre -- annotation du job 152383184204 : "This Copilot code
# review job could not start because its review request is no longer valid." ;
# runner vide, aucun step. Un job qui n'a pas demarre n'est pas un verdict :
# il rend le gate rouge sur un motif qui n'a aucun rapport avec le code de la
# PR, et la PR ne peut pas etre corrigee (ni `gh run rerun` -- "This workflow
# run cannot be retried" -- ni une nouvelle demande de revue).
#
# Le verdict de Copilot est porte par la **review** elle-meme, que B.0 lit
# deja par ailleurs : le check-run n'en est que l'ombre. On le range donc dans
# le seau consultatif (regle 6), au meme titre que les autres advisory : il
# est imprime dans le log du gate et ne bloque rien.
REVIEW_ONLY_CHECKS = frozenset({"copilot-pull-request-reviewer"})

# The FORMS of the verdicts the gate renders. The stale sweep's selector
# (`.github/workflows/pr-gate-stale-sweep.yml`) keeps ONLY those forms --
# `grep -E '\[pr-gate\] (PASS|FAIL|STARVED|INCONCLUSIVE|DWELL) -- '` -- and
# its filter is pinned against the SOURCE of the gate
# (`scripts/tests/test_stale_sweep_verdict_title.py`) : the vocabulary stays
# here, in the organ, even though the DECISION (the code, the detail) lives
# now in `scripts/ci/pr_gate_main.py`. One definition, never two.
VERDICT_FORMS = {
    "pass": "PASS -- ",
    "fail": "FAIL -- ",
    "starved": "STARVED -- ",
    "inconclusive": "INCONCLUSIVE -- ",
    "dwell": "DWELL -- ",
    "out_of_scope": "OUT OF SCOPE -- ",
}

#: La NATURE d'un verdict, lue dans la FORME que l'organe pose. Les FORMES
#: sont le vocabulaire de l'organe ; les NATURES sont celui du module de
#: decision (`scripts/ci/pr_gate_main.py`). Ce passage est le seul endroit
#: ou les deux se touchent -- une copie de la table deriverait en silence.
_FORM_TO_KIND = {
    "fail": pr_gate_main.KIND_FAIL,
    "inconclusive": pr_gate_main.KIND_INCONCLUSIVE,
    "dwell": pr_gate_main.KIND_DWELL,
    "out_of_scope": pr_gate_main.KIND_FORK,
}


def _verdict_kind(message: str) -> str:
    """La NATURE du verdict rendu, lue dans sa FORME.

    Une forme inconnue (STARVED, PASS) ne rend aucune nature : le module
    de decision ne connait que les quatre natures qu'il decide, et une
    cinquieme copie de la table serait une seconde definition.
    """
    for form, kind in _FORM_TO_KIND.items():
        if message.startswith(VERDICT_FORMS[form]):
            return kind
    return ""


def _dwell_lift_at(dwell_msg: str) -> str:
    """L'heure de LEVEE du plancher, lue dans le message de l'organe.

    La forme du message vit chez l'emetteur (`scripts/ci/merge_dwell.py`)
    et son inverse aussi (`parse_pending_message`) : l'organe ne la
    rederive pas, il la RELIT. Un message illisible ne degrade que
    l'affichage -- le verdict reste un DWELL, la fusion reste refusee.
    """
    if _merge_dwell is None:
        return ""
    try:
        pending = _merge_dwell.parse_pending_message(dwell_msg or "")
    except Exception:  # pragma: no cover - un parseur qui explose n'est pas un verdict
        return ""
    return str((pending or {}).get("lift_at") or "")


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


# #26364 (T7) : le PLI (le check-run le plus recent par nom) vit dans le
# module de decision, scripts/ci/pr_gate_verdict.py. L'organe le RE-EXPOSE
# sous son nom historique : pr_gate.dedupe_latest est appele par des organes
# tiers (scripts/ci/check_cancelled_only_commits.py,
# scripts/coordination/merge_ready.py), et la surface publique de l'organe
# ne retrecit pas sans etre declaree.
dedupe_latest = pr_gate_verdict.dedupe_latest

# Les aides PRIVEES du module que les tests historiques de l'organe
# appellent sous leur nom (scripts/tests/test_pr_gate.py) sont RE-EXPOSEES
# ici, pour la meme raison : la surface de l'organe ne retrecit pas sans
# etre declaree.
_format_duration = pr_gate_verdict._format_duration
_parse_bad_entry = pr_gate_verdict._parse_bad_entry
_split_bad = pr_gate_verdict._split_bad


# Where the always-on workflow jobs are derived from (rule 8 canary). Resolved
# relative to the repo root: this script lives in scripts/, so its parent is the
# repository root that holds .github/workflows.
DEFAULT_WORKFLOWS_DIR = str(Path(__file__).resolve().parent.parent / ".github" / "workflows")

# Plancher de temps entre le dernier commit de tete et le merge (mandat user
# 2026-09-07). Importe tard et de facon defensive : `pr_gate.py` est le seul
# check requis de `main`, et une ImportError ici bloquerait 100 % des PRs.
# Absent -> le plancher est simplement inapplicable, jamais un refus.
try:  # pragma: no cover - chemin d'import
    from ci import merge_dwell as _merge_dwell
except ImportError:  # pragma: no cover
    try:
        from scripts.ci import merge_dwell as _merge_dwell  # type: ignore
    except ImportError:
        _merge_dwell = None  # type: ignore


def _norm(name: str) -> str:
    """Normalise a check/job name for the delivery canary: lowercase, collapse
    whitespace. Matching is on observed NAMES (the input to `classify`), never on
    the bucket a check landed in, because some always-on jobs are themselves
    advisory (rule 6) and would be diverted out of `ok`.
    """
    return " ".join((name or "").lower().split())


def derive_always_on_jobs(
    workflows_dir: str = DEFAULT_WORKFLOWS_DIR, self_name: str = DEFAULT_SELF_NAME
) -> frozenset[str]:
    """Job names produced by workflows that run on EVERY pull_request (no
    `paths:` filter), excluding this gate's own job.

    These are the canary: a healthy PR always surfaces at least one of them, so
    a settled check set containing NONE means the platform never delivered the
    PR -- the 2026-08-06 (#9858) partial-delivery failure mode, where `pr-gate`
    ran and stabilised while the rest of CI was never created.

    The list is DERIVED, never hardcoded (rule 8 / acceptance criterion 1): a
    baked-in list rots the moment a workflow is added, and a rotten canary is
    worse than none because it blocks with false confidence. Reading the trigger
    from the workflows themselves is what keeps it honest.

    Returns an empty set when the directory is missing, YAML is unavailable, or a
    file fails to parse -- the caller treats an empty set as "canary disabled"
    rather than "nothing is ever-on", because weaponising an unreadable state
    against every PR would deadlock the repository (rule 1's bias-to-fail applies
    to an unreadable VERDICT, not to an unreadable canary roster).
    """
    if yaml is None:
        return frozenset()
    root = Path(workflows_dir)
    if not root.is_dir():
        return frozenset()

    self_norm = _norm(self_name)
    jobs: set[str] = set()
    for yml in sorted(root.glob("*.yml")):
        try:
            data = yaml.safe_load(yml.read_text(encoding="utf-8"))
        except (OSError, yaml.YAMLError):
            continue
        if not isinstance(data, dict):
            continue

        triggers = data.get("on", data.get(True))  # PyYAML may parse `on:` as True
        pr = _pull_request_trigger(triggers)
        if pr is None:
            continue
        # `pr` is truthy when pull_request fires; a dict with `paths`/`paths-ignore`
        # means the workflow is path-filtered and does NOT run on every PR.
        if isinstance(pr, dict) and ("paths" in pr or "paths-ignore" in pr):
            continue

        for jname in _workflow_job_names(data):
            if _norm(jname) == self_norm:
                continue  # never let the gate canary itself
            jobs.add(jname)

    return frozenset(jobs)


def derive_advisory_jobs(workflows_dir: str = DEFAULT_WORKFLOWS_DIR) -> frozenset[str]:
    """Job names produced by workflows whose workflow-level ``name:`` carries
    the ADVISORY_MARKER (case-insensitive). Scans every workflow in the
    directory regardless of trigger or ``paths:`` filter, so a path-filtered
    advisory (rare but legal -- e.g. ``machine-dep-timing-advisory`` only
    runs on notebook-touched PRs) is still picked up.

    Used by ``is_advisory`` to recover the three workflows whose *job* name
    does not carry the marker even though the *workflow* does (the case
    measured on 2026-08-25 that left PRs #12524 and #12783 BLOCKED on the
    PR gate 44h/9h).

    Same robustness contract as ``derive_always_on_jobs``: an unreadable
    state returns an empty set rather than weaponising the gate against
    every PR.
    """
    if yaml is None:
        return frozenset()
    root = Path(workflows_dir)
    if not root.is_dir():
        return frozenset()
    jobs: set[str] = set()
    for yml in sorted(root.glob("*.yml")):
        try:
            data = yaml.safe_load(yml.read_text(encoding="utf-8"))
        except (OSError, yaml.YAMLError):
            continue
        if not isinstance(data, dict):
            continue
        wf_name = (data.get("name") or "").lower()
        if ADVISORY_MARKER not in wf_name:
            continue
        jobs.update(_workflow_job_names(data))
    return frozenset(jobs)


def _pull_request_trigger(triggers: object) -> object:
    """Extract the `pull_request` trigger value from a workflow `on:` field.

    Returns None when pull_request is absent, otherwise the trigger's value
    (True/a list/a dict). Shields `derive_always_on_jobs` from the three YAML
    shapes `on:` can take (scalar, sequence, mapping).
    """
    if isinstance(triggers, str):
        return True if triggers == "pull_request" else None
    if isinstance(triggers, list):
        return "pull_request" if "pull_request" in triggers else None
    if isinstance(triggers, dict):
        return triggers.get("pull_request")
    return None


def _workflow_job_names(data: dict) -> list[str]:
    """The check-run names a workflow produces: each job's `name:` or its key.

    GitHub renders an Actions job's check-run `name` as the job's own `name`
    field (or the job key when `name:` is absent). Workflows with a top-level
    `name:` and a single job render as that job name; matrix/reusable jobs keep
    the job name verbatim. Matching on these derived names is therefore faithful
    to what the API returns under `check-runs[].name`.
    """
    names: list[str] = []
    for jkey, jval in (data.get("jobs") or {}).items():
        if isinstance(jval, dict):
            names.append(jval.get("name") or jkey)
    return names


def derive_declared_timeouts(
    workflows_dir: str = DEFAULT_WORKFLOWS_DIR,
) -> dict[str, int]:
    """Map a job name to its declared ``timeout-minutes``, when unambiguous.

    #15905: the gate annotated a job that had hit its own wall as a "check
    that never concluded". ``Scripts Tests (CPU)`` declares
    ``timeout-minutes: 20`` and was measured six times at 20m21s-20m25s --
    GitHub renders a ``timeout-minutes`` breach as ``conclusion: cancelled``,
    so the conclusion alone cannot tell a wall hit from a runner famine. The
    declared limit lives only in the workflow YAML, so it is read here, the
    same way ``derive_advisory_jobs`` reads the advisory marker.

    A job name is NOT unique across workflows (``sweep``, ``guard``, ``ci``,
    ``build`` and ``target-coverage`` all repeat). A name resolving to several
    DISTINCT limits is dropped rather than guessed: the gate must not name a
    limit it cannot attribute to the check it is looking at. Names resolving
    to one repeated value keep it -- the ambiguity is in the value, not in the
    repetition.

    Same robustness contract as ``derive_advisory_jobs``: an unreadable state
    returns an empty mapping rather than weaponising the gate against every PR.
    """
    if yaml is None:
        return {}
    root = Path(workflows_dir)
    if not root.is_dir():
        return {}
    seen: dict[str, set[int]] = {}
    for yml in sorted(root.glob("*.yml")):
        try:
            data = yaml.safe_load(yml.read_text(encoding="utf-8"))
        except (OSError, yaml.YAMLError):
            continue
        if not isinstance(data, dict):
            continue
        for job_key, job in (data.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            limit = job.get("timeout-minutes")
            if not isinstance(limit, int) or isinstance(limit, bool):
                continue
            name = job.get("name") or job_key
            if isinstance(name, str) and name:
                seen.setdefault(name, set()).add(limit)
    return {
        name: next(iter(limits))
        for name, limits in seen.items()
        if len(limits) == 1
    }


def platform_delivered(checks: Sequence[dict], always_on_jobs: frozenset[str]) -> bool:
    """True when at least one always-on job is represented among observed checks.

    The delivery canary (rule 8). Judges on observed NAMES -- the raw input to
    `classify` -- and deliberately NOT on the `ok` bucket: at least two
    always-on jobs are themselves advisory (e.g. the repo-size advisory and
    former short-header trio, both advisory-diverted) and `classify` diverts a
    non-green advisory out of `ok` into `advisory`. Judging `ok` would therefore
    flag a healthy PR whose only always-on happened to be a red advisory.
    Judging names sidesteps the trap: a delivered advisory job is still present
    by name. The short-header job was retired by c.10330 / PR and is no longer
    part of the always-on set; this comment is kept as a trace for reviewers.

    A check matches an always-on job when the normalised names are equal, or when
    the observed name ends with " / <job>" (GitHub's "<workflow> / <job>"
    rendering for multi-job workflows).

    #29389 : a job in a matrix is OBSERVED with its numeric suffix
    (`Scripts Tests (CPU) (1)`) while the declared name carries none. Without
    that tolerance, the matrix would silence the canary on the very job it
    splits -- the canary would keep the other always-on jobs, but the one
    being split would stop counting.
    """
    observed = {_norm(c.get("name") or "") for c in checks}
    observed_bases = {base_leg_name(name) for name in observed}
    for job in always_on_jobs:
        target = _norm(job)
        if not target:
            continue
        for name in observed:
            if name == target or name.endswith(" / " + target):
                return True
        for base in observed_bases:
            if base == target or base.endswith(" / " + target):
                return True
    return False


def _head_commit_message(repo: str, sha: str) -> str:
    """Message complet du commit de tete (sujet + corps), ou ``""`` si illisible.

    #32688 : une SEULE lecture, faite uniquement quand le canary de la regle 8
    tire -- le chemin nominal ne paie rien. Un echec de lecture ne change pas
    le verdict : il rend ``""`` et le texte du canary reste celui d'aujourd'hui
    (une cause non etablie ne se deduit pas d'un silence).
    """
    try:
        payload = _gh_api(f"repos/{repo}/commits/{sha}")
    except (GateError, OSError, ValueError, TypeError, KeyError):
        return ""
    if not isinstance(payload, dict):
        return ""
    commit = payload.get("commit")
    if not isinstance(commit, dict):
        return ""
    message = commit.get("message")
    return message if isinstance(message, str) else ""


def _canary_verdict(
    checks: Sequence[dict],
    always_on_jobs: frozenset[str],
    head_message: str | None = None,
) -> tuple[int, str] | None:
    """Rule 8: refuse to PASS when the platform did not deliver.

    Returns (1, message) when the canary fires, None when it is disabled (empty
    roster) or satisfied (delivery observed). Only consulted at settle time by
    `wait_and_decide`, so it inherits the `settle_polls` grace period -- a
    freshly-opened PR has that many consecutive quiet polls worth of runway for
    Actions to create its check-runs before the canary draws a conclusion.

    `head_message` (#32688) is the FULL commit message of the head, when the
    caller managed to read it. When it carries a CI-skip marker -- in the
    subject OR in the body -- the verdict NAMES that cause: without it, a
    platform-side red reads like a defect of the PR itself. The addition is a
    complement: the exit code and the PASS/FAIL semantics are untouched, and
    with no message read the text is exactly the one of before.
    """
    if not always_on_jobs:
        return None
    if platform_delivered(checks, always_on_jobs):
        return None
    sample = ", ".join(sorted(always_on_jobs)[:3])
    tail = " ..." if len(always_on_jobs) > 3 else ""
    verdict = (
        VERDICT_FORMS["fail"]
        + "platform did not deliver: no always-on check observed "
        f"(expected one of: {sample}{tail}). A settled set with none of the "
        "always-on workflows means CI was never created for this PR (#9858)."
    )
    verdict += pr_gate_skip_token.verdict_note(head_message or "")
    return 1, verdict


class GateError(RuntimeError):
    """Raised when the check state cannot be established. Always fatal."""


# --- quota verdicts: INCONCLUSIVE, replayable (2026-11-14) ----------------
#
# The installation-quota 403 is a shared, server-side exhaustion with an
# hourly reset: the check state is unreadable because the API refuses to
# answer, NOT because the PR carries a defect. Rule 1 still forbids a PASS,
# but the verdict must not READ like a content verdict, and the chain must
# be able to REPLAY it instead of hunting a defect that does not exist.
#
# The exit code is the contract: 1 is FAIL (a content verdict, rule 1),
# 3 is INCONCLUSIVE (the answer is unknown, replay me). The chainer reads
# the code to tell "fix the PR" from "replay the job".
# #26364 (T7) : la valeur est definie UNE fois, dans le module de decision ;
# l'organe la re-expose sous son nom historique.
QUOTA_INCONCLUSIVE_CODE = pr_gate_main.QUOTA_INCONCLUSIVE_CODE


class QuotaInconclusive(GateError):
    """The installation-quota family at its bound: unreadable, replayable.

    A subclass of `GateError`, so every existing `except GateError` still
    catches it; `main` handles it FIRST, because its verdict differs from
    the generic unreadable state.

    `family` names the bucket that was spent (`installation` or `user`).
    The default keeps the historical bytes for every caller that does not
    say otherwise; the emitter reads it so the text an operator reads
    names the SAME bucket the machine `kind` names (#30383, revue du
    05/12 : le verdict lisible disait « installation » meme quand c'etait
    le seau de l'utilisateur).
    """

    def __init__(self, message: str = "", family: str = "installation") -> None:
        super().__init__(message)
        self.family = family


# --- la boucle d'attente et ses enveloppes -----------------------------------
#
# #26364 (T7) : la COUCHE DE DECISION (le classement des checks, le verdict)
# vit dans le module voisin scripts/ci/pr_gate_verdict.py. Ce qui suit est
# ce qui reste a l'organe : les predicats de l'attente, l'ecriture des
# advisories, et les deux enveloppes (classify, verdict) qui rendent au
# module la main.


def _is_advisory_name(name: str, advisory_jobs: frozenset[str]) -> bool:
    """Whether `name` is routed to the advisory bucket by `classify`.

    Extracted so `classify` and `unconcluded_with_inflight_successor` cannot
    drift: the advisory test consults the job name (conventional path) AND,
    when the job name alone does not match, the workflow-name roster. A second
    copy of this rule would eventually disagree with the first, and the
    disagreement would show up as an advisory check holding the gate open.

    S'y ajoute `REVIEW_ONLY_CHECKS` : un check dont le verdict vit dans la
    review (et non dans le check-run) n'est pas un code rouge a corriger --
    il est range dans le meme seau consultatif, donc il ne bloque ni ne
    tient le gate ouvert.
    """
    if (name or "").strip().lower() in REVIEW_ONLY_CHECKS:
        return True
    workflow_label = "advisory" if name in advisory_jobs else ""
    return bool(is_advisory(name, workflow_label) or workflow_label)


def unconcluded_with_inflight_successor(
    checks: Sequence[dict],
    self_name: str = DEFAULT_SELF_NAME,
    advisory_jobs: frozenset[str] = frozenset(),
) -> list[str]:
    """Blocking check names that never concluded AND whose successor is coming.

    These are the records that must NOT be read as settled. `wait_and_decide`
    calls this before its fail-fast branch: a name here is a supersession in
    progress, not a verdict about the code, so the loop keeps polling (bounded
    by the existing deadline) until the replacement check-run surfaces.

    Reads the `successor_run_inflight` marker attached by
    `mark_inflight_successors`; the `dedupe_latest` call mirrors `classify` so
    both functions judge the SAME entry per name.
    """
    names: list[str] = []
    for check in dedupe_latest(checks):
        name = check.get("name") or "<unnamed>"
        if name == self_name or name.startswith(f"{self_name} /"):
            continue
        if _is_advisory_name(name, advisory_jobs):
            continue
        if (check.get("conclusion") or "").lower() not in CONCLUSION_UNCONCLUDED:
            continue
        if check.get("successor_run_inflight"):
            names.append(name)
    return sorted(names)


def pending_all_queued(
    checks: Sequence[dict],
    self_name: str = DEFAULT_SELF_NAME,
    advisory_jobs: frozenset[str] = frozenset(),
) -> bool:
    """Whether every blocking pending constituent sits at status=queued.

    #13363: under self-hosted pool saturation, a gate waiter polls constituents
    that sit ``queued`` with no runner assigned -- the verdict cannot change
    until a constituent STARTS, so a starved queue entry is parked, not slow.
    True means "waiting cannot change the verdict": every unconcluded blocking
    check is queued (none in_progress). False when no pending constituent
    exists -- the ordinary settle path owns that case.

    The iteration mirrors `classify` (dedupe_latest, self/advisory excluded,
    conclusion-authoritative #14976) so this predicate judges the SAME entry
    per name the wait loop judges.
    """
    saw_pending = False
    for check in dedupe_latest(checks):
        name = check.get("name") or "<unnamed>"
        if name == self_name or name.startswith(f"{self_name} /"):
            continue
        if _is_advisory_name(name, advisory_jobs):
            continue
        if (check.get("conclusion") or "").lower():
            continue
        saw_pending = True
        if (check.get("status") or "").lower() != "queued":
            return False
    return saw_pending


def _advisory_names(
    checks: Sequence[dict],
    advisory_jobs: frozenset[str],
) -> frozenset[str]:
    """Les noms de checks que l'organe classe CONSULTATIFS (regle 6).

    La REGLE -- le marqueur, le predicat `is_advisory` et la composition avec
    le roster des jobs d'un workflow consultatif -- reste dans l'organe :
    c'est elle que le selecteur du balayage relit dans sa SOURCE, et un
    test l'epingle a sa source (#15976). Le module de decision ne redefinit
    donc rien : il recoit le RESULTAT, une donnee.
    """
    return frozenset(
        nom
        for nom in (check.get("name") or "" for check in checks)
        if _is_advisory_name(nom, advisory_jobs)
    )


def classify(
    checks: Sequence[dict],
    self_name: str = DEFAULT_SELF_NAME,
    advisory_jobs: frozenset[str] = frozenset(),
) -> tuple[list[str], list[str], list[str], list[str]]:
    """Classement des checks en quatre seaux -- la DECISION est dans le module.

    #26364 (T7) : le classement vit dans le module voisin
    # scripts/ci/pr_gate_verdict.py -- une fonction PURE (ni reseau, ni
    # horloge, ni disque, ni journal). Son docstring porte le recit des
    # regles (regle 6, #10435, #14976, #15693, #15905) ; l'organe garde
    # l'ecriture des advisories et la boucle d'attente.

    Le vocabulaire des conclusions (CONCLUSION_OK, CONCLUSION_BAD,
    # CONCLUSION_UNCONCLUDED) reste pose par l'organe : le module
    # l'APPLIQUE, il ne le redefinit pas. Une seule definition, jamais deux.

    Il en va de meme pour la REGLE consultative (regle 6) : le marqueur et
    le predicat `is_advisory` sont EPINGLES a leur source (#15976 -- le
    selecteur du balayage en porte une copie INLINE), ils restent donc dans
    l'organe. L'organe RESOUT la decision (les noms consultatifs) et la
    rend au module sous forme de DONNEES : le module ne reconnait aucun
    marqueur, il range les checks dans les quatre seaux.
    """
    return pr_gate_verdict.classify(
        checks,
        self_name,
        _advisory_names(checks, advisory_jobs),
        ok_conclusions=CONCLUSION_OK,
        bad_conclusions=CONCLUSION_BAD,
        unconcluded_conclusions=CONCLUSION_UNCONCLUDED,
    )


def _report_advisory(advisory: Sequence[str]) -> None:
    """Print non-green advisory checks. Never affects the exit code (rule 6).

    Printing is the whole point: the gate must not be the reason an advisory
    signal disappears. The label posted by the advisory workflow itself remains
    the durable carrier -- this line only keeps it visible in the gate's own log.
    """
    for entry in advisory:
        print(f"[pr-gate] advisory (not blocking): {entry}", flush=True)


def verdict(
    pending: Sequence[str],
    bad: Sequence[str],
    settled: bool,
    *,
    declared_timeouts: "Mapping[str, int] | None" = None,
    note: str = "",
) -> tuple[int, str]:
    """Final decision. Returns (exit_code, human message).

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

    #26364 (T7) : la DECISION (le code, la nature du verdict, le detail
    # du message) vit dans le module voisin
    # scripts/ci/pr_gate_verdict.py ; l'organe garde la FORME du verdict
    # (VERDICT_FORMS), qu'il est seul a poser -- c'est elle que le
    # selecteur du balayage relit dans sa source. Le recit des regles
    # (regle 1, #13510, #11751, #14976, #15693, #15905) est dans le
    # module.

    #30481 (C3) : `note` est la note de MESURE, calculee par
    `pr_gate_verdict.skipped_only_note` : un agregat compose uniquement
    de jobs SAUTES ne dit rien du code, et le PASS le dit au lieu de
    se lire comme une mesure. La note ne touche qu'a la branche PASS.
    """
    outcome = pr_gate_verdict.verdict(
        pending, bad, settled, declared_timeouts=declared_timeouts, note=note
    )
    return outcome.code, VERDICT_FORMS[outcome.kind] + outcome.detail


# --- network layer ----------------------------------------------------------
#
# The shared installation token is capped at 1000 requests/hour (#25510), and
# this gate is one of its largest consumers: `fetch_checks` polls `check-runs`
# (one call per page) plus `/status` for every head every `--poll-sec` (30 s).
# A 304 from the Checks API costs NO installation quota (measured: `remaining`
# unchanged before and after a conditional re-read). So repeated reads of the
# SAME path are made CONDITIONAL: the response's `Etag` is sent back as
# `If-None-Match`, and a 304 re-uses the last body we read for that path.
#
# Two invariants from the #17262 / #15342 line stay intact:
#   * a 304 is a SUCCESS -- it re-uses the last readable body;
#   * an unreadable read -- a non-zero exit, OR a 200 whose body is not JSON --
#     is a FAILURE (GateError), never a silent reuse of a stale body.
# The two counters below make the per-run consumption measurable (T-I point 1)
# instead of estimated; `_entry` prints them once at the end of every run.
_GH_API_CALLS = 0
_GH_API_304 = 0
# path -> (etag, last readable body). Keyed by the FULL request path, so each
# (sha, page) of `check-runs` and each `/status` / `actions/runs` is distinct:
# a changed head is a new path and thus a fresh 200, never a stale 304.
_GITHUB_READ_CACHE: dict[str, tuple[str, object]] = {}
# #30383 -- the per-run total is not actionable on its own: "17 calls" says
# nothing about WHERE they go, and the batchable class (N unit reads of one
# listing) hides inside it. Each call is therefore tallied under a FAMILY
# label -- ids, SHAs and pagination elided -- and `_print_api_quota_summary`
# prints the breakdown, so the next reduction targets the real consumer
# instead of the suspected one. Pure bookkeeping: no call is added, removed
# or reordered by the tally itself.
_GH_API_CALLS_BY_ENDPOINT: dict[str, int] = {}

# Ordered: the first pattern that matches wins, so the deeper paths are
# tested before their prefixes (`check-runs/<id>` PATCH before `check-runs`
# POST, `actions/runs/<id>/jobs` before the bare runs listing).
_ENDPOINT_FAMILIES: "tuple[tuple[re.Pattern[str], str], ...]" = (
    (re.compile(r"/commits/[^/]+/check-runs"), "commits/check-runs"),
    (re.compile(r"/commits/[^/]+/status"), "commits/status"),
    (re.compile(r"/actions/runs/[^/]+/jobs"), "actions/runs/jobs"),
    (re.compile(r"/actions/runs/[^/]+/cancel"), "actions/runs/cancel"),
    (re.compile(r"/actions/runs"), "actions/runs"),
    (re.compile(r"/actions/jobs/"), "actions/jobs (one per id)"),
    (re.compile(r"/check-runs/\d+"), "check-runs/<id> (PATCH)"),
    (re.compile(r"/check-runs$"), "check-runs (POST)"),
)


def _endpoint_family(path: str) -> str:
    """Stable family label of a `gh api` path, for the quota breakdown.

    Ids, SHAs and pagination are elided so one endpoint groups into one line;
    an unknown path keeps its own bare form so a new consumer appears in the
    tally instead of vanishing into an "other" bucket.
    """
    bare = path.split("?", 1)[0]
    for pattern, label in _ENDPOINT_FAMILIES:
        if pattern.search(bare):
            return label
    return bare


def _gh_http_status(header_block: str) -> int:
    """Status code from a `gh api -i` header block (line 1: `HTTP/2.0 200 OK`)."""
    parts = header_block.splitlines()[0].split() if header_block else []
    return int(parts[1]) if len(parts) >= 2 else 0


def _gh_etag(header_block: str) -> str | None:
    for line in header_block.splitlines():
        if line.lower().startswith("etag:"):
            return line.split(":", 1)[1].strip()
    return None


def _gh_ratelimit_reset(header_block: str) -> float | None:
    """The `x-ratelimit-reset` instant of a failed read, in epoch seconds.

    `None` when the header is absent or unparsable -- the waiter then
    keeps its own escalating schedule (#17681). The value is a
    GitHub-provided timestamp, never computed here.
    """
    for line in header_block.splitlines():
        if line.lower().startswith("x-ratelimit-reset:"):
            try:
                return float(line.split(":", 1)[1].strip())
            except ValueError:
                return None
    return None


def _gh_api(path: str) -> object:
    """Call `gh api <path>` and parse JSON. Any failure is fatal (rule 1).

    Repeated reads of the same path are conditional (#25510 T-I): a stored
    `Etag` is sent as `If-None-Match`, and a 304 re-uses the last body we read
    for that path (a 304 costs no installation quota). The HTTP status is read
    from the `-i` header block BEFORE the returncode is judged, because
    `gh api` exits 1 on a 304 (measured) -- a 304 with a cached body is a
    success on any rc. Any OTHER non-zero exit, or a 200 whose body is not
    JSON, is a GateError: an unreadable state is a failure, never a pass, and
    never a silent reuse of a stale body.
    """
    global _GH_API_CALLS, _GH_API_304
    _GH_API_CALLS += 1
    family = _endpoint_family(path)

    entry = _GITHUB_READ_CACHE.get(path)
    etag = entry[0] if entry else None

    try:
        cmd = ["gh", "api", "-i"]
        if etag:
            cmd += ["-H", f"If-None-Match: {etag}"]
        cmd.append(path)
        completed = subprocess.run(
            cmd,
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            check=False,
        )
    except FileNotFoundError as exc:  # pragma: no cover - environment problem
        raise GateError(f"gh CLI not available: {exc}") from exc

    # `gh api -i` prints the status line + headers, a blank line, then body.
    # The status is read from that header block BEFORE the returncode is judged:
    # `gh api` exits 1 on a 304 (measured -- stdout `HTTP/2.0 304 Not Modified`,
    # stderr `gh: HTTP 304`), so a 304 must be resolved as a success first.
    header_block, _, body_text = completed.stdout.partition("\n\n")
    status = _gh_http_status(header_block)

    if status == 304:
        # Unchanged since our stored Etag: re-use the last readable body, on
        # any rc. (We only send If-None-Match when we have one, so `entry` is
        # set here.) A deepcopy: the cache must not alias a caller's object.
        _GH_API_304 += 1
        if entry is None:
            raise GateError(f"gh api {path} returned 304 with no cached body")
        return copy.deepcopy(entry[1])

    # A read that is NOT a 304 may consume quota: a 200, a 404 and a 403 all
    # count against the rate limit. The 304 is served from the cache and
    # costs nothing -- so the per-family tally, whose line is named
    # « api-quota by endpoint », counts it nowhere (#30383, revue du 05/12 :
    # le total etait incremente AVANT la requete, et une lecture gratuite
    # paraissait bruler un seau). The 304 count stays on its own line.
    _GH_API_CALLS_BY_ENDPOINT[family] = (
        _GH_API_CALLS_BY_ENDPOINT.get(family, 0) + 1
    )

    # Any OTHER non-zero exit is an unreadable read: fatal, never a cache-reuse.
    if completed.returncode != 0:
        exc = GateError(
            f"gh api {path} failed (exit {completed.returncode}, HTTP {status}): "
            f"{completed.stderr.strip()[:400]}"
        )
        # The reset instant of the installation quota, when the API told
        # us (the `x-ratelimit-reset` header). Absent on some failures:
        # the waiter then falls back on its own backoff schedule.
        exc.reset_epoch = _gh_ratelimit_reset(header_block)
        raise exc

    new_etag = _gh_etag(header_block)
    try:
        body = json.loads(body_text)
    except json.JSONDecodeError as exc:
        raise GateError(f"gh api {path} returned non-JSON: {exc}") from exc
    if new_etag:
        # Store a copy so a caller mutating the returned body can't corrupt the
        # cache that a later 304 would re-use.
        _GITHUB_READ_CACHE[path] = (new_etag, copy.deepcopy(body))
    return body


# --- transient vs permanent API failures (#17262) ---------------------------
#
# `_gh_api` is fatal on any failure, and rule 1 says an unreadable state is a
# failure, never a pass. That stays. What #17262 measured is a narrower defect:
# the wait loop's whole design is to NOT conclude too early -- 90 polls of 30 s,
# a delivery canary, and even a re-read at the deadline added by #11751 because
# a timeout falling between two polls fabricated a false FAIL -- yet a SINGLE
# transient API error abandoned all 90 polls. `fetch_checks` calls `_gh_api`
# once per page plus once for `/status`, so any one of them returning a 403
# killed the entire wait. Four PRs carried that red on 2026-09-21 with no
# content defect: the gate could not read, and rendered a FAIL
# indistinguishable from a red check.
#
# The classification is deliberately asymmetric. Only a *recognised* transient
# signature is retried; every permanent signature -- and anything unrecognised
# -- fails immediately, exactly as before. The default direction of an unknown
# error is therefore "fatal", which is the rule-1-preserving side.
PERMANENT_API_MARKERS = (
    " 404",
    "not found",
    "no commit found",
)
TRANSIENT_API_MARKERS = (
    "rate limit",
    " 403",
    " 429",
    " 500",
    " 502",
    " 503",
    " 504",
    "timed out",
    "timeout",
    "non-json",
    "connection reset",
    "connection refused",
    "could not resolve host",
    "tls handshake",
    "unexpected eof",
    "server error",
)

# #26364 (T7) : les bornes de la re-tentative sont DEFINIES dans le module
# de decision (`scripts/ci/pr_gate_wait.py`), qui les consomme. Elles sont
# reprises ici sous le nom de l'organe : la chaine et ses tests les lisent
# par ce nom, et la surface publique de `pr_gate` ne retrecit pas.
MAX_CONSECUTIVE_TRANSIENT_RETRIES = pr_gate_wait.MAX_CONSECUTIVE_TRANSIENT_RETRIES
QUOTA_BACKOFF_SEC = pr_gate_wait.QUOTA_BACKOFF_SEC
QUOTA_MAX_WAIT_SEC = pr_gate_wait.QUOTA_MAX_WAIT_SEC


def _is_transient_api_error(exc: BaseException) -> bool:
    """True when re-reading could plausibly succeed.

    Permanent signatures win over transient ones, and an unrecognised error is
    NOT transient: an unknown failure keeps the historical fatal behaviour.
    """
    text = str(exc).lower()
    if any(marker in text for marker in PERMANENT_API_MARKERS):
        return False
    return any(marker in text for marker in TRANSIENT_API_MARKERS)


# --- installation-quota family (#17681) ---------------------------------------
#
# The #17262 markers lump every "rate limit"/403 together, but the burst
# measured on 2026-09-24 is a different animal: `rate limit exceeded for
# installation` is the GitHub App INSTALLATION quota -- exhausted server-side,
# shared by every job running on GITHUB_TOKEN and every local session holding
# the app token, and reset hourly on GitHub's side. A hiccup-sized 30 s x 5
# retry cannot cross that window (#17681: 7 required-check FAILURES in 3 min,
# all constituents green). The retry COUNT stays capped as before; what
# changes is the SPACING: an escalating schedule that rides out a minutes-long
# burst inside the SAME absolute deadline, never extending `--timeout-min`.
# Rule 1 is untouched -- a state still unreadable at the bound still ends in
# the replayable INCONCLUSIVE naming the quota family (#26542), so an
# infrastructure outage is never hunted as a content defect (and never flips
# to a pass).
INSTALLATION_QUOTA_MARKERS = (
    # Verbatim production signature, #17262/#17681:
    #   gh: API rate limit exceeded for installation. (HTTP 403)
    "rate limit exceeded for installation",
)
# #30383 -- the second bucket. The installation quota is the App's, shared by
# every job on GITHUB_TOKEN; the USER quota is the token holder's own, shared
# by every local lane that posted under the same login, and it was falling on
# the generic transient path (5 x poll_sec, then a bare GateError) -- a state
# indistinguishable from a red check once the gate concluded. Same posture as
# the installation family (bounded wait, replayable INCONCLUSIVE, never a
# pass), distinct NAME so the measurement tells the two buckets apart.
# Verbatim signature: `gh: API rate limit exceeded for user ID 12345. (HTTP 403)`
USER_QUOTA_MARKERS = ("rate limit exceeded for user",)
QUOTA_FAMILY_MARKERS: "tuple[tuple[str, tuple[str, ...]], ...]" = (
    ("installation", INSTALLATION_QUOTA_MARKERS),
    ("user", USER_QUOTA_MARKERS),
)
# #30383 (revue du 05/12, R1) -- le texte que LIT l'operateur nomme le seau.
# Le `kind` machine disait deja `quota-user` ; la prose du verdict, du resume
# et du motif d'auto-annulation disait « installation » dans les deux cas. Une
# seule table pour les trois emetteurs : le nom ne peut plus deriver.
_QUOTA_BUCKET_PROSE = pr_gate_main.QUOTA_BUCKET_PROSE
# Le resume d'etape dit « epuise » (sans e) : octets historiques conserves.
_QUOTA_BUCKET_SUMMARY = {
    "installation": "quota d'installation GitHub App epuise",
    "user": "quota utilisateur epuise (jeton du titulaire)",
}
_QUOTA_CANCEL_REASON = pr_gate_main.QUOTA_CANCEL_REASON


def quota_family(exc: BaseException) -> str | None:
    """The exhausted-quota bucket behind a read failure, or None.

    `"installation"` and `"user"` are both hourly, both shared, and both
    reset server-side -- but they are DIFFERENT buckets with different
    holders, and the gate used to answer only the first. Naming the second
    (instead of letting it fall on the generic transient path) is what lets a
    lane tell "the fleet's App quota is spent" from "this login's own quota is
    spent" without reading a prose message.
    """
    text = str(exc).lower()
    for family, markers in QUOTA_FAMILY_MARKERS:
        if any(marker in text for marker in markers):
            return family
    return None


def _is_quota_error(exc: BaseException) -> bool:
    """True for any quota bucket the gate waits out and replays by name."""
    return quota_family(exc) is not None


# #26364 (T7) : la lecture d'un seau est definie UNE fois, dans le module de
# decision ; l'alias garde le nom historique (`pr_gate._quota_bucket_prose`).
_quota_bucket_prose = pr_gate_main.quota_bucket_prose


def _quota_bucket_summary(family: str) -> str:
    """Same discipline for the step summary: the bucket, or the historical bytes."""
    return _QUOTA_BUCKET_SUMMARY.get(
        family, _QUOTA_BUCKET_SUMMARY["installation"]
    )


def _quota_family_of(message: str) -> str:
    """The bucket a RENDERED INCONCLUSIVE verdict names, from its own detail.

    The detail carries `<family>-quota read failure(s)`; `parse_inconclusive_message`
    is the single reader of that format, so the summary cannot name a bucket
    the verdict did not.
    """
    kind = (parse_inconclusive_message(message) or {}).get("kind")
    return "user" if kind == "quota-user" else "installation"


def _is_installation_quota_error(exc: BaseException) -> bool:
    """True for the GitHub App installation-quota 403 family (#17681).

    A strict subset of the transient family, recognised by the *measured*
    signature only: an unknown 403 stays on the generic transient path
    (5 x poll_sec) rather than inheriting the long backoff unearned.
    """
    return quota_family(exc) == "installation"


# #26364 (T7) : le format du message de borne est defini UNE fois, dans le
# module de decision (`scripts/ci/pr_gate_wait.py`), qui le rend lui-meme.
# L'alias garde le nom historique -- `pr_gate._quota_inconclusive_message` est
# lu par la chaine et par ses tests -- et garantit que les deux sorties de
# la borne (le plafond lui-meme, la sortie sur reset lointain) rendent le
# MEME texte.
_quota_inconclusive_message = pr_gate_wait.quota_inconclusive_message


def _gh_api_post(path: str, fields: dict[str, str]) -> dict:
    """Call `gh api -X POST <path>` with one `-f key=value` per field.

    Mirror of :func:`_gh_api` for the Checks-API writes the re-aggregation path
    needs (#10433 item-1). Any failure is fatal to the caller (rule 1); the
    orchestrator wraps it so a POST failure never flips a verdict.
    """
    cmd = ["gh", "api", "-X", "POST", path]
    for key, value in fields.items():
        cmd += ["-f", f"{key}={value}"]
    try:
        completed = subprocess.run(
            cmd,
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            check=False,
        )
    except FileNotFoundError as exc:  # pragma: no cover - environment problem
        raise GateError(f"gh CLI not available: {exc}") from exc

    if completed.returncode != 0:
        raise GateError(
            f"gh api -X POST {path} failed (exit {completed.returncode}): "
            f"{completed.stderr.strip()[:400]}"
        )
    body = completed.stdout.strip()
    if not body:
        return {}
    try:
        return json.loads(body)
    except json.JSONDecodeError as exc:
        raise GateError(f"gh api -X POST {path} returned non-JSON: {exc}") from exc


def _gh_api_patch(path: str, fields: dict[str, str]) -> dict:
    """Call `gh api -X PATCH <path>` with one `-f key=value` per field.

    Same contract as :func:`_gh_api_post`: raises `GateError` on any failure,
    so the caller decides whether that is fatal (rule 1) or a degradation.
    """
    cmd = ["gh", "api", "-X", "PATCH", path]
    for key, value in fields.items():
        cmd += ["-f", f"{key}={value}"]
    try:
        completed = subprocess.run(
            cmd,
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            check=False,
        )
    except FileNotFoundError as exc:  # pragma: no cover - environment problem
        raise GateError(f"gh CLI not available: {exc}") from exc

    if completed.returncode != 0:
        raise GateError(
            f"gh api -X PATCH {path} failed (exit {completed.returncode}): "
            f"{completed.stderr.strip()[:400]}"
        )
    body = completed.stdout.strip()
    if not body:
        return {}
    try:
        return json.loads(body)
    except json.JSONDecodeError as exc:
        raise GateError(f"gh api -X PATCH {path} returned non-JSON: {exc}") from exc


# #30383 -- one listing, many readers. `own_job_id` (publication, twice per
# run) and `_annotate_runner_deaths` (one red per check-run) both needed job
# objects of the SAME runs, and each paid its own read: N unit reads where one
# listing answers for the whole run. The cache lives for the process, keyed by
# run id -- a run's job list only grows while the gate is what is being
# measured, and a stale page can only LOSE an annotation, never flip a verdict.
_JOBS_BY_RUN: dict[str, list[dict]] = {}


def _jobs_of_run(repo: str, run_id: str, *, fetch=None) -> list[dict]:
    """Every job of one workflow run (`actions/runs/<id>/jobs`, paginated).

    Paginated for the reason #15749 measured: a run carrying more than 100
    jobs leaves the tail off page 1, and a missed job silently degrades its
    consumer (no verdict published, no runner-death annotation). `total_count`
    is the authoritative stop condition; a partial page is the defensive
    fallback that also terminates total_count-less payloads.

    Cached per run id for the process lifetime -- the two consumers above read
    the SAME listing once. A test-injected `fetch` bypasses the cache so every
    fixture stays hermetic, and a failed read raises instead of caching.
    """
    if fetch is None and run_id in _JOBS_BY_RUN:
        return _JOBS_BY_RUN[run_id]
    api = fetch if fetch is not None else _gh_api
    jobs: list[dict] = []
    page = 1
    while True:
        payload = api(
            f"repos/{repo}/actions/runs/{run_id}/jobs?per_page=100&page={page}"
        )
        if not isinstance(payload, dict):
            raise GateError(f"unexpected jobs payload for run {run_id}")
        page_jobs = [
            job for job in (payload.get("jobs") or []) if isinstance(job, dict)
        ]
        jobs.extend(page_jobs)
        if len(page_jobs) < 100:
            break
        total = payload.get("total_count")
        if total is not None and page * 100 >= total:
            break
        page += 1
    if fetch is None:
        _JOBS_BY_RUN[run_id] = jobs
    return jobs


def own_job_id(
    repo: str,
    run_id: str,
    job_name: str,
    run_attempt: "str | None" = None,
    *,
    fetch=None,
) -> "int | None":
    """The check-run id of OUR OWN job, or None when it cannot be resolved.

    A job IS a check-run: `GET /actions/runs/<id>/jobs` reports `id`, and the
    Checks API serves that same number (`/check-runs/<id>`) -- measured on
    job 103506691766, whose `check_run_url` ends in its own job id.

    `run_attempt` filters out the superseded attempts a re-run leaves in the
    same listing; without it the first name match could be a previous
    attempt's check-run, whose output nothing will ever read again.

    The listing is paged through (per_page=100): our job may sit past the
    first hundred (#15749). Exhausting the pages without a match still
    yields None -- the degradation is unchanged, never a verdict flip.
    """
    for job in _jobs_of_run(repo, run_id, fetch=fetch):
        if run_attempt is not None and str(job.get("run_attempt")) != str(run_attempt):
            continue
        if job.get("name") == job_name:
            return job.get("id")
    return None


def publish_check_run_output(
    repo: str,
    run_id: str,
    job_name: str,
    code: int,
    message: str,
    advisory: Sequence[str] = (),
    run_attempt: "str | None" = None,
    *,
    fetch=None,
    patch=None,
) -> bool:
    """PATCH the verdict onto the AUTO check-run's `output` (acceptance 1).

    Why PATCH and not POST. A second check-run bearing the required name
    lands in a FOREIGN check suite and GitHub ANDs the two, so a posted
    verdict never replaces a stale one -- the measurement that removed
    POSTing from pr-gate-stale-sweep.yml (78 PRs blocked, #11519) and the
    reason `pr-gate-rerun.yml` re-runs the original run instead of posting
    beside it. PATCH edits the check-run IN PLACE, in its own suite, which is
    what `gh run rerun` does for the conclusion -- and what the conclusion's
    MOTIVE needs just as much.

    The PATCH must be authenticated by a GitHub App: a PAT is refused with
    "You must authenticate via a GitHub App" (measured 2026-09-12). The job's
    own `GITHUB_TOKEN` is an installation token of the app that owns this
    check-run, which is why the call is made from inside the job and with
    that token.

    Returns True when the output was written. Every other outcome -- no job
    id resolvable, token refused, fork PR (read-only token), network -- is
    False plus a warning to the log. Publication must never flip a verdict:
    the exit code and the log line stay the source of truth.
    """
    try:
        job_id = own_job_id(
            repo, run_id, job_name, run_attempt, fetch=fetch
        )
    except GateError as exc:
        print(f"[pr-gate] WARN -- check-run id unresolved: {exc}", flush=True)
        return False
    if not job_id:
        print(
            f"[pr-gate] WARN -- no job named {job_name!r} in run {run_id}; "
            "check-run output not published",
            flush=True,
        )
        return False

    title = message.splitlines()[0] if message else job_name
    writer = patch if patch is not None else _gh_api_patch
    try:
        writer(
            f"repos/{repo}/check-runs/{job_id}",
            {
                "output[title]": f"{job_name}: {title}"[:255],
                "output[summary]": verdict_body(message, advisory),
            },
        )
    except GateError as exc:
        print(f"[pr-gate] WARN -- check-run output not published: {exc}", flush=True)
        return False
    return True


# Seconds to hold the step open after a successful self-cancel POST, so the
# cancellation signal reaches the runner BEFORE this process exits. Exiting
# first would complete the run as FAILURE and make the cancel a no-op -- the
# exact red lie #13510 removes. The signal lands in ~1-5 s; 15 s bounds the
# wait well above that while staying far under any job budget.
CANCEL_GRACE_SEC = 15.0


def cancel_own_run(repo: str, run_id: str) -> bool:
    """POST the Actions cancel endpoint for OUR OWN run (#13510).

    Boolean by design, unlike the GateError-raising neighbours: a refused
    cancel (run already completing, permissions hiccup, gh absent) is a
    degraded rendering, not an unknown state -- the caller keeps exit 1
    (rule 1) and the leg concludes FAILURE exactly as before this change.
    """
    try:
        completed = subprocess.run(
            ["gh", "api", "-X", "POST",
             f"repos/{repo}/actions/runs/{run_id}/cancel"],
            capture_output=True,
            text=True, encoding="utf-8", errors="replace",
            check=False,
        )
    except FileNotFoundError:
        print("[pr-gate] WARN -- gh CLI not available for self-cancel", flush=True)
        return False
    if completed.returncode != 0:
        print(
            f"[pr-gate] WARN -- self-cancel refused (exit "
            f"{completed.returncode}): {completed.stderr.strip()[:300]}",
            flush=True,
        )
        return False
    return True


def _foreign_suite_detail(response: dict, name: str) -> str | None:
    """#21505 : message d'avertissement quand un check-run porte a la creation
    dans une suite ETRANGERE, sinon None.

    L'endpoint `POST /repos/.../check-runs` ne porte AUCUN selecteur de suite :
    GitHub rattache le run a la suite qu'il resout pour (app, commit). Mesure
    sur #18985 : la jambe `PR gate` a atterri dans la suite CodeQL `dynamic`
    (run non relancable) et le rouge n'a plus pu etre remplace. Le tell est la
    `details_url` : une suite d'Actions workflow pointe vers
    `/actions/runs/<id>/...` ; une URL qui n'en porte PAS le segment signale
    une suite etrangere. On la signale AU MOMENT du POST (la creation fabrique
    la condition en silence), en nommant `check_suite.id`.
    """
    if not isinstance(response, dict):
        return None
    details_url = response.get("details_url") or ""
    if not details_url or "/actions/runs/" in details_url:
        return None
    suite = response.get("check_suite") or {}
    suite_id = suite.get("id") if isinstance(suite, dict) else None
    return (
        f"[pr-gate] WARN -- check-run `{name}` poste dans une suite ETRANGERE "
        f"(details_url hors /actions/runs/) : suite id={suite_id} ; une suite "
        f"`dynamic`/etrangere n'est pas relancable, le rouge ne sera pas "
        f"remplace par le sweep (#21505)."
    )


def post_check_run(
    repo: str,
    sha: str,
    name: str,
    code: int,
    message: str,
    *,
    poster=None,
) -> dict:
    """POST a completed check-run onto ``sha`` via the Checks API.

    The ``workflow_run`` re-aggregation job (#10433 item-1) re-runs the verdict
    but cannot rely on the job's auto check-run: for ``workflow_run``,
    ``GITHUB_SHA`` is the *default-branch* commit, so the auto check-run lands
    there and is invisible to the PR head's ``mergeState``. This POSTs a fresh
    check-run onto the PR head SHA (``head_sha``) so the re-aggregated
    conclusion surfaces on the PR.

    ``code`` follows :func:`main`'s convention: 0 = success, 1 = failure.
    ``poster`` is injectable so unit tests can assert the payload without the
    network. Resolved at call time (not bound at definition) so monkeypatching
    ``pr_gate._gh_api_post`` is seen by the default path.
    """
    if poster is None:
        poster = _gh_api_post
    title = message.splitlines()[0] if message else name
    fields = {
        "name": name,
        "head_sha": sha,
        "status": "completed",
        "conclusion": "success" if code == 0 else "failure",
        "output[title]": f"{name}: {title}"[:255],
        "output[summary]": message or title,
    }
    response = poster(f"repos/{repo}/check-runs", fields)
    warning = _foreign_suite_detail(response, name)
    if warning:
        print(warning, flush=True)
    return response


def _attribuer_le_statut_du_lot(checks: list[dict], repo: str, sha: str) -> None:
    """Pose l'auteur du statut du lot sur les checks qui portent son contexte.

    La liste `/statuses` est rendue du plus recent au plus ancien : le
    PREMIER statut du contexte du lot pose par le COORDINATEUR est donc le
    plus recent de ceux-la. Un statut du meme contexte pose par un AUTRE
    jeton n'est pas celui du lot : il ne le masque pas, il est ecarte.

    L'ETAT du lot est celui de CE statut-la -- c'est le meme controle que
    `lot_reel.statut_du_lot` applique deja. La coherence est exigee : le
    resume `/status` ne rend qu'un statut par contexte, le plus recent de
    TOUS, et un tiers peut y poser le sien. Sans cette coherence, un tiers
    ferait passer un lot ROUGE du coordinateur pour un lot VERT.

    Fail-CLOSED : sans auteur attribuable (liste illisible, statut absent,
    aucun statut du lot pose par le coordinateur, etat incoherent), le check
    reste SANS auteur -- et `matrix_legs.lot_credible` ne le credite donc
    pas : les jambes annulees restent bloquantes, ce qui est le sens d'une
    porte (#33864, point 2).
    """
    statuts = _gh_api(f"repos/{repo}/commits/{sha}/statuses?per_page=100")
    etat_du_lot = None
    if isinstance(statuts, list):
        for statut in statuts:
            if not isinstance(statut, dict):
                continue
            if statut.get("context") != CONTEXTE_DU_LOT:
                continue
            createur = statut.get("creator")
            if not isinstance(createur, dict):
                continue
            if createur.get("login") != COORDINATEUR:
                continue
            etat_du_lot = (statut.get("state") or "").lower()
            break
    for check in checks:
        if check.get("name") == CONTEXTE_DU_LOT:
            if etat_du_lot is not None and etat_du_lot == (check.get("conclusion") or "").lower():
                check["auteur"] = COORDINATEUR


def fetch_checks(repo: str, sha: str) -> list[dict]:
    """Union of check runs and legacy commit statuses for one SHA."""
    checks: list[dict] = []

    # Paginate check-runs (per_page=100 cap): judging a subset of the runs on a
    # busy SHA would silently drop verdicts. total_count is the authoritative
    # stop condition; an empty page is the defensive fallback.
    page = 1
    while True:
        runs = _gh_api(
            f"repos/{repo}/commits/{sha}/check-runs?per_page=100&page={page}"
        )
        if not isinstance(runs, dict):
            break
        page_runs = runs.get("check_runs", [])
        for run in page_runs:
            checks.append(
                {
                    "name": run.get("name"),
                    "status": run.get("status"),
                    "conclusion": run.get("conclusion"),
                    "started_at": run.get("started_at"),
                    # #15905: `completed_at` is carried so an unconcluded check
                    # can report how long it actually ran. Without it the gate
                    # cannot tell a wall hit from an unknown-cause cancellation,
                    # and the timeout clause below is silently unreachable --
                    # measured on #15778/#15836/#15877, where the API returns
                    # the field but this projection dropped it.
                    "completed_at": run.get("completed_at"),
                    # #17031/#17364: the check-run's `details_url` is the
                    # ONLY way to trace a check back to the Actions job
                    # behind it (`/actions/runs/<run_id>/job/<job_id>`).
                    # #17031 needs it to ask the successor question in
                    # `mark_inflight_successors` (cancelled-from-famine vs
                    # cancelled-because-superseded); #17364's runner-death
                    # annotation reads the job's steps through it. Dropping
                    # it would make both enrichments inert in production
                    # while synthetic fixtures (which set it by hand) stay
                    # green -- the exact #15905 shape, twice.
                    "details_url": run.get("details_url"),
                    "id": run.get("id"),
                }
            )
        if not page_runs:
            break
        total = runs.get("total_count")
        if total is not None and len(checks) >= total:
            break
        page += 1

    combined = _gh_api(f"repos/{repo}/commits/{sha}/status")
    if isinstance(combined, dict):
        for status in combined.get("statuses", []):
            state = (status.get("state") or "").lower()
            checks.append(
                {
                    "name": status.get("context"),
                    "status": "in_progress" if state == "pending" else "completed",
                    "conclusion": {
                        "success": "success",
                        "failure": "failure",
                        "error": "failure",
                    }.get(state, "" if state == "pending" else state),
                    "started_at": status.get("created_at"),
                    # Legacy statuses expose `updated_at`, not `completed_at`
                    # (#15905): same duration, different field name.
                    "completed_at": status.get("updated_at"),
                    "id": status.get("id"),
                }
            )

    # #33864 (point 2) : la porte lisait le statut du lot SANS verifier qui
    # l'avait pose. Tout jeton du depot peut poser un statut : un statut pose
    # par un tiers blanchissait une jambe annulee, c'est-a-dire la porte
    # acceptait qu'une suite lourde N'AVAIT PAS mesuree. Le resume `/status`
    # ne nomme pas l'auteur -- la LISTE `/statuses` le nomme, c'est la surface
    # que `lot_reel.statut_du_lot` lit deja. Cette lecture n'est payee que si
    # un statut porte le contexte du lot : le chemin nominal ne paie rien.
    if any(check.get("name") == CONTEXTE_DU_LOT for check in checks):
        _attribuer_le_statut_du_lot(checks, repo, sha)

    # #17031: a `cancelled` conclusion is in CONCLUSION_BAD on the premise that
    # "after de-duplication it can no longer mean superseded". That premise has
    # one hole, and it is the whole of this fix: `dedupe_latest` compares
    # CHECK-RUNS, so a supersession whose replacement run has not created its
    # check-run YET is invisible to it. Measured on PR #17031 -- two
    # `pull_request` deliveries 2 s apart, the first wave cancelled by the
    # per-PR `cancel-in-progress` group, and the gate settled at 07:20:46: 26 s
    # after the second wave was created and 59 s BEFORE the successor check-run
    # of `Scripts Tests (CPU)` even started. It published a permanent FAIL
    # naming two cancelled checks whose successors both went green, and that
    # verdict could only be cleared by a hand re-run.
    #
    # The runs list is fetched ONLY when an unconcluded record is present (the
    # common PR has none), so the extra call is not paid on the happy path.
    if any(
        (check.get("conclusion") or "").lower() in CONCLUSION_UNCONCLUDED
        for check in checks
    ):
        mark_inflight_successors(checks, _fetch_workflow_runs(repo, sha))

    return sans_jambes_jugees_par_le_lot(checks, CONCLUSION_UNCONCLUDED)


def _fetch_workflow_runs(repo: str, sha: str) -> list[dict]:
    """All workflow runs of one head SHA (`actions/runs`, paginated).

    Distinct from `fetch_checks`: `actions/runs` is the WORKFLOW-level view, and
    it is the only surface that shows a run which exists but whose check-run has
    not been created yet. Paginated for the same reason as `fetch_checks`: this
    repository routinely carries >100 runs per head.
    """
    runs: list[dict] = []
    page = 1
    while True:
        payload = _gh_api(
            f"repos/{repo}/actions/runs?head_sha={sha}"
            f"&per_page=100&page={page}"
        )
        if not isinstance(payload, dict):
            break
        page_runs = payload.get("workflow_runs", [])
        runs.extend(page_runs)
        total = payload.get("total_count")
        if not page_runs or (total is not None and len(runs) >= total):
            break
        page += 1
    return runs


def _repo_id(payload: Mapping, key: str = "repository") -> "int | None":
    """L'id du depot porte par un bloc de payload (`repository`, `head_repository`).

    `None` quand le bloc est absent ou ne porte pas d'id : l'absence se
    dit par une absence, jamais par un 0.
    """
    block = payload.get(key)
    if isinstance(block, Mapping):
        value = block.get("id")
        if isinstance(value, int):
            return value
    return None


def _skipped_workflow_counts(
    repo: str, sha: str
) -> "tuple[int | None, int | None, str]":
    """Combien de workflows ont ete SAUTES (UNE lecture).

    #30481 (C1) : le court-circuit de fork doit nommer ce que la porte
    n'a pas execute. La lecture est UNIQUE -- pas de boucle, pas de
    `wait_and_decide` : le chemin de fork ne MESURE pas, il COMPTE.

    La surface est `actions/runs?head_sha=` (le niveau WORKFLOW), pas les
    check-runs (le niveau JOB) : la question portee par l'issue #30481
    porte sur les workflows, et le niveau job compterait des jobs de
    garde.

    L'ATTRIBUTION. `actions/runs` ne porte ni le numero de PR (mesure :
    `pull_requests` vide sur la tete de fork #30460) ni la branche
    d'origine (le fork et l'amont partagent le nom de branche). Il porte
    en revanche `head_repository.id` : un run d'un fork a un depot
    d'origine DIFFERENT du depot qui l'execute. C'est cette difference
    qui attribue un run a la PR de fork, meme apres que le meme commit a
    ete pousse sur l'amont et rejoue (mesure sur #30460 : 14 runs du
    fork `myia-po-2023/CoursIA` a 18:42, 14 runs de l'amont
    `jsboige/CoursIA` a 19:15, sur la MEME tete de commit).

    Sans cette attribution (bloc absent), le compte porte sur LA TETE --
    et le message le dit ("on this head"), pour ne pas faire passer un
    compte melange pour le compte du fork.

    Une lecture impossible ne rend PAS la porte rouge : la politique
    #10072 (une PR de fork reste mergeable) passe AVANT la mesure, et le
    message dit alors que le compte est illisible. On ne fabrique
    jamais un nombre (#10072 : admission, pas mesure).
    """
    try:
        runs = _fetch_workflow_runs(repo, sha)
    except Exception:  # noqa: BLE001 -- politique #10072 avant la mesure
        return None, None, ""
    concluded = [
        run for run in runs
        if str(run.get("conclusion") or "").strip().lower()
    ]
    if not concluded:
        return None, None, ""
    fork_runs = [
        run for run in concluded
        if _repo_id(run, "head_repository") is not None
        and _repo_id(run) is not None
        and _repo_id(run, "head_repository") != _repo_id(run)
    ]
    if fork_runs:
        pool, scope = fork_runs, "of this fork"
    else:
        pool, scope = concluded, "on this head"
    skipped = sum(
        1 for run in pool
        if str(run.get("conclusion") or "").strip().lower() == "skipped"
    )
    return skipped, len(pool), scope


# `/actions/runs/<run_id>/job/<job_id>` -- the trailing `/job/<id>` is optional
# because the same URL is served without it for a whole-run check.
_DETAILS_RUN_RE = re.compile(r"/actions/runs/(?P<run_id>\d+)(?:/job/\d+)?")


def _run_id_of(check: Mapping) -> str | None:
    """The workflow run id carried by a check-run's `details_url`, or None.

    Legacy commit statuses have no `details_url`; they yield None and keep the
    historical behaviour (no successor question asked).
    """
    match = _DETAILS_RUN_RE.search(check.get("details_url") or "")
    return match.group("run_id") if match else None


def mark_inflight_successors(checks: list[dict], runs: Sequence[Mapping]) -> None:
    """Attach `successor_run_inflight` to every unconcluded check that has one.

    Pure (no network) so the decision is unit-testable: `fetch_checks` supplies
    the two observations and this function derives the marker.

    A check gets the marker when the SAME workflow has a STRICTLY NEWER run on
    the same head SHA. The comparison is on `created_at`, not on run id: the
    module docstring of `dedupe_latest` already records that `actions/runs` ids
    are NOT monotonic across attempts (an attempt=2 of an old run keeps a smaller
    id while starting later), so id ordering would be exactly the wrong
    instrument here.
    """
    by_id: dict[str, Mapping] = {}
    newest_by_workflow: dict[object, str] = {}
    for run in runs:
        run_id = str(run.get("id") or "")
        if run_id:
            by_id[run_id] = run
        workflow_id = run.get("workflow_id")
        if workflow_id is None:
            continue
        created = str(run.get("created_at") or "")
        if workflow_id not in newest_by_workflow or (
            created > newest_by_workflow[workflow_id]
        ):
            newest_by_workflow[workflow_id] = created

    for check in checks:
        check["successor_run_inflight"] = False
        if (check.get("conclusion") or "").lower() not in CONCLUSION_UNCONCLUDED:
            continue
        owner = by_id.get(_run_id_of(check) or "")
        if owner is None:
            continue
        workflow_id = owner.get("workflow_id")
        if workflow_id is None:
            continue
        if newest_by_workflow.get(workflow_id, "") > str(
            owner.get("created_at") or ""
        ):
            check["successor_run_inflight"] = True


# A real-red bad entry ("name (failure)" / "name (action_required)", the two
# CONCLUSION_BAD conclusions classify suffixes) -- the only entries whose
# runner-death annotation makes sense. Unconcluded entries already carry their
# own clause and repair gesture in `verdict` (#15693).
_REAL_RED_ENTRY_RE = re.compile(r"^(?P<name>.+) \((?:failure|action_required)\)$")

# An Actions-managed check-run points at its job via details_url; the job id is
# the tail of the path. Legacy statuses and external checks point elsewhere (or
# nowhere) and are skipped -- there is no job to read steps from.
_JOB_URL_RE = re.compile(r"/actions/runs/\d+/job/(\d+)")


def _job_of_red(
    repo: str,
    job_url: str,
    job_id: str,
    fetch=None,
    cache: "dict[str, list[dict]] | None" = None,
) -> dict:
    """The job object behind a real-red entry, read as cheaply as possible.

    An Actions check-run names its job in `details_url`; the URL also carries
    the run id, so the whole run's jobs are read ONCE and shared across every
    red entry of that run (the gate used to spend one
    ``actions/jobs/<id>`` call per red -- N unit reads where one listing
    answers N questions, #30383). `cache`, when the caller owns one, makes
    that sharing hold for any `fetch` (tests included); `fetch=None` is the
    production path and goes through `_jobs_of_run`'s process-level
    `_JOBS_BY_RUN`, which is also what `own_job_id` reads -- so a run listed
    for publication is not listed again for annotation. A single-job fallback
    keeps the old behaviour whenever the run id cannot be recovered from the
    URL, or when the run listing does not carry the job (pruned attempts,
    pagination edge).
    """
    run_id = _run_id_of({"details_url": job_url})
    if run_id:
        jobs = cache.get(run_id) if cache is not None else None
        if jobs is None:
            jobs = _jobs_of_run(repo, run_id, fetch=fetch)
            if cache is not None:
                cache[run_id] = jobs
        for job in jobs:
            if str(job.get("id")) == job_id:
                return job
    api = fetch if fetch is not None else _gh_api
    return api(f"repos/{repo}/actions/jobs/{job_id}")


def _annotate_runner_deaths(
    repo: str,
    bad: "Sequence[str]",
    checks: "Sequence[dict]",
    fetch_job=None,
) -> list[str]:
    """Carry the runner-lost observation into real-red bad entries (#17364).

    Measured 2026-09-22 on the 16 blocked PRs of #17364: a self-hosted runner
    that vanishes mid-step (`myia-ai-01-wsl-2`) force-concludes its job
    ``failure`` with the running step left at ``conclusion: null`` and the logs
    never uploaded. That check-run is *byte-identical* to a code failure from
    the check-runs API the gate reads, so the FAIL line told twelve lanes
    their code was broken when the code had never been measured.

    This changes NO verdict: the entry stays in ``bad``, still routes to the
    ``failing checks`` clause (the annotation's parenthesised group is not an
    unconcluded suffix, so ``_split_bad`` is unaffected), and the exit code is
    untouched. It only reads one more current thing -- the job's steps -- and
    appends the observation, the same posture as ``_pending_label`` (#14976:
    name what was actually observed instead of letting the reader guess).

    Purely diagnostic: any failure to enrich (non-Actions check, fetch error,
    job without steps) leaves the entry unchanged. Never raises.
    """
    # `fetch_job=None` is the production signal: it keeps `_job_of_red` on
    # `_gh_api` / `_JOBS_BY_RUN`, so a run already listed by `own_job_id` is
    # not listed a second time. An injected fetch keeps the caller-owned
    # `run_jobs` cache below, which is what makes tests hermetic.
    # Name -> latest check-run, the same de-duplication classify applied, so
    # the job read is the one whose conclusion the entry carries (an older
    # same-name job would annotate from the wrong attempt).
    latest: dict[str, dict] = {}
    for check in dedupe_latest(checks):
        latest[check.get("name") or ""] = check

    annotated: list[str] = []
    # #30383 -- one jobs listing per run for the whole pass, whatever `fetch`
    # is: three reds of the same run cost one read, not three unit reads.
    run_jobs: dict[str, list[dict]] = {}
    for entry in bad:
        match = _REAL_RED_ENTRY_RE.match(entry)
        check = latest.get(match.group("name")) if match else None
        job_url = (check or {}).get("details_url") or ""
        job_match = _JOB_URL_RE.search(job_url)
        if job_match is None:
            annotated.append(entry)
            continue
        try:
            job = _job_of_red(
                repo, job_url, job_match.group(1), fetch_job, run_jobs
            )
        except Exception:
            # GateError (gh failure), JSON noise, anything: the verdict does
            # not depend on this enrichment. Report the unannotated red.
            annotated.append(entry)
            continue
        steps = (job or {}).get("steps") or []
        unconcluded = [s.get("name") for s in steps if s.get("conclusion") is None]
        if not unconcluded or (job or {}).get("conclusion") != "failure":
            annotated.append(entry)
            continue
        step_name = unconcluded[0] or "<unnamed step>"
        annotated.append(
            f'{entry[:-1]}, runner lost mid-step at "{step_name}"'
            " -- the code was never measured: rerun the CHILD run"
            " that owns the job, not the gate)"
        )
    return annotated


def wait_and_decide(
    repo: str,
    sha: str,
    self_name: str,
    timeout_min: float,
    poll_sec: float,
    settle_polls: int,
    always_on_jobs: "frozenset[str] | None" = None,
    advisory_jobs: "frozenset[str] | None" = None,
    declared_timeouts: "Mapping[str, int] | None" = None,
    sleep=time.sleep,
    fetch=fetch_checks,
    now=time.monotonic,
    epoch_now=time.time,
    detail: "dict | None" = None,
    fetch_job=None,
    all_queued_polls: int = 0,
    fetch_message=None,
) -> tuple[int, str]:
    """Poll until the check set is stable, then decide.

    Stability is `settle_polls` consecutive polls with nothing pending -- a
    single quiet poll is not enough, because a workflow queued milliseconds ago
    has not surfaced yet and would be invisible.

    `always_on_jobs` arms the delivery canary (rule 8). None or empty disables
    it (the gate then behaves exactly as before this rule). Only consulted at
    settle time, so a freshly-opened PR keeps the `settle_polls` grace period for
    Actions to create its check-runs.

    `advisory_jobs` is the roster of jobs whose parent workflow is advisory but
    whose own name does not carry the marker. Empty frozenset (default) disables
    the workflow-name side of `is_advisory` -- the historical behaviour, kept
    for tests that do not care.

    `detail`, when a dict is given, is filled with the advisory list of the
    LAST classification before the verdict (`detail["advisory"]`) so `main`
    can publish it in the step summary (#15693) without changing this
    function's 2-tuple return. The last classify is authoritative: the
    deadline path re-classifies into `final_*` and overwrites the entry.

    `all_queued_polls` (#13363) arms the pool-saturation early exit: when
    every pending constituent has sat at status=queued (no runner assigned)
    for this many consecutive polls once `polls_seen >= settle_polls` (the
    floor poll counts toward the streak), the loop returns a STARVED verdict
    immediately instead of burning the remaining budget polling a queue that
    cannot move. 0 (default) disables the rule -- the historical behaviour.
    A healthy pool flips a queued job to in_progress within seconds, so the
    streak only accumulates under real starvation. The message starts with
    "STARVED" so `main`'s self-cancel (#13510) and the stale sweep's
    cancelled-leg remedy apply unchanged.

    Two clocks, each for its own use (#26869). `now` is MONOTONIC (seconds
    since an arbitrary origin): it measures the gate's own budget, the
    absolute `deadline`. `epoch_now` is EPOCH (seconds since 1970): it is
    the only scale on which GitHub's `x-ratelimit-reset` header lives, hence
    the only scale on which the announced reset can be compared to "now".
    The two are NEVER subtracted from one another -- doing so measured a
    duration of ~1,79e9 s for every reset (job 133062303546,
    2026-11-16T02:57:47Z : `announced reset 1794790081s away`) and made the
    "wait for a near reset" branch unreachable: every installation-quota 403
    rendered INCONCLUSIVE at once, even when the reset was seconds away.

    #26364 (T7) : les DECISIONS de cette boucle vivent dans le module voisin
    `scripts/ci/pr_gate_wait.py` -- des fonctions pures, sans reseau ni
    horloge. Cette fonction garde ce qui lui appartient : le reseau
    (`fetch`), l'horloge (`sleep`, `now`, `epoch_now`) et le journal
    (`print`). Le contrat de la porte -- arguments, codes de sortie,
    verdicts -- est inchange.

    `fetch_message` (#32688) is an OPTIONAL callable `(repo, sha) -> str`
    returning the FULL commit message of the head. It is called ONLY when the
    rule-8 delivery canary fires, so the nominal path pays nothing; when it
    carries a CI-skip marker, the verdict names that cause instead of blaming
    the PR. `None` (default) keeps the historical behaviour byte for byte --
    which is what the unit tests exercise.
    """
    deadline = now() + timeout_min * 60.0
    quiet_streak = 0
    pending: list[str] = []
    bad: list[str] = []
    adv_jobs = advisory_jobs or frozenset()
    timeouts = declared_timeouts or {}
    transient_reads = 0

    def _canary(check_set: Sequence[dict]) -> tuple[int, str] | None:
        """Canary de la regle 8, complete par la cause quand elle est LISIBLE.

        #32688 : le message du commit de tete est lu **seulement** quand le
        canary tire (le chemin nominal ne paie aucune lecture). Une lecture
        impossible rend un message vide : le texte du verdict reste alors
        celui d'aujourd'hui -- une cause non etablie ne se deduit pas d'un
        silence.
        """
        verdict = _canary_verdict(check_set, always_on_jobs or frozenset())
        if verdict is None or fetch_message is None:
            return verdict
        try:
            message = fetch_message(repo, sha) or ""
        except (GateError, OSError, ValueError, TypeError, KeyError):
            message = ""
        return _canary_verdict(
            check_set, always_on_jobs or frozenset(), message
        )

    # Cumulative no-reset installation-quota fallback sleep (s). Capped at
    # QUOTA_MAX_WAIT_SEC so a no-reset 403 cannot hold a runner through the
    # full escalating backoff. A generic hiccup CARRIES it (it does not
    # reset it): the accumulator is the runner's cumulative spend.
    quota_fallback_sleeped = 0.0
    polls_seen = 0
    all_queued_streak = 0

    while True:
        # -- ETAPE 1 : lire l'etat (RESEAU) ---------------------------
        try:
            checks = fetch(repo, sha)
        except GateError as exc:
            # A transient hiccup must not cost the gate its remaining
            # budget. The retry is bounded by the SAME absolute deadline, so
            # `--timeout-min` is never extended, and by a consecutive-attempt
            # cap so a persistent outage cannot spend the whole window on
            # re-reads. A state still unreadable when either bound is reached
            # re-raises: `main` then renders the rule-1 FAIL, with the cause
            # and the retry count named instead of a bare API string.
            if not _is_transient_api_error(exc):
                raise
            transient_reads += 1
            now_ts = now()
            # One classification for the whole retry: the bucket named here
            # drives the wait, the message and the print label.
            family = quota_family(exc)
            bound = pr_gate_wait.transient_retry_bound(
                exc, family, transient_reads, now_ts, deadline
            )
            if bound is not None:
                if bound.log:
                    print(bound.log, flush=True)
                if bound.kind == "inconclusive":
                    # An exhausted quota is not a content verdict: it is an
                    # unreadable state with a KNOWN replay gesture. `main`
                    # renders it INCONCLUSIVE.
                    raise QuotaInconclusive(
                        bound.raise_message, family=bound.family
                    ) from exc
                raise GateError(bound.raise_message) from exc
            if family:
                # A shared hourly quota is not crossed by 30 s retries: the
                # spacing escalates, but never past the absolute deadline.
                # The announced reset is an EPOCH instant (the
                # `x-ratelimit-reset` header, seconds since 1970): it is
                # compared to the EPOCH clock, never to the monotonic one.
                retry = pr_gate_wait.quota_retry_timing(
                    exc, family, transient_reads, now_ts, deadline,
                    epoch_now(), quota_fallback_sleeped,
                )
            else:
                # The cumulative no-reset fallback sleep is CARRIED through a
                # generic hiccup: the accumulator measures what the runner
                # has already spent, and a 503 in the middle of a quota
                # backoff must not hand the gate a fresh one (that reset
                # let the cumulative cap be crossed without being reached).
                retry = pr_gate_wait.generic_retry_timing(
                    exc, transient_reads, poll_sec, quota_fallback_sleeped
                )
            quota_fallback_sleeped = retry.quota_fallback_sleeped
            if retry.log:
                print(retry.log, flush=True)
            if retry.kind != "retry":
                raise QuotaInconclusive(
                    retry.raise_message, family=retry.family
                ) from exc
            sleep(retry.wait_sec)
            # Deliberately NOT touching quiet_streak: a failed read is not a
            # quiet poll, and counting it as one would let an outage settle the
            # wait into a PASS -- the one direction rule 1 forbids.
            continue
        transient_reads = 0
        # Counts successful polls only -- a transient retry that `continue`d
        # above never reaches here, so it cannot advance the settle floor the
        # all-queued streak is gated on.
        polls_seen += 1
        pending, bad, ok, advisory = classify(checks, self_name, adv_jobs)
        if detail is not None:
            detail["advisory"] = list(advisory)

        # -- ETAPE 2 : fail-fast sur un rouge reel --------------------
        if bad:
            # The fail-fast premise -- "a failure cannot be undone by
            # waiting longer" -- holds for a REAL red and fails for a check
            # that never concluded. A supersession cancel is undone by waiting
            # exactly as long as the replacement run needs to create its
            # check-run, and that is the one case where the successor is
            # provably already on its way (see `mark_inflight_successors`).
            #
            # This cannot leak a pass: `verdict` exits 1 on EVERY branch (rule
            # 1, documented on the function itself), and the deadline path
            # re-reads the check set before deciding. Waiting can only convert
            # this into a pass when a NEWER check-run for the same job is
            # genuinely green -- which is precisely what `dedupe_latest` already
            # treats as the job's verdict.
            inflight = unconcluded_with_inflight_successor(
                checks, self_name, adv_jobs
            )
            if not inflight:
                # Fail fast: a failure cannot be undone by waiting longer.
                _report_advisory(advisory)
                return verdict(
                    pending,
                    _annotate_runner_deaths(repo, bad, checks, fetch_job=fetch_job),
                    settled=True,
                    declared_timeouts=timeouts,
                )
            print(pr_gate_wait.holding_message(inflight), flush=True)
            # Join them to `pending` so the EXISTING settle/deadline machinery
            # treats them as "not yet decided" rather than as a verdict. No new
            # branch is introduced: this reuses the wait path verbatim.
            pending = pr_gate_wait.join_pending(pending, inflight)

        # -- ETAPE 3 : le silence se stabilise-t-il ? -----------------
        quiet_streak, settled = pr_gate_wait.advance_quiet_streak(
            pending, quiet_streak, settle_polls
        )
        if settled:
            # Rule 8 canary: refuse to pass when the platform never
            # delivered the always-on bouquet (#9858 partial-delivery hole).
            # `checks` is the raw observation (names, pre-bucket) so advisory
            # always-on jobs still count as delivered.
            canary = _canary(checks)
            if canary is not None:
                _report_advisory(advisory)
                print(f"[pr-gate] {canary[1]}", flush=True)
                return canary
            _report_advisory(advisory)
            print(pr_gate_wait.settled_message(len(ok)), flush=True)
            return verdict(
                pending,
                bad,
                settled=True,
                declared_timeouts=timeouts,
                # #30481 (C3): un agregat compose uniquement de jobs SAUTES
                # ne dit rien du code -- le PASS le dit au lieu de se lire
                # comme une mesure.
                note=pr_gate_verdict.skipped_only_note(checks, ok),
            )

        # -- ETAPE 4 : le deadline est atteint -----------------------
        if now() >= deadline:
            # Issue #11751 -- phantom FAIL when the deadline fires BETWEEN the
            # last poll and the last constituent's completion. The classic case:
            # poll N reports 1 pending (say `Analyze (actions)`); the deadline
            # fires before poll N+1; `Analyze (actions)` finishes in the gap;
            # the gate announces `FAIL -- timed out waiting for: (none listed)`
            # even though the set is fully green. Re-read the state once more
            # before deciding -- a timeout is a signal to look again, not a
            # verdict in itself (same shape as `select()` with a deadline).
            # #17262 -- this re-read is deliberately NOT retried, unlike the
            # loop's own read above. We are at the deadline by construction, so
            # a retry here could only extend `--timeout-min` (acceptance 3), and
            # falling back to the previous read is not available either: that
            # read is exactly the one #11751 proved misleading. A failure here
            # therefore propagates and `main` renders the rule-1 FAIL.
            final_checks = fetch(repo, sha)
            final_pending, final_bad, final_ok, final_advisory = classify(
                final_checks, self_name, adv_jobs
            )
            if detail is not None:
                detail["advisory"] = list(final_advisory)
            canary = None
            if not final_pending and not final_bad:
                # Still consult the delivery canary (rule 8) so an empty
                # bouquet is not silently flipped to PASS by the timeout itself.
                canary = _canary(final_checks)
            decision = pr_gate_wait.decide_deadline(
                final_pending, final_bad, final_ok, canary
            )
            _report_advisory(final_advisory)
            if decision.log:
                print(decision.log, flush=True)
            if decision.kind == "canary":
                return decision.canary
            if decision.kind == "settled":
                # Everything settled in the gap: treat as a clean settle.
                return verdict(
                    final_pending, final_bad, settled=True,
                    declared_timeouts=timeouts,
                    # #30481 (C3): meme note que le chemin de settle.
                    note=pr_gate_verdict.skipped_only_note(
                        final_checks, final_ok
                    ),
                )
            if decision.kind == "red":
                # A red we just observed: fail with a message that names the
                # constituents.
                return verdict(
                    final_pending,
                    _annotate_runner_deaths(
                        repo, final_bad, final_checks, fetch_job=fetch_job
                    ),
                    settled=True,
                    declared_timeouts=timeouts,
                )
            if decision.kind == "empty_wait_set":
                # Defensive: settle_polls path did not fire (timeout) and the
                # re-read is also empty -- this is unreachable under current
                # `classify` (an empty set routes to `pending == []`), and we
                # want a loud diagnostic if it ever stops being unreachable.
                return 1, decision.message
            # Genuine still-pending: fail with a message that names the
            # constituents. An empty list here would mean the rule-1 invariant
            # broke -- the branch above says so explicitly instead of the
            # former `(none listed)` placeholder that read like a degradation.
            return verdict(
                final_pending, final_bad, settled=False,
                declared_timeouts=timeouts,
            )

        # -- ETAPE 5 : la file est-elle saturee ? ---------------------
        # #13363: pool-saturation early exit. A pending constituent at
        # status=queued has NO runner assigned: further polling cannot change
        # what it reports, because it has not started. When every pending
        # constituent is queued for `all_queued_polls` consecutive polls PAST
        # the settle_polls floor, the verdict is already decided by the queue,
        # and burning the remaining hosted budget polling it is the waste this
        # issue measures (waiters burning up to 45 hosted-minutes apiece under
        # self-hosted saturation). Fail-closed toward waiting: a single
        # in_progress constituent (a runner picked the job up) resets the
        # streak, and so does an empty pending set -- evidence older than the
        # current poll never triggers the exit.
        if all_queued_polls:
            all_queued_streak = pr_gate_wait.advance_all_queued_streak(
                all_queued_streak,
                bool(pending)
                and polls_seen >= settle_polls
                and pending_all_queued(checks, self_name, adv_jobs),
            )
            if all_queued_streak >= all_queued_polls:
                _report_advisory(advisory)
                print(
                    pr_gate_wait.starved_pool_message(all_queued_streak),
                    flush=True,
                )
                return 1, pr_gate_wait.starved_pool_verdict(pending)

        # -- ETAPE 6 : on attend ------------------------------------
        print(pr_gate_wait.waiting_message(pending), flush=True)
        sleep(poll_sec)


def _workflow_command_escape(text: str) -> str:
    """Escape text for a GitHub workflow-command (`::error::`) annotation.

    A raw LF would end the annotation (truncating the reason), a raw CR
    mangles it, and a raw `%` swallows the following bytes as a bogus
    escape. Order is load-bearing: `%` must be escaped FIRST -- doing CR/LF
    first would re-escape the `%` those substitutions introduce (%250D).
    """
    return text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def verdict_body(message: str, advisory: Sequence[str] = ()) -> str:
    """The published text of a verdict -- ONE builder, two surfaces (#15693).

    Both the step summary and the check-run `output.summary` are rendered
    from this string, so the two can never drift: acceptance 1 asks the
    summary to name the cause "the same as the log", and the only way to
    keep that true over time is to have a single source.

    The DWELL floor gets its do-not-repush guidance (a reaction push resets
    the 120-min floor from the new head); advisory checks are listed as
    non-blocking (#15548: a cancelled advisory read as the blocker while the
    real one was already repaired 18 min earlier).
    """
    lines = [message]
    if message.startswith("INCONCLUSIVE"):
        lines += [
            "",
            "Panne d'infrastructure, pas un defaut de la PR : l'etat "
            "des checks est INCONNU ({}). Rien a reparer dans le code, et "
            "rien a chercher dans la PR. Rejouer la jambe apres le reset "
            "horaire (`gh run rerun <run_id> --job <job_id>`) ou attendre le "
            "balayage `pr-gate-stale-sweep` : la chaine ne doit pas "
            "traquer un defaut qui n'existe pas.".format(
                _quota_bucket_summary(_quota_family_of(message))
            ),
        ]
    if message.startswith("DWELL"):
        lines += [
            "",
            "Plancher mecanique -- rien a reparer dans la PR, et rien "
            "a attendre : enchainer un autre grain, c'est la candidate "
            "qui attend, pas la lane. Ne pas re-pusher (un re-push "
            "remet le plancher a zero depuis la nouvelle tete). Une "
            "fois le plancher ecoule, rejouer cette jambe "
            "(`gh run rerun <run_id> --job <job_id>`) ou laisser le "
            "balayage la reprendre -- sa cadence mesuree est de 2 h 33 "
            "a 5 h 18, pas horaire (#15197).",
            "",
            "Note #21300 : `gh run rerun` est INERT sur un run en "
            "`startup_failure` (le re-run recopie la sortie de la "
            "tentative precedente -- 9 tentatives mesurees sans "
            "progres, #20874). Le sweep detecte maintenant ce cas et "
            "ne rejoue plus : voir le log du sweep pour le geste "
            "applique (`update-branch` ou signalement). Si la jambe "
            "est muette (output vide), c'est la voie de reparation "
            "de #15825, pas un re-run.",
        ]
    if advisory:
        lines += ["", "Advisory (not blocking):"]
        lines += [f"- {entry}" for entry in advisory]
    return "\n".join(lines)


def write_step_summary(
    code: int, message: str, advisory: Sequence[str] = ()
) -> None:
    """Publish the verdict to the job's STEP SUMMARY (#15693).

    This is the surface GitHub renders at the top of the run page -- the page
    a human opens from the red check. It is NOT the check-run's
    `output.summary`, and the difference is measured, not assumed:

        run 34681884304 (this file's own red gate, 2026-09-12): the step
        summary IS rendered on the run page -- `curl .../actions/runs/
        34681884304 | grep 'failing checks'` returns the verdict -- while
        `gh api .../check-runs/103521890556 --jq .output.summary` returns
        null. Same for the SUCCESSFUL sweep job 103506691766 (its log writes
        `$GITHUB_STEP_SUMMARY`; its check-run summary is null), and a scan of
        1098 `github-actions` check-runs over 40 main commits finds ZERO with
        a non-null summary. Every check-run that does carry one is created by
        the Checks API (POST), e.g. the shadow aggregator's
        `fast-lane (ombre): *`.

    So the issue's premise -- "$GITHUB_STEP_SUMMARY feeds the auto
    check-run's output.summary" -- is false on this repository, and this
    function alone would not satisfy acceptance 1. It is kept because the
    run-page rendering is real and useful; the check-run surface is served
    separately by :func:`publish_check_run_output`.

    No-op when `GITHUB_STEP_SUMMARY` is unset (local runs). A write failure
    degrades to a warning: publication must never flip a verdict -- the
    exit code and the log line remain the source of truth.
    """
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not path:
        return
    lines = [
        f"## PR gate: {'PASS' if code == 0 else 'FAIL'}",
        "",
        "```",
        verdict_body(message, advisory),
        "```",
    ]
    try:
        with open(path, "a", encoding="utf-8") as handle:
            handle.write("\n".join(lines) + "\n")
    except OSError as exc:
        print(f"[pr-gate] WARN -- step summary not written: {exc}", flush=True)


# #26364 (T7) : la lecture de `--pr` est definie UNE fois, dans le module
# de decision ; l'alias garde le nom historique (`pr_gate._optional_int`),
# que `argparse` imprime dans son message d'erreur.
_optional_int = pr_gate_main._optional_int


def main(argv: Iterable[str] | None = None) -> int:
    # Warn-fort + poursuite : en CI, GH_TOKEN est pose par le runner (pin =
    # no-op) ; le FAIL bruyant est porte par gh_identity --whoami et
    # detect_shared_login.py (#17418 Phase A, transition B/C).
    try:
        gh_identity.pin_gh_token()
    except gh_identity.GhIdentityError as exc:
        print(f"GH-IDENTITY (WARN, poursuite sous compte actif): {exc}", file=sys.stderr)
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    # #26364 (T7) : le CONTRAT des arguments est une DONNEE, rendue par le
    # module de decision ; `argparse` reste le seul a parler a la sortie
    # d'erreur et a l'exit.
    for argument in pr_gate_main.argument_spec(
        self_name=DEFAULT_SELF_NAME,
        workflows_dir=DEFAULT_WORKFLOWS_DIR,
    ):
        parser.add_argument(*argument.flags, **argument.kwargs)
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.is_fork:
        # Rule #10072 keeps student PRs mergeable without applying internal CI
        # conventions. The success conclusion is an admission signal, not a
        # measurement: say so on both surfaces instead of rendering a bare PASS.
        # #30481 (C1): the message also COUNTS what the gate did not run.
        skipped, total, scope = _skipped_workflow_counts(args.repo, args.sha)
        outcome = pr_gate_main.fork_outcome(skipped, total, scope)
        message = VERDICT_FORMS[outcome.kind] + outcome.detail
        print(pr_gate_main.verdict_line(message), flush=True)
        # #15693: even the fork short-circuit publishes -- a student PR's
        # check-run should not be the only one whose summary stays null.
        write_step_summary(0, message)
        # The workflow_run re-aggregation path runs on the default branch, so it
        # cannot read the fork flag from the pull_request payload. It still POSTs
        # success on the head SHA to preserve #10072, with the same explicit
        # non-measurement explanation.
        _maybe_post_check_run(args, 0, message)
        return 0

    always_on_jobs: "frozenset[str] | None" = None
    if not args.no_canary:
        always_on_jobs = derive_always_on_jobs(args.workflows_dir, args.self_name)
        if not always_on_jobs:
            # Disabled, not fatal (see derive_always_on_jobs): an unreadable
            # canary roster must not block every PR.
            print(
                f"[pr-gate] delivery canary disabled: no always-on jobs derived "
                f"from {args.workflows_dir}",
                flush=True,
            )

    # Roster of jobs whose parent workflow is advisory but whose own name does
    # not carry the marker (e.g. ``machine-dep-timing`` from
    # ``machine-dep-timing-advisory``). Without this, the gate misroutes them
    # into ``bad`` on every PR -- the failure mode that left #12524 and #12783
    # blocked 44h/9h before the fix landed.
    advisory_jobs = derive_advisory_jobs(args.workflows_dir)
    # #15905: the declared walls, so a job that hit its own `timeout-minutes`
    # is reported as such instead of as a check that "never concluded".
    declared_timeouts = derive_declared_timeouts(args.workflows_dir)

    detail: dict = {}
    # The bucket an INCONCLUSIVE verdict names; only the except clause below
    # overrides it, and the self-cancel motive reads it afterwards.
    quota_bucket = "installation"
    try:
        code, message = wait_and_decide(
            args.repo,
            args.sha,
            args.self_name,
            args.timeout_min,
            args.poll_sec,
            args.settle_polls,
            always_on_jobs,
            advisory_jobs,
            declared_timeouts,
            detail=detail,
            all_queued_polls=args.all_queued_polls,
            # #32688 : le message du commit de tete n'est lu que si le
            # canary de la regle 8 tire (le chemin nominal ne paie rien).
            fetch_message=_head_commit_message,
        )
    except QuotaInconclusive as exc:
        # A quota bucket is exhausted -- WHICH one is on the exception
        # (`exc.family`): the state is UNKNOWN, not false. Rule 1 forbids a
        # PASS; it does not forbid a verdict that says "unknown, replay me".
        # The distinct exit code is the contract the chainer reads to replay
        # the job instead of hunting a defect that does not exist. The text
        # names the bucket the machine `kind` names (#30383, revue 05/12).
        quota_bucket = exc.family
        outcome = pr_gate_main.quota_inconclusive_outcome(exc.family, exc)
        code = outcome.code
        message = VERDICT_FORMS[outcome.kind] + outcome.detail
    except GateError as exc:
        # Rule 1: an unreadable state is a failure, never a pass. Fall
        # through to the single emission tail instead of returning here: the
        # old early return exited BEFORE the ::error:: point, leaving the
        # most opaque failure mode (API unreadable at all) mute in the UI
        # (#15472). Verdict semantics unchanged: code 1, same message.
        outcome = pr_gate_main.gate_error_outcome(exc)
        code = outcome.code
        message = VERDICT_FORMS[outcome.kind] + outcome.detail

    # --- plancher de merge (mandat user 2026-09-07) ---------------------
    #
    # Evalue APRES l'agregation, et seulement si elle est verte : un rouge
    # de CI est une information plus utile qu'un « attends 2 h », et la
    # remplacer ferait disparaitre la cause reelle du log.
    #
    # Le plancher n'entre PAS dans la boucle d'attente. `wait_and_decide`
    # tient un slot de runner tant qu'il poll ; l'y faire dormir 120 min
    # tiendrait ce slot 120 min par PR. Le rouge rendu ici est rejoue par
    # pr-gate-stale-sweep.yml des que le plancher est ecoule -- a une
    # cadence mesuree de 2 h 33 a 5 h 18, pas horaire malgre son cron
    # (#15197) : la lane rejoue la jambe elle-meme si elle veut merger.
    if code == 0 and args.dwell_min > 0:
        if _merge_dwell is None:
            # Rule 1 ne s'applique pas a une capacite absente : le module
            # manquant n'est pas un etat de PR inconnu, c'est un depot mal
            # deploye. Le dire fort, et ne pas bloquer 100 % des PRs.
            print(pr_gate_main.dwell_module_missing_log(), flush=True)
        else:
            try:
                dwell_ok, dwell_msg = _merge_dwell.check(
                    args.repo, args.sha, args.pr, args.dwell_min
                )
            except _merge_dwell.DwellError as exc:
                # Ici rule 1 s'applique : l'age de la tete est lisible en
                # principe, donc ne pas l'avoir lu est un etat inconnu.
                decision = pr_gate_main.dwell_unreadable_decision(exc)
                code = decision.outcome.code
                message = (
                    VERDICT_FORMS[decision.outcome.kind]
                    + decision.outcome.detail
                )
            else:
                decision = pr_gate_main.dwell_decision(
                    dwell_ok, dwell_msg, lift_at=_dwell_lift_at(dwell_msg)
                )
                if decision.outcome is not None:
                    code = decision.outcome.code
                    message = (
                        VERDICT_FORMS[decision.outcome.kind]
                        + decision.outcome.detail
                    )
                if decision.log:
                    print(decision.log, flush=True)

    # --- #15693: publish the verdict BEFORE the #13510 self-cancel --------
    #
    # The dwell block above has already applied the final message rewrite
    # (dwell only fires on code==0; the self-cancel below only on code==1 +
    # STARVED -- the two rewrites are mutually exclusive, so the summary
    # written here is final). Writing BEFORE the self-cancel matters: a
    # cancelled job can be torn down before this process reaches its
    # emission tail, and a STARVED leg still owes the lane its named
    # constituents. The fork short-circuit publishes at its own early
    # return; local runs (no GITHUB_STEP_SUMMARY) no-op inside.
    advisory = detail.get("advisory", ())
    write_step_summary(code, message, advisory)
    # The check-run surface, which the step summary does NOT reach (measured;
    # see `write_step_summary`). This is the one acceptance 1 names: the
    # required check itself must carry its motive. Skipped on the operator
    # harness (`--post-check-run`), whose contract is to POST its verdict on
    # the PR head -- its own auto check-run sits on the default branch and is
    # not the PR's gate leg.
    run_id = args.run_id or os.environ.get("GITHUB_RUN_ID")
    if run_id and not args.no_check_run_output and not args.post_check_run:
        publish_check_run_output(
            args.repo,
            run_id,
            args.self_name,
            code,
            message,
            advisory,
            os.environ.get("GITHUB_RUN_ATTEMPT"),
        )

    # #13510 / #27768: render a verdict with NO ANSWER as CANCELLED, not
    # FAILURE. Two verdicts land here: a starvation (nothing red, constituents
    # still pending) and the INCONCLUSIVE quota verdict (#26542). The PR stays
    # BLOCKED (a cancelled required check is not success), but the leg no
    # longer claims a failure that never happened, and pr-gate-stale-sweep
    # already treats a cancelled gate leg as a re-run candidate (#11862) --
    # the same recovery channel as a supersession-cancel. A FAILED leg, by
    # contrast, is not a sweep candidate: it waits for its lane.
    #
    # `neutral` would be the natural conclusion for "unknown", but the job's
    # own check-run cannot carry it: the runner maps every non-zero exit to
    # FAILURE, and `continue-on-error` renders SUCCESS -- a false green
    # (#27768). CANCELLED is the only reachable non-green, non-failure
    # conclusion on the required leg.
    #
    # Workflow-run mode only: --post-check-run runs on the default branch as
    # an operator harness whose own run is NOT the PR's gate leg, so it keeps
    # POSTing (or skipping, on INCONCLUSIVE) instead of cancelling itself.
    cancel = pr_gate_main.decide_self_cancel(
        code, message, quota_bucket, VERDICT_FORMS["starved"]
    )
    if (
        cancel.kind
        and not args.no_self_cancel
        and not args.post_check_run
    ):
        run_id = args.run_id or os.environ.get("GITHUB_RUN_ID")
        if run_id:
            print(
                pr_gate_main.self_cancel_log(
                    cancel.kind, cancel.reason, run_id
                ),
                flush=True,
            )
            if cancel_own_run(args.repo, run_id):
                # Hold the step open so the cancel signal lands before we
                # exit (see CANCEL_GRACE_SEC). Exit code is unchanged: if
                # the cancel lost the race, rule 1 still holds.
                time.sleep(CANCEL_GRACE_SEC)
        else:
            print(pr_gate_main.self_cancel_no_run_log(cancel.kind), flush=True)

    print(pr_gate_main.verdict_line(message), flush=True)
    _maybe_post_check_run(args, code, message)
    if code != 0:
        # Le check-run derive du job ne porte qu'« Process completed with exit
        # code 1 » sur un rouge : seul l'annotation donne la RAISON du verdict
        # dans l'UI. Legs DWELL rendus muets mesures sur #15472 (2026-09-10) :
        # 8 PR gates rouges sans cause organique, tous des DWELL (plancher de
        # merge, mandat 07/09) dont la re-agregation ne rend jamais compte.
        # Le message peut porter %, CR ou LF (stderr gh multi-ligne) : un LF
        # brut tronque l'annotation, un % brut avale les octets suivants --
        # echappement protocolaire workflow-command, % EN PREMIER (#15472).
        # An INCONCLUSIVE verdict is not a defect: it is rendered as a
        # WARNING so the UI does not read it as a content failure. The
        # step still exits non-zero -- the state is unknown (rule 1).
        level = pr_gate_main.annotation_level(code, _verdict_kind(message))
        print(
            f"::{level}::[pr-gate] {_workflow_command_escape(message)}",
            file=sys.stderr,
            flush=True,
        )
    return code


def _is_platform_canary_message(message: str) -> bool:
    """True when ``message`` is the delivery-canary verdict of rule 8.

    Recognised by the emitter's fixed text (``_canary_verdict``), not by
    prose: the ``FAIL`` form plus the ``platform did not deliver`` prefix it
    always writes. A FAIL that merely mentions delivery elsewhere is a
    content failure and still POSTs.
    """
    return message.startswith(VERDICT_FORMS["fail"]) and (
        "platform did not deliver" in message
    )


def _maybe_post_check_run(args, code: int, message: str) -> None:
    """POST the verdict as a check-run if ``--post-check-run`` was given.

    The wrapper around :func:`post_check_run` that makes a POST failure
    non-fatal: a failed POST leaves the stale check in place (the status quo
    before #10433 item-1), never a false PASS. The exit code already reflects
    the verdict; this only concerns whether the fresh verdict *surfaces* on the
    PR head.

    A DWELL verdict is a merge-floor timer, not a content failure -- POSTing it
    as ``conclusion=failure`` lands an unliftable red on the PR head (#21543):
    the POSTed check-run sits in a foreign suite (no workflow run behind it),
    GitHub ANDs every same-named check, and neither re-run nor PATCH can lift
    it.  The real ``PR gate`` job leg already surfaces the DWELL message, so
    skipping the POST loses nothing.

    A delivery-canary verdict (rule 8, ``_canary_verdict``: ``platform did
    not deliver``) is the same class: a platform-state verdict, not a content
    failure, and POSTing it writes a run-less ``PR gate`` FAIL on the head
    (#35212) that masks any later run-backed PASS of the same head -- GitHub
    ANDs the two, and the fold in ``dedupe_latest`` cannot lift a run-less
    entry once GitHub has recorded it.  The job leg surfaces the message;
    skipping the POST loses nothing and keeps the head liftable.
    """
    if not args.post_check_run:
        return
    if _is_platform_canary_message(message):
        print(
            "[pr-gate] delivery-canary verdict -- skipping check-run POST "
            "(a platform-state verdict is not a content failure; #35212)",
            flush=True,
        )
        return
    if code == QUOTA_INCONCLUSIVE_CODE:
        # An INCONCLUSIVE verdict is a timer like DWELL, not a failure:
        # POSTing it as `conclusion=failure` lands an unliftable red on
        # the PR head (#21543). The job leg itself surfaces the message.
        print(
            "[pr-gate] INCONCLUSIVE verdict -- skipping check-run POST "
            "(an unreadable state is not a failure; #21543)",
            flush=True,
        )
        return
    if message.startswith("DWELL"):
        print(
            "[pr-gate] DWELL verdict -- skipping check-run POST "
            "(a timer is not a failure; #21543)",
            flush=True,
        )
        return
    try:
        post_check_run(args.repo, args.sha, args.self_name, code, message)
    except GateError as exc:
        print(
            f"[pr-gate] WARN -- check-run POST failed, stale check stays: {exc}",
            file=sys.stderr,
        )
        return
    conclusion = "success" if code == 0 else "failure"
    print(
        f"[pr-gate] posted check-run on {args.sha[:7]} (conclusion={conclusion})",
        flush=True,
    )


def parse_inconclusive_message(message: str) -> dict | None:
    """L'INVERSE de l'emetteur INCONCLUSIVE, expose pour ses consommateurs.

    Meme discipline que `merge_dwell.parse_pending_message` : le FORMAT
    appartient a l'emetteur (`QuotaInconclusive` -> le message construit
    dans `main()`), jamais a celui qui le lit. Une copie locale deriverait
    en silence des que l'emetteur change.

    Rend None si le message n'est pas un verdict INCONCLUSIVE : un FAIL
    nomme, un DWELL ou une annotation d'organe ne sont pas des etats
    inconclusifs.

    Contexte (#26551) : le verdict INCONCLUSIVE (quota d'installation
    GitHub App epuisee) dit que l'etat des checks est **INCONNU, pas
    faux**. Rendu comme un `::warning::`, il ne nomme aucun organe : un
    consommateur qui ne sait pas le lire le confond avec un defaut de la
    lane et envoie celle-ci chercher une cause qui n'existe pas.
    """
    if not isinstance(message, str):
        return None
    marker = VERDICT_FORMS["inconclusive"]
    pos = message.find(marker)
    if pos == -1:
        return None
    detail = message[pos + len(marker):].strip()
    if not detail:
        return None
    # #30383 -- the detail names its bucket (`<family>-quota read failure`),
    # so the consumer reads which quota was spent instead of assuming one.
    # Absent the name (an older emitter, a matrix-leg marker), the historical
    # kind is kept: the replay gesture is the same for both buckets.
    kind = "quota-installation"
    for family, _markers in QUOTA_FAMILY_MARKERS:
        if f"{family}-quota" in detail:
            kind = f"quota-{family}"
            break
    return {"kind": kind, "detail": detail}


def _crash_fallback_publish(exc: BaseException) -> None:
    """(#15825) A crashed gate still owes its check-run a non-empty title.

    Measured 2026-09-12: 9 of 43 `PR gate` failures in the open population
    render ``output.title = null`` -- an organ that goes red without a
    motive. The emission tail publishes the verdict, but an unhandled
    exception anywhere under it used to bypass publication entirely: the
    auto check-run concluded ``failure`` carrying nothing. This fallback
    PATCHes the crash motive from environment-derived parameters (main()
    may have died before parsing anything), and never raises: a publication
    failure must not mask the original crash.

    ``run_attempt`` is propagated for the same reason the normal path passes
    it: a re-run leaves the superseded attempts' jobs in the same run, and
    without the filter the selector resolves the crash motive onto the
    SUPERSEDED check-run -- leaving the current attempt carrying
    ``output.title = null``, the very defect #15825 removes.
    """
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    if not repo or not run_id:
        return
    try:
        publish_check_run_output(
            repo, run_id, DEFAULT_SELF_NAME, 1,
            f"FAIL -- pr_gate internal error: {type(exc).__name__}: {exc}",
            run_attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
        )
    except Exception as pub_exc:
        print(
            f"[pr-gate] WARN -- crash fallback not published: {pub_exc!r}",
            flush=True,
        )


def _print_api_quota_summary() -> None:
    """(#25510 T-I) End-of-run tally of the gate's own `gh api` calls.

    Printed once by `_entry`'s `finally`, so it lands no matter how the run
    ends (success, GateError, crash, argparse exit). Pure reporting: it never
    raises, so it cannot disturb the exit code. The second figure is the quota
    saving made visible -- how many of the calls were served by a free 304.
    """
    try:
        print(
            f"[pr-gate] api-quota: {_GH_API_CALLS} gh api call(s), "
            f"{_GH_API_304} served by a 304 (0 quota)",
            flush=True,
        )
        if _GH_API_CALLS_BY_ENDPOINT:
            breakdown = ", ".join(
                f"{label}={count}"
                for label, count in sorted(
                    _GH_API_CALLS_BY_ENDPOINT.items(),
                    key=lambda item: (-item[1], item[0]),
                )
            )
            if breakdown:
                print(f"[pr-gate] api-quota by endpoint: {breakdown}", flush=True)
    except Exception:
        pass


def _entry(argv: "Iterable[str] | None" = None) -> int:
    """Mute-failure guard (#15825 criterion 1).

    Any conclusion that is not ``success`` must carry a non-empty
    ``output.title`` -- including the crash path. main()'s GateError paths
    already fall through to the single emission tail; this wrapper closes
    the remaining holes: a non-GateError exception, and argparse's
    ``SystemExit`` (code 2, raised before anything is parsed). The guard
    therefore no longer depends on the CLI site passing literals to
    ``type=`` arguments forever -- a ``--flag ${{ inputs.x }}`` added six
    months from now fails loudly WITH a title instead of reopening #15825
    in silence. Exit code 0 (``--help``) propagates untouched; any other
    exit code publishes the fallback and returns the same code. Verdict
    semantics unchanged: an unreadable state is a failure, never a pass
    (rule 1).
    """
    try:
        return main(argv)
    except SystemExit as exc:
        # SystemExit derives from BaseException, not Exception: the handler
        # below never sees argparse's exit. argparse prints its own usage
        # diagnostic to stderr, so no traceback duplication here.
        code = (
            exc.code if isinstance(exc.code, int)
            else (0 if exc.code is None else 1)
        )
        if code == 0:
            raise
        _crash_fallback_publish(exc)
        print(f"[pr-gate] FAIL -- exit {code} before verdict: {exc!r}", flush=True)
        print(
            f"::error::[pr-gate] premature exit {code}: "
            f"{_workflow_command_escape(repr(exc))}",
            file=sys.stderr,
            flush=True,
        )
        return code
    except Exception as exc:
        # `repr(exc)` alone loses the causal frame -- the check-run title has
        # to stay one line, but the log is where the crash is diagnosable.
        traceback.print_exc()
        _crash_fallback_publish(exc)
        print(f"[pr-gate] FAIL -- internal error: {exc!r}", flush=True)
        print(
            f"::error::[pr-gate] internal error: "
            f"{_workflow_command_escape(repr(exc))}",
            file=sys.stderr,
            flush=True,
        )
        return 1
    finally:
        # (#25510 T-I) the per-run `gh api` tally, on every exit path.
        _print_api_quota_summary()


if __name__ == "__main__":
    raise SystemExit(_entry())
