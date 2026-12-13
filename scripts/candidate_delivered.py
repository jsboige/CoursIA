#!/usr/bin/env python3
"""Candidate-delivered labeler -- the missing ORGAN for issue #10466.

#10466 diagnosed why the pool ``gh issue list --state open`` is saturated with
work that is already delivered but not closed: delivery PRs write ``See #N``
-- the marker of a PARTIAL tranche per git-workflow.md -- even when the tranche
in fact fully resolves the issue, so GitHub does not close it. Since #23762 the
marker family is split (see ``closing_marker``): only the CLOSING forms
(``Closes``/``Fixes``/``Resolves``) are evidence of a complete delivery; the
partial forms (``See``, ``Part of``, ``Refs``) classify as ``partial`` and never
earn the label -- a tranche is not a delivery. The issue stays in the pool, the
next worker reads it as available, and re-picks it in duplicate. The cost is
paid -- measured
firsthand on #9568 (delivered 2026-08-06 by #9589, then TWO post-delivery
``[CLAIMED]`` landed on it, one +4 days after the merge, dispatching a sister
lane to redo work that no longer existed).

This tool operationalises the fix described in #10466 acceptance: a scheduled
sweep that, for each OPEN non-EPIC issue, looks for a MERGED PR referencing it
(GitHub cross-referenced timeline event with ``pull_request.merged_at`` set),
checks that the issue has had NO comment activity after that merge, and -- if
both hold -- poses the label ``candidate-delivered``. The pool scan then becomes
a filter::

    gh issue list --state open --search '-label:candidate-delivered'

rather than a judgement every worker re-derives in isolation.

ADVISORY, never auto-close (#10466 "Ce que l'organe ne doit pas faire"):

  - Closing an issue requires reading the body + confronting the verdict (G.9);
    an auto-close on a reference heuristic would produce the inverse fault. The
    label SIGNALS, a human (or ai-01) DECIDES.
  - Only a PR whose state is ``MERGED`` counts. A ``Closes #N`` on an unmerged
    PR is worth nothing.
  - EPICs are excluded: a living EPIC referenced by a merged PR stays open
    correctly (``See #N`` is right for a partial delivery). EPIC detection is
    by **title or label containing "EPIC"** (case-insensitive). The
    checkbox-based heuristic suggested in #10466 was measured firsthand and is
    UNRELIABLE: EPIC #1454 carries no task checkboxes at all, while the
    delivered leaf #10143 carries 4 unchecked acceptance boxes -- so
    "unchecked checkbox => EPIC" is wrong in both directions. Title/label is the
    robust signal (covers #1454 "[EPIC]", #3801 "EPIC:", #10355/#4362 label
    EPIC). This exclusion rule is written here per acceptance #3 (the motif is
    in the workflow, not patched by hand).
  - Issue CONTAINERS are excluded (#17956): an audit-partition title
    (``[Audit #N] Serie ... — partition``) or a body task list naming >= 2
    sub-issues tracks MANY targets -- one merged PR delivers one tranche at
    most, so "merged + silent" is the NORMAL state of a container, never
    close-ready evidence (measured 2026-09-26 crible: 7 of 29 READY verdicts
    were partition audits, 7 of 7 wrong). The predicate lives in
    ``scripts/coordination/issue_containers.py`` and is shared with ``verifier_cleanup.py`` so the
    labeler and the closure pass cannot drift (#17956 constraint 1).
  - An OPEN PR referencing the issue means work in flight -- excluded as
    ``in_flight`` (#11100): the correct `See #N` syntax for a partial delivery
    must not produce the "probably delivered" label. Measured on #10984
    (open #10986 + six merged PRs = a multi-phase rollout the old heuristic
    mislabeled). An open *issue* mention does NOT trigger this: only PR refs.
    The reason SPLITS the two origins of the cross-referenced event (#18102):
    a PR whose body/title declares the issue ("plausible next phase") vs a
    comment-only mention on a PR that never names it (contextual, undeclared
    -- e.g. a census comment on another family's PR, permanent while that PR
    stays open, measured freezing #15173/#15703 out of the label forever).
    Verdict unchanged in both cases; the title stays closed for labelling.
  - A merged PR counts ONLY if it carries a **declared delivery marker**
    (`See #N` / `Part of #N` / `Closes #N` / `Fixes #N` / `Refs #N`) in its
    CURRENT body (#15060, measured 2026-09-10). The timeline's
    ``cross-referenced`` event is posed when the body FIRST mentions the issue
    and is never retracted when the mention later disappears: #15149's
    cross-ref survived a body amend that removed every mention, and #15200
    referenced #15060 only contextually (research prep for SC-2c, "verified by
    dispatch #15060", worktree name) -- neither DELIVERED the issue, yet both
    merged PRs satisfied "merged + silent" and mislabeled it. The repo's link
    discipline (git-workflow.md) requires the marker for every intentional
    link, so its absence in the body is the faithful "contextual reference"
    signal. The body is read per merged PR with a per-run cache (one REST call
    per PR, whatever the number of issues that reference it); a body that
    cannot be fetched counts as NOT declared (fail-safe: no label).
  - A **human retraction of the label is a verdict, and it sticks** (#14307).
    Removing the label after a firsthand check is a decision about *this*
    issue ("acceptance not satisfied", "engine on user hold"); a later merge
    that merely *mentions* the issue does not overturn it. Without this
    memory the sweep re-posed the label over 30 human retractions on 16
    issues, measured 2026-09-02 -- #11601 and #10475 had been round the loop
    five times each, and #10038 came back top of the picker's ``delivered``
    urn two days after a 15-line measured verdict said it was not delivered.
    The bot's OWN retractions (``active`` / ``in_flight``) are hysteresis,
    not verdicts, and do NOT stick; a human who re-poses the label by hand
    hands control back to the sweep.
  - The protocol's ``[INFO] candidate-delivered`` attestation comments do
    NOT count as post-merge activity (#17759, mecanisme B, arbitrage ai-01
    2026-09-25). The protocol PRESCRIBES that comment
    (proactive-coordination.md R5), so counting it destroyed the silence
    precondition on exactly the issues the label was missing: no label ->
    lane must attest -> the attestation makes the issue ``active`` -> no
    label (measured #15689: delivered 2026-09-14, two attestations, still
    unlabeled). ONLY a comment whose body STARTS with the marker is ignored;
    any other comment (discussion, contradiction, quote of the marker)
    still reads as active, and the human retraction path (#14307) is
    untouched -- retraction stays possible.
  - ``no_delivery`` issues whose merged PR carries ``#N`` anchored in its
    TITLE are counted and named in the run log (#17759, partie additive):
    the repo's canonical ``type(scope,#N):`` title form is invisible to the
    body-only delivery marker -- 19 issues on a 250-PR sample. A REPORT,
    never a label: the title channel stays CLOSED for labelling (arbitrage
    ai-01 -- it would re-open #15060's contextual-mention false positives,
    e.g. #17713 <- #17715, a partial delivery).

The classification core (``classify``) is a PURE function -- no network -- so it
is unit-tested with fixtures in ``scripts/tests/test_candidate_delivered.py``.
The ``main`` driver wires it to ``gh`` (timeline + issue view) and applies or
removes the label idempotently.

Usage::

    python scripts/candidate_delivered.py --dry-run        # log only, no labels
    python scripts/candidate_delivered.py                  # apply labels (CI)
    python scripts/candidate_delivered.py --label NAME     # override label name

Exit code is always 0 (advisory). The actionable payload is the set of labeled
issues, NEVER the green conclusion.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
from typing import Iterable
from pathlib import Path

#13737 tranche 4 : le cluster coordination est reloge dans scripts/coordination/.
# Ce module tourne en CI depuis un checkout REDUIT : le repertoire
# voisin doit etre sur le chemin par le module lui-meme, jamais par
# l'appelant (test de replica : test_candidate_delivered_sparse_import).
_SCRIPTS_COORD_DIR = Path(__file__).resolve().parent / "coordination"
if str(_SCRIPTS_COORD_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_COORD_DIR))

import issue_containers  # noqa: E402
from grain_tag import find_close_keyword_pr_refs, find_non_closing_refs
# The coverage predicate is imported, not re-implemented: `[RELEASED]` means
# two different things and the picker is the organ that already tells them
# apart (see the block above `_is_protocol_attestation`). It lives in
# `released_covers`, a dependency-free module, because this file runs in CI
# from a sparse-checkout that cannot host `pick_idle_grain` (#23762).
from released_covers import _released_covers_acceptance
# #24461 -- la grammaire de l'etat de livraison est source UNIQUE, dans
# `delivery_grammar`, lue par le tapis (`pick_idle_grain.py`) comme par ce
# poseur de label. Sans ce partage, l'attestation d'une lane armait l'etat
# du tapis et JAMAIS le label -- et le tapis, qui paie sa lecture issue par
# issue, laissait passer l'issue quand son budget de sondes etait epuise.
from delivery_grammar import (  # noqa: E402
    ATTESTED,
    REVOKED,
    attestation_state,
    delivery_state,
)
# #28114 -- le signal « le chemin cible est sur main » : il SOUPCONNE une
# livraison, il ne la conclut pas. Le calcul (les chemins nommes, ce que
# `main` en dit) vit dans un module a part, qui ne decide de rien : ici
# seul le verdict est lu.
import candidate_delivered_chemins  # noqa: E402

LABEL_DEFAULT = "candidate-delivered"

# #25082 -- la classe `consolidation` : le LABEL, et lui seul. C'est le meme
# predicat que `pick_idle_grain.is_consolidation` (parite epinglee par
# `test_parite_de_la_classe_consolidation_avec_le_tapis`). Il est recopie ici
# en trois lignes plutot qu'importe : ce fichier tourne en CI depuis un
# sparse-checkout qui ne peut pas heberger `pick_idle_grain` (#23762).
CONSOLIDATION_TAG = "consolidation"


def is_consolidation(labels: Iterable[str]) -> bool:
    """True si l'issue porte le label `consolidation` (casse et espaces toleres)."""
    return any((lab or "").strip().lower() == CONSOLIDATION_TAG
               for lab in labels or [])
LABEL_COLOR = "5319e7"  # purple -- "delivered, awaiting close triage"
LABEL_DESC = "Referenced by a merged PR with no post-merge activity -- candidate for close triage (#10466)"

# EPIC detection: title OR any label contains "epic" as a word (case-insensitive).
# Measured firsthand: #1454 "[EPIC] ...", #3801 "EPIC: ...", #10355/#4362 label EPIC.
# Word boundaries avoid false positives like "Epictetus" / "epicycle".
_EPIC_RE = re.compile(r"\bepic\b", re.IGNORECASE)


def is_epic(title: str, labels: Iterable[str]) -> bool:
    """True if the issue is an EPIC by title or label (case-insensitive 'epic')."""
    if _EPIC_RE.search(title or ""):
        return True
    return any(_EPIC_RE.search(lab or "") for lab in labels)


# #23762: the marker family splits in two, and only the CLOSING class
# (`Closes`/`Fixes`/`Resolves`) is evidence of a complete delivery.
# `See #N` / `Part of #N` are the repo's markers for a PARTIAL contribution
# (git-workflow.md): a merged tranche followed by silence -- the lane moved on,
# the rest waits its turn in the belt -- produces exactly the "merged + silent"
# shape that used to earn the label. Measured by the secretariat (c228,
# 2026-10-31): `Part of #22178` on #22202 is a reference to its umbrella, not a
# delivery, and that marker is the mechanism behind the false positive.
def closing_marker(body: str, number: int) -> bool:
    """True iff ``body`` claims a COMPLETE delivery of issue ``number``.

    Same adjacency rule as :func:`delivery_marker` (the marker directly before
    the number), restricted to the closing keywords. A body that carries only
    a partial marker is a delivered tranche, not a delivered issue.
    """
    return any(hit["number"] == number
               for hit in find_close_keyword_pr_refs(body or ""))


def delivery_marker(body: str, number: int) -> bool:
    """True iff ``body`` declares delivery of issue ``number``.

    The marker must sit directly before the number (only whitespace or a
    colon in between) and the ``#`` is required: "See the #N protocol" and
    "see 42 results" do not match, and a mention of a DIFFERENT issue
    does not. Conservative by design -- this gate decides
    whether a merged PR counts as evidence of delivery, and an unreadable
    reference must fail safe (#15060), not produce a candidate.
    """
    # Keep the delivery/closing distinction on the repo's shared parser.
    # In particular, code citations such as `` `Closes #N` `` are not claims.
    hits = find_close_keyword_pr_refs(body or "")
    if any(hit["number"] == number for hit in hits):
        return True
    return any(hit["number"] == number
               for hit in find_non_closing_refs(body or ""))


def _is_bot(actor: str) -> bool:
    """True if ``actor`` is a GitHub App/bot login (``...[bot]``).

    An empty or unknown actor is treated as HUMAN. The asymmetry is
    deliberate: the fault this guards against is *discarding a human
    verdict*, so an unreadable actor errs towards preserving the verdict
    rather than towards re-posing the label.
    """
    return (actor or "").endswith("[bot]")


# Which protocol comments count as ATTESTATIONS -- i.e. do not break the
# silence precondition -- is NOT a decision this module gets to make alone.
# The picker already draws that line on the same markers, and a second,
# independently written rule diverged from it on the very first real comment
# (measured 2026-10-27, Hermes review of this PR): `[RELEASED]` has TWO
# senses -- a lane hands the item back on a real barrier, or it reports the
# acceptance as already covered. `scripts/coordination/released_covers.py` (ex-pick_idle_grain)
# separates them with ``_released_covers_acceptance``; this module IMPORTS
# that predicate
# instead of re-deriving it, so the label decision and the belt decision
# cannot disagree on the same comment (class #17956, the same argument the
# ``issue_containers`` branch below invokes for itself).
#
#   `[INFO] candidate-delivered`         attestation -- the label's own idiom
#   `[DELIVERED] lane ... -- PR #N`      attestation for BOTH organs when the
#                                        marker line carries no `paths:` clause
#                                        (epic-wide delivery) -- #24461 residu
#                                        (11/11): the belt already excluded the
#                                        issue, but only through a budgeted
#                                        per-issue probe (fail-OPEN served it
#                                        anyway, 76/120); with a `paths:` clause
#                                        it stays a TRANCHE and arms neither.
#                                        Cf. `delivery_grammar.attestation_state`
#   `[RELEASED] lane ... -- <coverage>`  attestation -- delivered, per picker
#   `[RELEASED] lane ... -- <barrier>`   ACTIVITY -- nothing was delivered;
#                                        the item becomes servable again
#   `[CLAIMED]` / `[CLAIMED-AMEND]`      ACTIVITY -- a claim OPENS work.
#                                        `check_lane_claim.py` classifies it
#                                        as "opens a claim", the opposite of a
#                                        closure, and it is the only signal
#                                        saying a lane works there right now
#
# Two measured instances stay the motivation for the narrower rule:
# - #17759 mecanisme B: the loop closed on #15689 -- delivered 2026-09-14,
#   two `[INFO] candidate-delivered` attestations (09-15, 09-21), never
#   labeled. Arbitrage ai-01 2026-09-25: the comment the protocol PRESCRIBES
#   cannot destroy the precondition it exists to serve.
# - #20078 (measured 2026-10-27): delivered by merged #20079, then protocol
#   markers after the merge, none recognized.
#   NOTE, mesure sur cette meme issue : it currently reads ``no_delivery``, not
#   ``active``. Merged #20079 writes ``See #20078`` in its body, and yet the
#   timeline of #20078 carries NO cross-referenced event for it (measured
#   2026-10-27: the four events are #19464, #20246 and nothing else). The same
#   PR's ``Part of #19093`` DID produce one on #19093, so this is not "the
#   marker was not written" -- the asymmetry is observed and UNEXPLAINED.
#   Two independent defects, one per axis: this change closes the marker axis,
#   and the missing cross-reference is reported separately as an open question
#   rather than attributed to an unverified cause.
#   SCOPE, dit plutot que sous-entendu : the marker axis it closes is now the
#   NARROW one. `[CLAIMED]` deliberately no longer counts as bookkeeping, so
#   #20078's own `[CLAIMED]` comments keep it active -- and `[RELEASED] ... deja
#   livre, rien a reprendre` reads as a bare release for the picker too, since
#   that wording is not one of its coverage motifs. The two organs agree, which
#   is the point; whether "deja livre" ought to BE a coverage motif is a
#   question for the picker's grammar, not for this sweep.
#
# STARTS-WITH only: a quote or a discussion of a marker is an ordinary
# comment and still reads as active; a comment without a body key (old
# fixtures, unreadable payloads) also reads as active -- fail-safe, never
# label on unreadable data.
_CLOSING_MARKER_RE = re.compile(
    r"^\s*(?:\[INFO\]\s*candidate-delivered\b|\[DELIVERED\])"
)
_RELEASED_HEADER_RE = re.compile(r"^\s*\[RELEASED\]")


def _is_protocol_attestation(comment: dict) -> bool:
    """Does this comment attest a CLOSURE (hence not activity)?"""
    body = comment.get("body") or ""
    if _CLOSING_MARKER_RE.search(body):
        return True
    if _RELEASED_HEADER_RE.search(body):
        # The picker's predicate, not a local copy: a bare `[RELEASED]` is a
        # hand-back on a barrier and leaves the item servable.
        return _released_covers_acceptance(body)
    return False


def human_retraction(label_events: list[dict] | None) -> dict | None:
    """The latest label event by a non-bot actor, iff it is a removal.

    Returns the event dict, or ``None`` when the label has never been touched
    by a human, or when a human's latest action was to *pose* the label --
    which hands control back to the sweep (the documented escape hatch).

    Bot events are ignored entirely: the sweep's own ``active`` /
    ``in_flight`` retractions are hysteresis, not verdicts, and must stay
    revisable on the next run.
    """
    human = [e for e in (label_events or []) if not _is_bot(e.get("actor", ""))]
    if not human:
        return None
    latest = max(human, key=lambda e: e.get("created_at") or "")
    return latest if latest.get("event") == "unlabeled" else None


def classify(
    issue: dict,
    cross_refs: list[dict],
    label_events: list[dict] | None = None,
) -> tuple[str, str]:
    """Classify one open issue against its cross-referenced PRs.

    Args:
        issue: ``{"number", "title", "labels": [str], "created_at": ISO,
               "comments": [{"created_at": ISO}, ...]}``
        cross_refs: ``[{"pr_number": int, "merged_at": ISO|None}, ...]`` --
                    GitHub cross-referenced timeline events.
        label_events: ``[{"event": "labeled"|"unlabeled", "actor": str,
                      "created_at": ISO}, ...]`` for THIS label. ``None``
                      (the default) means "not consulted" and preserves the
                      pre-#14307 behaviour, so existing callers are unaffected.

    Contract -- ``issue["comments"]`` must carry the THREAD of the issue.
    The attestation branch reads it (and only it): a payload fetched
    without its comments therefore sees no living attestation, and the
    issue falls back to the reference heuristic. This is not a bug today
    (``main`` loads the comments), but it was an IMPLICIT contract: it is
    written down here, and pinned by
    ``test_sans_commentaires_pas_d_attestation_voyait`` (review Hermes,
    2026-11-03, note de suivi).

    Returns:
        ``(verdict, detail)`` where verdict is one of:
        ``"epic"``         -- excluded (EPIC by title/label)
        ``"container"``    -- excluded (audit partition / sub-issue task list,
                              #17956 -- one merged PR delivers one tranche at
                              most, silence proves nothing)
        ``"retracted"``    -- a human removed the label: verdict stands (#14307)
        ``"no_delivery"``  -- no merged PR references it, or every merged PR
                              references it only contextually (no delivery
                              marker in its body, #15060)
        ``"in_flight"``    -- an OPEN PR references it: work in progress (#11100)
        ``"partial"``      -- a merged PR declares a PARTIAL contribution
                              (`See`/`Part of`/`Refs`) and none carries a
                              closing keyword (`Closes`/`Fixes`/`Resolves`):
                              a tranche is not a delivery (#23762)
        ``"active"``       -- a comment landed after the latest merge
        ``"candidate"``    -- delivered + silent: pose the label. Depuis
                              #28114, aussi : une **SUSPICION** de livraison
                              (le fil porte `[INFO] suspicion-livraison` --
                              le chemin cible a bouge sur `main` apres le
                              dernier mouvement de l'issue). Une suspicion
                              n'est pas une preuve : elle route le grain
                              vers l'urne, elle ne clot rien.
        ``"attested"``     -- the thread carries a LIVING attestation:
                              the `[INFO] candidate-delivered` forms,
                              `[RELEASED] ... acceptance deja couverte`, or
                              -- depuis le residu #24461 (11/11) -- la forme
                              `[DELIVERED] lane X -- PR #N` SANS clause
                              `paths:`. Le dossier `[CLOSURE PREFLIGHT]`
                              n'arme pas le label (`dossier=False`).
                              **Exception, classe `consolidation`** (#25082) :
                              la forme `[DELIVERED] lane` n'y arme PAS le
                              label -- c'est une tranche d'un chantier
                              multi-tranches (#22500), que le tapis n'ecarte
                              que 48 h : pose the label (#24461)
        ``"attestation_revoked"`` -- the thread carries a RETRACTED
                              attestation (`[NOT-DELIVERED]` /
                              `[INFO] candidate-delivered-revoked`): remove
                              the label, and let no other path arm it (#24461)
    """
    title = issue.get("title", "")
    labels = issue.get("labels", []) or []
    if is_epic(title, labels):
        return ("epic", f"EPIC by title/label: {title!r}")

    # #17956: same shape-exclusion class as EPIC -- a container (audit
    # partition, sub-issue task list) is excluded BEFORE any reference
    # heuristic, because "merged + silent" is its normal mid-rollout state.
    # Shares the predicate with verifier_cleanup.py (scripts/coordination/issue_containers.py) so
    # the label decision and the closure verdict cannot diverge.
    if issue_containers.looks_container(title, labels, issue.get("body")):
        return ("container",
                f"container (partition/task list): {title!r}")

    # #14307: a human retraction pre-empts the reference heuristic entirely.
    # It sits before in_flight/active/candidate because it is not evidence
    # about delivery -- it is a decision about this label on this issue, and
    # a heuristic over references has no standing to overturn it.
    retraction = human_retraction(label_events)
    if retraction is not None:
        who = retraction.get("actor") or "unknown"
        when = retraction.get("created_at") or "?"
        return ("retracted", f"label removed by {who} on {when}; verdict stands")

    # #24461 -- l'ATTESTATION d'une lane arme le LABEL, et une RETRACTATION
    # le retire. L'etat du fil se lit avec la MEME grammaire que le tapis
    # (`delivery_grammar`, source unique) : une attestation VIVANTE dit
    # « les criteres sont couverts, rend la main », une retractation dit
    # « ce n'est pas livre ».
    #
    # Pourquoi cela change la donne : le tapis ecarte deja ces issues, mais
    # il le fait par une SONDE par issue, donc par un budget de sondes --
    # epuise, la sonde rend fail-OPEN et l'issue est servie comme un grain
    # neuf (mesure #24461 : 37 des 120 grains servis portaient un marqueur
    # vivant, contre 1 issue sur 165 portant le label). Le LABEL, lui, est
    # dans le payload du pool : il rend l'exclusion gratuite.
    #
    # La branche se place APRES la retraction humaine (un verdict humain
    #prime sur tout, #14307) et AVANT l'heuristique de references : une
    # attestation vivante EST une livraison, et une retraction doit
    # empecher l'heuristique de re-armer un label que le fil a retire.
    # `dossier=False` : l'organe qui parse le dossier `[CLOSURE PREFLIGHT]`
    # n'est pas dans le sparse-checkout de ce cron (#23762), donc le poser
    # ici armerait le label en local et pas en CI -- deux comportements pour
    # le meme depot. Le dossier reste le signal de l'adjoint, et le tapis
    # (qui tourne sur le depot complet) continue de le lire.
    #
    # #25082 -- la classe `consolidation` garde la grammaire ETROITE. Une
    # consolidation est un chantier MULTI-tranches (#22500) : la lane qui en
    # livre une poste `[DELIVERED] lane X -- PR #N`, et le tapis n'ecarte
    # l'issue que 48 h (`CONSOLIDATION_LAG_H`) -- « le label reste intact ».
    # Depuis le residu #24461 (11/11), ce meme marqueur armait AUSSI le
    # label : la regle des 48 h ne mordait plus, et la consolidation sortait
    # du tapis pour de bon. Mesure du 13/11 : 6 des 27 consolidations
    # ouvertes portaient le label, dont #20298 (six tranches livrees, cinq
    # paliers restants) et #20316 (six tranches, trois restantes). Pour cette
    # classe, seule une attestation PROPRE (`[INFO] candidate-delivered`,
    # `[RELEASED] ... acceptance deja couverte`) arme le label ; le marqueur
    # de lane y redevient ce qu'il est sur un chantier multi-tranches -- une
    # tranche -- et l'issue retombe sur l'heuristique de references.
    bodies = [c.get("body") or "" for c in (issue.get("comments") or [])]
    if is_consolidation(labels):
        attestation = delivery_state(bodies, lane_marker=False, dossier=False)
    else:
        attestation = attestation_state(bodies, dossier=False)
    if attestation == ATTESTED:
        return ("attested",
                "attestation de livraison vivante dans le fil "
                "(meme grammaire que le tapis)")
    if attestation == REVOKED:
        return ("attestation_revoked",
                "retractation de l'attestation dans le fil "
                "([NOT-DELIVERED] / candidate-delivered-revoked)")

    # #11100: an OPEN PR referencing the issue is work in flight -- the
    # multi-phase rollout shape (e.g. #10984, referenced by open #10986 plus
    # six merged PRs). Partial deliveries write `See #N` correctly, so the
    # "merged + silent" heuristic alone mislabels the rollout as delivered.
    # #18102: the REASON now separates the two ways a cross-referenced event
    # comes to exist on an open PR. A PR whose body/title mentions the issue
    # plausibly carries its next phase; a PR whose body/title never mention it
    # was cross-referenced by a COMMENT alone (e.g. a census comment listing
    # issues from other families -- permanent while the PR stays open) and the
    # mention is contextual. The verdict stays in_flight in both cases (change
    # of reason first, verdict unchanged); an unreadable body defaults to
    # "undeclared", fail-safe like #15060. Reading the PR title here informs
    # the reason of an already-decided verdict -- it is NOT the #17759 title
    # channel, which stays closed for every labelling decision.
    open_prs = [r for r in cross_refs if r.get("is_pr") and r.get("state") == "open"]
    if open_prs:
        target_n = issue.get("number")
        anchor = re.compile(rf"#{target_n}\b") if target_n else None

        def _declared_open(r: dict) -> bool:
            if anchor is None:
                return False
            return bool(anchor.search(r.get("body") or "")
                        or anchor.search(r.get("title") or ""))

        declared_open, comment_only = [], []
        for r in open_prs:
            (declared_open if _declared_open(r) else comment_only).append(r)
        parts = []
        if declared_open:
            prs = ", ".join(f"#{r['pr_number']}" for r in declared_open)
            parts.append(f"open PR(s) {prs} declare this issue in body/title "
                         f"(plausible next phase)")
        if comment_only:
            prs = ", ".join(f"#{r['pr_number']}" for r in comment_only)
            parts.append(f"open PR(s) {prs} reference it via comments only "
                         f"(cross-referenced contextual mention, undeclared)")
        return ("in_flight", "; ".join(parts))

    # #28114 -- la SUSPICION de livraison : le fil porte le marqueur
    # `[INFO] suspicion-livraison`, pose par l'organe qui a compare le
    # chemin cible au contenu de `main` (`candidate_delivered_chemins`).
    # Ce n'est PAS une livraison constatee -- aucune PR mergee ne declare
    # l'issue -- mais c'est assez pour que le grain cesse d'etre servi
    # comme neuf : il part a l'URNE, avec le label candidat, et la decision
    # de cloture revient au coordinateur et a l'adjoint, qui lisent les
    # criteres.
    #
    # La branche se place APRES `in_flight` (une PR ouverte dit que le
    # travail est en cours : le grain doit rester servi) et AVANT les
    # references (une PR mergee qui ne cite pas l'issue ne dit rien du
    # chemin cible : c'est justement ce cas que le signal couvre).
    suspicion = candidate_delivered_chemins.suspicion_dans_le_fil(bodies)
    if suspicion:
        return ("candidate",
                f"SUSPICION -- {suspicion} : le chemin cible a bouge sur "
                f"`main` apres le dernier mouvement de l'issue. Ce n'est pas "
                f"une preuve de livraison -- le grain part a l'urne (label "
                f"candidat) et la cloture revient au coordinateur")

    merged = [r for r in cross_refs if r.get("merged_at")]
    if not merged:
        return ("no_delivery", "no merged PR references the issue")

    # #15060: a merged PR counts as evidence of delivery only if its CURRENT
    # body declares THIS issue (See/Part of/Closes/Fixes/Refs marker for the
    # issue number -- a PR body links `See #<issue>`, its own number is never
    # the target). The cross-referenced timeline event is posed on first
    # mention and never retracted when the mention is later amended away; a
    # contextual mention (grain title "(#N)", "verified by dispatch #N") is
    # research context, not a delivery claim.
    target = issue.get("number")
    if not target:
        return ("no_delivery", "issue number unavailable -- delivery marker unverifiable")
    declared = [r for r in merged if delivery_marker(r.get("body") or "", target)]
    if not declared:
        prs = ", ".join(f"#{r['pr_number']}" for r in merged)
        return ("no_delivery",
                f"merged PR(s) {prs} mention the issue only contextually "
                f"(no See/Part of/Closes/Fixes marker in their body) -- not a delivery")

    # #23762: declared -- but only as TRANCHES. A partial marker is the repo's
    # spelling for a contribution of one tranche, and silence after it is the
    # belt's normal state (the next tranche waits its turn), not proof that the
    # issue is done. Only a closing keyword claims the issue as a whole.
    if not any(closing_marker(r.get("body") or "", target) for r in declared):
        prs = ", ".join(f"#{r['pr_number']}" for r in declared)
        return ("partial",
                (f"merged PR(s) {prs} declare a PARTIAL contribution "
                 f"(See/Part of/Refs, no Closes/Fixes/Resolves) -- "
                 f"a tranche is not a delivery"))

    # ISO 8601 timestamps sort lexicographically; string max is correct.
    # #17759 mecanisme B: the comments the protocol PRESCRIBES to attest a
    # closure are not activity -- they do not break the silence precondition.
    # Which forms those are is decided by `_is_protocol_attestation` above,
    # on the picker's grammar, not on a list repeated here.
    latest_merge = max(r["merged_at"] for r in declared)

    comment_dates = [
        c["created_at"] for c in (issue.get("comments") or [])
        if c.get("created_at") and not _is_protocol_attestation(c)
    ]
    last_activity = max(comment_dates + [issue.get("created_at", "")])

    if last_activity and last_activity > latest_merge:
        return ("active", f"issue active after merge ({last_activity} > {latest_merge})")
    return ("candidate", f"delivered {latest_merge}, no post-merge activity")


# ---------------------------------------------------------------------------
# gh wiring
# ---------------------------------------------------------------------------

def parse_pages(text: str) -> object | None:
    """Parse a `gh` stdout that may hold SEVERAL JSON documents.

    ``gh api --paginate`` prints **one JSON document per page**: the output of
    a two-page thread or timeline is ``[{...}][{...}]``, which is NOT valid
    JSON. A single ``json.loads`` raised ``Extra data`` there, so a perfectly
    correct GitHub answer was read as an empty (or failed) read -- a false
    veto, or a silently skipped timeline (reserve du coordinateur du
    26/11 sur #28454).

    List pages are concatenated in order; a lone document is returned as-is;
    an unreadable output returns ``None`` -- never an empty list, which would
    read as "no result" instead of "unknown".
    """
    decoder = json.JSONDecoder()
    pages: list[object] = []
    index = 0
    length = len(text)
    while index < length:
        while index < length and text[index].isspace():
            index += 1
        if index >= length:
            break
        try:
            document, end = decoder.raw_decode(text, index)
        except json.JSONDecodeError:
            return None
        pages.append(document)
        index = end
    if not pages:
        return None
    if all(isinstance(page, list) for page in pages):
        merged: list[object] = []
        for page in pages:
            merged.extend(page)  # type: ignore[arg-type]
        return merged
    if len(pages) == 1:
        return pages[0]
    return None


def _gh_json(args: list[str]) -> object:
    """Run a gh command, return parsed JSON (or None if empty). Raise on failure.

    The payload may hold SEVERAL JSON documents (``gh api --paginate`` prints
    one per page): they are flattened by :func:`parse_pages`.
    """
    proc = subprocess.run(
        ["gh", *args],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh failed ({proc.returncode}): {proc.stderr.strip() or proc.stdout.strip()}")
    if not proc.stdout.strip():
        return None
    parsed = parse_pages(proc.stdout)
    if parsed is None and proc.stdout.strip() != "null":
        # Un JSON illisible reste une ERREUR ici : cet organe tourne en CI et
        # doit echouer bruyamment plutot que de lire « rien » dans une reponse
        # illisible. Le cas « null » est une reponse legitime, pas une panne.
        raise RuntimeError(f"gh returned an unreadable payload: {proc.stdout.strip()[:200]}")
    return parsed


# Plafond de lecture de la liste ouverte. Ce n'est pas un reglage de confort :
# le depot portait **588** issues ouvertes (hors PRs) le 2026-10-27, et un
# plafond a 200 ne voyait que les plus recentes (#21858..#22881). Tout ce qui
# tombait sous cette fenetre n'etait jamais classifie -- donc jamais etiquete --
# donc jamais retire de l'assiette du tapis. C'est la cause racine mesuree de
# #20078 / #19241 / #22715, servis comme neufs alors que leur livraison etait
# deja mergee (#20079 / #22454 / #22719).
LIST_LIMIT = 1000


def list_open_issues(repo: str, limit: int = LIST_LIMIT) -> list[dict]:
    """Open issues (excludes PRs) with the fields classify() needs.

    A truncated read that looks complete est le defaut, pas la troncature :
    quand la lecture ATTEINT la limite (``len(issues) >= limit``), la fonction
    le DIT au lieu de rendre une liste partielle indiscernable d'une liste
    entiere (fail-visible). Le seuil est ``>=`` et non ``>`` : a 590 issues
    lues pour ``limit=590`` la lecture est probablement complete, mais on ne
    peut pas la distinguer d'une page coupee, donc on avertit -- un
    avertissement superflu coute une ligne de log, une troncature tue coute
    une issue jamais etiquetee.
    """
    issues = list(_gh_json([  # type: ignore[return-value]
        "issue", "list", "--repo", repo, "--state", "open",
        "--limit", str(limit),
        "--json", "number,title,labels",
    ]))
    if len(issues) >= limit:
        print(f"[candidate-delivered] WARN: page pleine ({limit} issues) -- "
              f"elargir LIST_LIMIT : des issues ouvertes ne sont pas vues, "
              f"et une issue non vue ne peut jamais etre etiquetee")
    return issues


def _rotate_window(issues: list[dict], offset: int, limit: int) -> list[dict]:
    """Rotating window over the open list: start at ``offset`` (wrapping) then cap.

    Rotation, not truncation, is what keeps the sweep honest under a fixed API
    budget: the same head every run would starve the tail forever, and a tail
    that is never classified is never labelled -- the exact shape of #20078.
    Wrapping (rather than a plain slice) guarantees no issue is ever dropped
    from the pass, whatever the offset.
    """
    if offset and issues:
        off = offset % len(issues)
        issues = issues[off:] + issues[: off]
    return issues[:limit] if limit else issues


def issue_detail(repo: str, number: int) -> dict:
    """Comments (createdAt + body) and issue body for one issue.

    The comment bodies are needed by ``classify`` to recognise the protocol's
    ``[INFO] candidate-delivered`` attestations (#17759 mecanisme B): a
    comment without a body key reads as ordinary activity (fail-safe).
    The ISSUE body feeds the container predicate (#17956) -- a task list
    naming >= 2 sub-issues is only visible there.
    """
    raw = _gh_json([
        "issue", "view", str(number), "--repo", repo,
        "--json", "createdAt,comments,body",
    ])
    d = raw or {}
    return {
        "created_at": d.get("createdAt", ""),
        "body": d.get("body") or "",
        "comments": [{"created_at": c.get("createdAt", ""),
                      "body": c.get("body") or ""}
                     for c in (d.get("comments") or [])],
    }


def title_only_refs(merged_refs: list[dict], number: int) -> list[int]:
    """Merged PRs whose TITLE carries ``#number`` anchored -- report only.

    The A-mechanism blind class (#17759): the repo's canonical
    ``type(scope,#N):`` title form is invisible to the body-only
    ``delivery_marker``, so those issues classify ``no_delivery`` in
    silence. This names the population for the coordinator's log; it NEVER
    feeds a labelling decision (arbitrage ai-01 2026-09-25: the title
    channel stays closed -- #15060's contextual-mention false positives).
    """
    anchor = re.compile(rf"#{number}\b")
    return [r["pr_number"] for r in merged_refs
            if r.get("merged_at") and anchor.search(r.get("title") or "")]


def _parse_cross_ref_events(events: list[dict]) -> list[dict]:
    """Extract ``(pr_number, merged_at)`` refs from raw cross-referenced events.

    Pure (network-free) -- factored out of :func:`cross_refs_via_timeline` so the
    GitHub payload-shape handling is unit-tested independently of the network.
    Each event's ``source.issue`` carries a ``pull_request`` sub-object iff the
    referrer is a PR; ``merged_at`` on that sub-object is set iff the PR merged.
    ``state`` ("open"/"closed") distinguishes an unmerged-but-OPEN PR (work in
    flight, #11100) from a closed-unmerged one (abandoned lane) -- both carry
    ``merged_at: None``. Non-PR refs (an *issue* citing this one) yield
    ``merged_at: None`` and are ignored downstream by :func:`classify`, which
    counts only refs with a merge. Events missing a source issue number are
    dropped.

    Each ref carries ``"body": None``: the timeline payload does NOT embed the
    PR body (nor its edit history), and the network-free contract ends here.
    The driver (:func:`_with_pr_bodies`) replaces the value on the
    merged and open refs, and :func:`classify` treats a missing body as NOT declared
    (fail-safe, #15060).
    """
    refs = []
    for ev in events or []:
        src = (ev.get("source") or {}).get("issue") or {}
        if src.get("number") is None:
            continue
        is_pr = "pull_request" in src  # presence, not truthiness: {} is a PR
        pr = src.get("pull_request") or {}
        refs.append({
            "pr_number": src["number"],
            "merged_at": pr.get("merged_at"),
            "is_pr": is_pr,
            "state": src.get("state"),
            "body": None,
        })
    return refs


def _parse_label_events(events: list[dict], label: str) -> list[dict]:
    """Extract this label's ``labeled``/``unlabeled`` events from a timeline.

    Pure (network-free), same contract as :func:`_parse_cross_ref_events`:
    the events come from the timeline fetch :func:`classify` already needs,
    so the #14307 retraction memory costs **no extra API call**. Events for
    other labels, and events with no ``label.name``, are dropped.
    """
    out = []
    for ev in events or []:
        if ev.get("event") not in ("labeled", "unlabeled"):
            continue
        if ((ev.get("label") or {}).get("name")) != label:
            continue
        out.append({
            "event": ev["event"],
            "actor": ((ev.get("actor") or {}).get("login")) or "",
            "created_at": ev.get("created_at") or "",
        })
    return out


#: Alias public du parseur d'evenements du label : le balayage de suspicion
#: (`scripts/coordination/tapis_livraison.py`) consomme les memes evenements
#: pour appliquer le veto humain sur la voie d'ecriture (#28454).
parse_label_events = _parse_label_events


def _with_pr_bodies(
    repo: str, refs: list[dict], cache: dict[int, tuple[str, str]],
) -> list[dict]:
    """Attach the CURRENT body and title of each merged OR open PR to its ref.

    Merged PR body = the delivery-marker gate (#15060); merged PR title = the
    ``no_delivery`` title-only REPORT (#17759) -- never a labelling decision.
    OPEN PR body+title = the ``in_flight`` reason split (#18102): whether the
    PR itself declares the issue or the cross-referenced event was posed by a
    comment alone. Closed-unmerged PRs (abandoned lanes) are not fetched --
    they drive no verdict branch. The per-run ``cache`` holds
    ``(body, title)`` tuples so a PR referenced by several issues costs one
    REST call.

    A cross-referenced event is posed when the body FIRST mentions the issue
    and is never retracted when the mention later disappears -- #15149's
    cross-ref on #15060 survived a body amend that removed every mention.
    The current body is the only faithful signal of what the merged PR
    DELIVERED, so the driver reads it once per PR number.

    A body that cannot be fetched (PR deleted, gh hiccup) reads as ``""``
    (and its title as ``""``) -- NOT declared -- which is fail-safe: the
    sweep is advisory, and a ref it cannot verify must not produce a
    candidate label, nor claim "plausible next phase" in a reason.
    """
    out = []
    for r in refs:
        r = dict(r)
        if r.get("is_pr") and (r.get("merged_at") or r.get("state") == "open"):
            pr = r["pr_number"]
            if pr not in cache:
                try:
                    raw = _gh_json(
                        ["pr", "view", str(pr), "--repo", repo,
                         "--json", "body,title"],
                    )
                except RuntimeError:
                    raw = None
                body = (raw or {}).get("body") if isinstance(raw, dict) else None
                title = (raw or {}).get("title") if isinstance(raw, dict) else None
                cache[pr] = (
                    (body if isinstance(body, str) else "") or "",
                    (title if isinstance(title, str) else "") or "",
                )
            r["body"], r["title"] = cache[pr]
        out.append(r)
    return out


def timeline_facts(
    repo: str, number: int, label: str,
) -> tuple[list[dict], list[dict]]:
    """``(cross_refs, label_events)`` from ONE paginated timeline fetch.

    Both signals live in the same payload, so the #14307 retraction memory
    adds no request to the sweep's rate-limited budget. See
    :func:`cross_refs_via_timeline` for why the timeline endpoint is used
    rather than ``search/issues``, and why ``-q`` is not passed alongside
    ``--paginate``.
    """
    events = _gh_json([
        "api", f"repos/{repo}/issues/{number}/timeline", "--paginate",
    ]) or []
    xrefs = [ev for ev in events if ev.get("event") == "cross-referenced"]
    return _parse_cross_ref_events(xrefs), _parse_label_events(events, label)


def cross_refs_via_timeline(repo: str, number: int) -> list[dict]:
    """Cross-referenced PRs with merged_at, via the issue **timeline** endpoint.

    The timeline endpoint (``repos/{owner}/{repo}/issues/{n}/timeline``) is
    **repo-scoped**, so it answers reliably to the ``GITHUB_TOKEN`` that the CI
    cron carries. The ``search/issues`` endpoint used in the first cut is a
    *global* search and silently returns an empty result set (HTTP 200,
    ``total_count: 0``) under the soft rate-limit / scoped-token states the
    daily cron hits -- causing the **64 -> 0 candidate regression** measured
    2026-08-12 (CI run 31568734417 returned ``candidate: 0`` where the manual
    dry-run with a full-scope token found 64). The timeline endpoint does not
    have that failure mode: it is the same auth path as ``issue view``.

    ``gh api --paginate`` walks the Link headers and prints **one JSON
    document per page** (e.g. ``[page1 events][page2 events]``) -- that
    concatenation is NOT valid JSON, and a single ``json.loads`` raised
    ``Extra data`` on the largest timelines (#10488, 102 events), silently
    SKIPping them as no_delivery. The pages are now flattened by
    :func:`parse_pages`. A ``-q`` filter is deliberately NOT used here:
    with ``--paginate``, gh applies the query **per page** too, so the filter
    would be applied page by page rather than over the whole timeline.
    The event-type filter is applied in Python instead. :func:`_parse_cross_ref_events`
    then extracts the PR number and merge timestamp from each event's
    ``source.issue`` payload.
    """
    return timeline_facts(repo, number, LABEL_DEFAULT)[0]


def ensure_label(repo: str, name: str, dry_run: bool) -> None:
    if dry_run:
        return
    subprocess.run(
        ["gh", "label", "create", name, "--repo", repo,
         "--color", LABEL_COLOR, "--description", LABEL_DESC, "--force"],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )


def apply_label(repo: str, number: int, name: str, dry_run: bool) -> None:
    if dry_run:
        return
    subprocess.run(
        ["gh", "issue", "edit", str(number), "--repo", repo, "--add-label", name],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )


def remove_label(repo: str, number: int, name: str, dry_run: bool) -> None:
    if dry_run:
        return
    subprocess.run(
        ["gh", "issue", "edit", str(number), "--repo", repo, "--remove-label", name],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )


def has_label(issue: dict, name: str) -> bool:
    return any((lab.get("name") == name) for lab in (issue.get("labels") or []))


# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    # Windows console default is cp1252: a non-ASCII char in a verdict line (e.g.
    # the "→" a container verdict prints) raises UnicodeEncodeError and kills the
    # sweep mid-run. Reconfigure stdout/stderr to UTF-8, substituting a
    # replacement char for any residual unencodable byte, so the sweep survives
    # arbitrary verdict text. Pure robustness: no classification/labeling change.
    for _stream in (sys.stdout, sys.stderr):
        try:
            _stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, ValueError):
            pass  # stream without reconfigure (e.g. captured) — nothing to do
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--dry-run", action="store_true", help="log classifications, apply no labels")
    ap.add_argument("--repo", default=None, help="repo (default: gh default / GITHUB_REPOSITORY)")
    ap.add_argument("--label", default=LABEL_DEFAULT, help=f"label name (default: {LABEL_DEFAULT})")
    ap.add_argument("--limit", type=int, default=0, help="cap issues processed (0 = all)")
    ap.add_argument("--offset", type=int, default=0,
                    help="rotate the starting point of the window (modulo the open "
                         "count); the sweep costs ~2 API calls per issue against "
                         "GITHUB_TOKEN's 1000/hour, so a full pass does not fit one "
                         "run. Rotation SAMPLES, it does not cover: the start "
                         "advances by `limit` each run, so the sequence repeats "
                         "every N/gcd(limit,N) runs (59 days at N=590, limit=400, "
                         "daily cron) and consecutive windows overlap. The tail is "
                         "reached; it is not exhaustively swept.")
    ap.add_argument("--sleep", type=float, default=1.5,
                    help="seconds between issues (timeline API is REST-rate-limited)")
    args = ap.parse_args(argv)

    repo = args.repo or (subprocess.run(
        ["gh", "repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"],
        capture_output=True, text=True, encoding="utf-8").stdout.strip()
        or "jsboige/CoursIA")

    ensure_label(repo, args.label, args.dry_run)

    issues = _rotate_window(list_open_issues(repo), args.offset, args.limit)

    counts = {"candidate": 0, "active": 0, "in_flight": 0, "no_delivery": 0,
              "epic": 0, "retracted": 0, "attested": 0, "attestation_revoked": 0,
              "container": 0}
    title_only_issues = 0
    print(f"[candidate-delivered] repo={repo} mode={'dry-run' if args.dry_run else 'apply'} "
          f"open_issues={len(issues)} label={args.label}")

    body_cache: dict[int, tuple[str, str]] = {}

    for issue in issues:
        number = issue["number"]
        try:
            refs, label_events = timeline_facts(repo, number, args.label)
            detail = issue_detail(repo, number)
        except Exception as exc:  # network/gh hiccup -- skip, do not crash the sweep
            print(f"  #{number:<6} SKIP  ({exc})")
            continue
        try:
            refs = _with_pr_bodies(repo, refs, body_cache)
        except Exception as exc:  # body fetch failure -- fail safe, do not label
            print(f"  #{number:<6} SKIP  (pr body fetch failed: {exc})")
            continue

        enriched = {
            "number": number,
            "title": issue.get("title", ""),
            "labels": [lab.get("name", "") for lab in (issue.get("labels") or [])],
            "created_at": detail["created_at"],
            "body": detail.get("body", ""),
            "comments": detail["comments"],
        }
        verdict, why = classify(enriched, refs, label_events)
        counts[verdict] = counts.get(verdict, 0) + 1

        labeled = has_label(issue, args.label)
        if verdict == "candidate":
            if not labeled:
                apply_label(repo, number, args.label, args.dry_run)
            print(f"  #{number:<6} CANDIDATE  {why}")
        elif verdict == "attested":
            # #24461 -- une attestation VIVANTE arme le label. Le label est
            # ce que le tapis lit sans payer une sonde par issue.
            if not labeled:
                apply_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} ATTESTED  {why}  (label pose)")
            else:
                print(f"  #{number:<6} ATTESTED  {why}")
        elif verdict == "attestation_revoked":
            # Une attestation RETIRACEE : le label s'en va, et l'heuristique
            # de references ne peut pas le rearmer (la branche a ete prise
            # avant elle).
            if labeled:
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} revoked   {why}  (label retracted)")
            else:
                print(f"  #{number:<6} revoked   {why}")
        elif verdict == "active":
            if labeled:  # became active again -- retract the label (idempotent)
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} active     {why}  (label retracted)")
            else:
                print(f"  #{number:<6} active     {why}")
        elif verdict == "in_flight":
            if labeled:  # an open PR appeared since the label was posed -- retract
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} in_flight  {why}  (label retracted)")
            else:
                print(f"  #{number:<6} in_flight  {why}")
        elif verdict == "partial":
            # #23762: a tranche-only delivery no longer earns the label. A
            # label posed under the old merged+silent predicate is retracted
            # by the sweep itself -- hysteresis, not a verdict (#14307).
            if labeled:
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} partial    {why}  (label retracted)")
            else:
                print(f"  #{number:<6} partial    {why}")
        elif verdict == "retracted":
            if labeled:  # re-posed over a human verdict -- restore the verdict
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} retracted  {why}  (label retracted)")
            else:
                print(f"  #{number:<6} retracted  {why}")
        elif verdict == "epic":
            print(f"  #{number:<6} EPIC       excluded  ({enriched['title'][:50]})")
        elif verdict == "container":
            if labeled:  # posed under the shape-blind sweep -- retract (#17956)
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} container  {why}  (label retracted)")
            else:
                print(f"  #{number:<6} container  {why}")
        elif verdict == "no_delivery":
            if labeled:
                # A label can survive a predicate change: posed under the old
                # merged+silent heuristic, reclassified no_delivery under the
                # delivery-marker gate (#15060). Retract -- the sweep's own
                # retraction is hysteresis, never a verdict (#14307).
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} no_delivery {why}  (label retracted)")
            else:
                # #17759 partie additive : nommer la classe aveugle du
                # marqueur -- la PR mergee porte #N dans le TITRE (forme
                # canonique du depot), invisible au gate body-only. Un
                # RAPPORT pour le coordinateur, jamais un label (le canal
                # titre reste ferme, arbitrage ai-01 2026-09-25).
                ton = title_only_refs(
                    [r for r in refs if r.get("merged_at") and r.get("is_pr")],
                    number)
                if ton:
                    title_only_issues += 1
                    prs = ", ".join(f"#{p}" for p in ton)
                    print(f"  #{number:<6} no_delivery {why}\n"
                          f"           TITLE-ONLY: PR(s) {prs} portent #{number} "
                          f"dans le titre -- rapport #17759, pas un label")

        if args.sleep:
            time.sleep(args.sleep)

    print(f"[candidate-delivered] done: {counts}")
    if title_only_issues:
        print(f"[candidate-delivered] title-only refs: {title_only_issues} issue(s) "
              f"no_delivery dont la PR mergee porte #N dans le titre "
              f"-- rapport #17759, pas un label")
    return 0


if __name__ == "__main__":
    sys.exit(main())
