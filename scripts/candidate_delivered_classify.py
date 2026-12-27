#!/usr/bin/env python3
"""La couche de CLASSIFICATION des candidats livres (#26364, T7).

Partie PURE de ``scripts/candidate_delivered.py`` : elle recoit l'issue, les
references croisees et les evenements de label deja lus par l'organe, et rend
le verdict motive (``classify``), les predicats de marqueur et de forme
(``is_epic``, ``is_consolidation``, ``delivery_marker``, ``closing_marker``,
``human_retraction``, ``_is_protocol_attestation``, ``has_label``), les
lectures de payload (``parse_pages``, ``_parse_cross_ref_events``,
``_parse_label_events``), la fenetre tournante (``_rotate_window``) et le
rapport des references par titre seul (``title_only_refs``).

Ce module ne parle a PERSONNE : aucune lecture de fichier, aucun appel reseau,
aucune ecriture, aucun code de sortie, aucune lecture de l'horloge, aucun
journal, aucun ``print``. Les dependances de decision qu'il importe
(``issue_containers``, ``grain_tag``, ``released_covers``,
``delivery_grammar``, ``candidate_delivered_chemins``) vivent dans
``scripts/`` ou ``scripts/coordination/`` ; l'organe met le repertoire de
coordination sur ``sys.path`` avant de l'importer, comme il le faisait pour
ses propres imports.

L'organe ``scripts/candidate_delivered.py`` re-expose tous les noms extraits
dans son espace de noms : le comportement observable est inchange.
"""
from __future__ import annotations

import json
import re
from typing import Iterable

import candidate_delivered_chemins
import issue_containers
from delivery_grammar import (
    ATTESTED,
    REVOKED,
    attestation_state,
    delivery_state,
)
from grain_tag import find_close_keyword_pr_refs, find_non_closing_refs
from released_covers import _released_covers_acceptance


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


def has_label(issue: dict, name: str) -> bool:
    return any((lab.get("name") == name) for lab in (issue.get("labels") or []))
