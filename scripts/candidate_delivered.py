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

The classification core (``classify`` and its predicates) lives in the PURE
module ``scripts/candidate_delivered_classify.py`` -- no network, no disk, no
clock -- and is re-exposed here unchanged; it is unit-tested with fixtures in
``scripts/tests/test_candidate_delivered.py``.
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
import subprocess
import sys
import time
from pathlib import Path

#13737 tranche 4 : le cluster coordination est reloge dans scripts/coordination/.
# Ce module tourne en CI depuis un checkout REDUIT : le repertoire
# voisin doit etre sur le chemin par le module lui-meme, jamais par
# l'appelant (test de replica : test_candidate_delivered_sparse_import).
_SCRIPTS_COORD_DIR = Path(__file__).resolve().parent / "coordination"
if str(_SCRIPTS_COORD_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_COORD_DIR))

# #26364 tranche T7 : la couche de classification (verdict, predicats,
# lectures de payload) vit dans un module PUR, re-expose ici sans changement.
from candidate_delivered_classify import (  # noqa: E402
    CONSOLIDATION_TAG,
    _CLOSING_MARKER_RE,
    _EPIC_RE,
    _RELEASED_HEADER_RE,
    _is_bot,
    _is_protocol_attestation,
    _parse_cross_ref_events,
    _parse_label_events,
    _rotate_window,
    classify,
    closing_marker,
    delivery_marker,
    has_label,
    human_retraction,
    is_consolidation,
    is_epic,
    parse_pages,
    title_only_refs,
)
# #26364 tranche T7 : les dependances de decision ci-dessous sont aussi
# importees par le module de classification. Elles restent chargees ici pour
# deux raisons : l'espace de noms de l'organe garde les symboles qu'il
# exposait avant l'extraction, et le contrat de chargement du checkout
# reduit (#23762) -- importer l'organe charge ces modules depuis la copie
# sparse, meme si une copie du module de classification est deja en cache.
import issue_containers  # noqa: E402,F401
from grain_tag import find_close_keyword_pr_refs, find_non_closing_refs  # noqa: E402,F401
# The coverage predicate is imported, not re-implemented: `[RELEASED]` means
# two different things and the picker is the organ that already tells them
# apart. It lives in `released_covers`, a dependency-free module, because this
# file runs in CI from a sparse-checkout that cannot host `pick_idle_grain`
# (#23762).
from released_covers import _released_covers_acceptance  # noqa: E402,F401
# #24461 -- la grammaire de l'etat de livraison est source UNIQUE, dans
# `delivery_grammar`, lue par le tapis (`pick_idle_grain.py`) comme par ce
# poseur de label. Sans ce partage, l'attestation d'une lane armait l'etat
# du tapis et JAMAIS le label -- et le tapis, qui paie sa lecture issue par
# issue, laissait passer l'issue quand son budget de sondes etait epuise.
from delivery_grammar import (  # noqa: E402,F401
    ATTESTED,
    REVOKED,
    attestation_state,
    delivery_state,
)
# #28114 -- le signal « le chemin cible est sur main » : il SOUPCONNE une
# livraison, il ne la conclut pas. Le calcul (les chemins nommes, ce que
# `main` en dit) vit dans un module a part, qui ne decide de rien : ici
# seul le verdict est lu.
import candidate_delivered_chemins  # noqa: E402,F401


LABEL_DEFAULT = "candidate-delivered"

LABEL_COLOR = "5319e7"  # purple -- "delivered, awaiting close triage"
LABEL_DESC = "Referenced by a merged PR with no post-merge activity -- candidate for close triage (#10466)"


# ---------------------------------------------------------------------------
# gh wiring
# ---------------------------------------------------------------------------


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
