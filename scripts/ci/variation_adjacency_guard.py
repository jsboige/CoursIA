#!/usr/bin/env python3
r"""variation_adjacency_guard.py -- BLOCKING gate against consecutive LIGHT-genre grains (#11170).

## Why this exists

variation-protocol.md §2 (G-VAR-3) bans two consecutive grains of the same
LIGHT genre for a lane: `LIGHT/docs` following `LIGHT/docs` is monoculture,
the exact drift the protocol exists to stop. Until #11170 the ban had NO
organ -- `Check Grain tag conformity` verified the tag is well-formed,
`G-VAR-2 light cap` counted the daily budget, but NO job compared the genre
of the grain to that of its `prev:`. A tag perfectly conformant declaring
`LIGHT/docs -- prev: LIGHT/docs` passed every gate green.

Measured on the night of 2026-08-15/16: two identical-shaped grains, three
hours apart, got OPPOSITE verdicts from the same coordinator -- #11136
(`LIGHT/docs -- prev: LIGHT/docs 11134`) merged 00:30:56Z, #11167
(`LIGHT/docs -- prev: MED/docs 11069`) held ~03:00Z. The first was not
merged by complacency: nothing in the tooling posed the question.

## What it does

Reads the PR body, parses the Grain tag + its `prev:` field (both through
the SHARED extractor `scripts/grain_tag.py`, so this organ and the guard
never diverge on what a tag is), normalises both genres through the SAME
alias table as the G-VAR-2 organ (`variation_light_cap.canonicalize_genre`),
and compares. Since #12095 the predecessor genre comes from the MERGED
sequence when the caller provides it (`--merged-prs-file`, resolved through
`resolve_merged_prev_genre`): the `prev:` field is frozen at PR-open time, so
a lane that merges grains while the PR sits open made the gate block PRs the
rule never aimed at (#11963 measured `prev: MED/guard #11841` exact at
redaction but followed by four merged grains -- the real predecessor was
`notebook-python`). The declared `prev:` keeps its documentary value
(exposed as `declared_prev_genre`) but is the source of truth ONLY when the
lane has no merged grain to consult (a first grain, or a fetch failure --
never a crash). The verdict reports which source it used in `prev_source`
(`merged-sequence` | `declared`). Comparing:

  * **BLOCK** (exit 1) when `genre == prev_genre` AND the genre is in the
    LIGHT set `{guard, ledger, docs, readme, test}` -- the absolute ban of
    §2, no escape clause. The remediation is to pick a grain of ANOTHER
    genre, never to re-tag the same work.
  * **ADVISORY** (exit 0 + `adjacent: true`) when `genre == prev_genre` and
    the genre is outside the LIGHT set (a DEEP/MED domain-core genre). §2
    allows two consecutive there "si chacun est une substance genument
    distincte" -- a judgment not mechanisable, so the organ labels, never
    blocks. A Lean specialist chaining two distinct proofs must not blush.
  * **PASS (exempted)** when `genre == prev_genre`, the genre is in the LIGHT
    set, but the grain is DECLARED `MED`/`DEEP` AND its diff is DISJOINT from
    the merged-sequence predecessor's (#14357) -- the mechanical exception
    the G-VAR-2 organ already codifies, consumed here so the blocking organ
    and the accounting organ never disagree. Fail-closed: it needs a
    POSITIVE tier and POSITIVE disjoint read, and never fires on a `declared`
    (unmeasured) predecessor. A LIGHT tier or overlapping files still blocks.
  * **PASS (lane exempt)** when the lane is listed in
    `G_VAR3_EXEMPT_LANES` (#26988, user decision Q194 a of 16/11/2026):
    the lane designated for the CI and merge organs is exempt from G-VAR-3
    -- its grains are almost all guards, and the ban targets the monoculture
    of a CONTENT worker. Only G-VAR-3 is lifted; G-VAR-1 (floor) and G-VAR-2
    (LIGHT budget) stay in force, in their own organs.
  * **PASS** otherwise -- different genres, `prev: none (premier grain)`
    (the first-grain exemption, already parsed by `parse_prev`), or a
    `prev:` absent / unreadable (already covered by the `variation-tag-prev-
    absent` label and the tag-required job).

Emits a single JSON verdict on stdout:

    {"guard_pass": true|false, "blocking": true|false, "adjacent": bool,
     "genre": ..., "prev_genre": ..., "lane": ..., "reason": "..."}

Exit codes:
  0  -- pass, or advisory (DEEP/MED adjacency)
  1  -- LIGHT-genre adjacency (the PR is non-mergeable until the worker
       picks a grain of another genre)
  2  -- caller error (unreadable body file)

## Why BLOCKING (not advisory)

The advisory label is the failure mode #11170 measures: `Check Grain tag
conformity` has been posting labels all along and the LIGHT adjacency
crossed anyway, because a label does not stop a merge and the coordinator
read the green of a check that measures something else. The same shape as
`check-variation-tag-required` (#10045) and `check-prev-close-keyword-
required` (#10093): only a required check turning `PR gate` red before
merge makes the ban hold.

## Run locally

    python scripts/ci/variation_adjacency_guard.py --body-file body.txt
    # with the #14357 exemption (fetches the current + predecessor diffs):
    python scripts/ci/variation_adjacency_guard.py --body-file body.txt \
        --merged-prs-file merged.json --pr-number 15151
"""


from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

# Make the shared extractor + the G-VAR-2 alias table importable from anywhere
# in the repo (CI runs from the repo root; local devs may run from the script
# directory).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import grain_tag as gt  # noqa: E402
sys.path.insert(0, str(Path(__file__).resolve().parent))  # T3-c: sibling scripts/ci
from variation_base_main import filter_base_main as _filter_base_main  # noqa: E402

# Same directory as this guard: the date-sliced merged-window fetcher. The
# self-sufficient recompute mode (#15739) reuses it rather than re-deriving
# the slicing -- the `--page` incident (fetch_merged_prs_since.py header)
# came from exactly such a re-derivation.
from fetch_merged_prs_since import fetch as fetch_merged_window  # noqa: E402
from fetch_merged_prs_since import since_date  # noqa: E402

# #26364 (tranche T7) : la DECISION d'adjacence vit dans un module pur,
# `scripts/ci/variation_adjacency_decision.py` (ni disque, ni reseau, ni
# horloge, ni journal, ni code de sortie). L'organe garde les EFFETS (gh,
# lecture des fichiers, stdout, code de sortie) et REEXPOSE les noms extraits
# dans son espace de noms : le contrat public de ce garde est inchange.
from variation_adjacency_decision import (  # noqa: E402
    COORDINATOR_LOGINS,
    EXEMPT_LANES,
    OVERRIDE_EXPECTED_FORM,
    _CODE_FENCE_RE,
    _CODE_SPAN_RE,
    _GENRE_SHAPE_RE,
    _MARKER_LINE_RE,
    _MARKER_RE,
    _NEXT_ANYWHERE_RE,
    _OVERRIDE_RE,
    _strip_code_spans,
    check,
    parse_override,
    resolve_merged_prev_genre,
    sequence_as_of,
)

# Nom public historique de la liste des lanes exemptees (#26988) : la liste
# est declaree une seule fois, dans le module de decision, et reexposee ici.
#
# LIAISON FIGEE : `G_VAR3_EXEMPT_LANES` est une COPIE de la valeur, pas une
# propriete dynamique -- `check` lit `EXEMPT_LANES` dans le module de
# decision. Reaffecter cet alias ici n'aurait donc aucun effet (aucun cas
# dans le depot : aucune reaffectation de `G_VAR3_EXEMPT_LANES`).
G_VAR3_EXEMPT_LANES = EXEMPT_LANES


def _gh_pr_body_comments(pr_number: int) -> dict | None:
    """``{body, comments}`` of a PR via gh; None when the fetch fails.

    Self-sufficient recompute mode only -- CI passes files, humans paste
    ``--pr-number N`` (#15739). Failure yields None and the caller degrades
    loudly (exit 2), never silently to declared data.
    """
    try:
        res = subprocess.run(
            ["gh", "pr", "view", str(pr_number), "--json", "body,comments",
             "--jq", "{body: .body, comments: "
                     "[.comments[] | {author: .author.login, body: .body}]}"],
            capture_output=True, text=True, timeout=20,
            encoding="utf-8", errors="replace",
        )
        if res.returncode != 0:
            return None
        return json.loads(res.stdout)
    except (OSError, subprocess.TimeoutExpired, json.JSONDecodeError, TypeError):
        return None


def _gh_pr_files(pr_number: int) -> set[str] | None:
    """Diff paths of a PR via ``gh pr view --json files``; None when unreadable.

    Mirrors ``variation_light_cap.collect_files_by_pr`` in timing and failure
    mode: a fetch that fails (no gh, no network, timeout, non-zero exit) yields
    None -- unreadable is never "no shared files", and the #14357 exception is
    fail-CLOSED exactly there (a MED/DEEP grain is only exempt when its diff is
    POSITIVELY disjoint from the predecessor's).
    """
    try:
        res = subprocess.run(
            ["gh", "pr", "view", str(pr_number), "--json", "files", "--jq",
             "[.files[].path]"],
            capture_output=True, text=True, timeout=20,
            encoding="utf-8", errors="replace",
        )
        if res.returncode != 0:
            return None
        return set(json.loads(res.stdout))
    except (OSError, subprocess.TimeoutExpired, json.JSONDecodeError, TypeError):
        return None


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("--body-file", metavar="FILE", default=None,
                   help="path to the PR body. Absent avec --pr-number : mode "
                        "recalcul autonome (#15739) -- le garde fetch son "
                        "propre body, ses commentaires et la fenetre de merges.")
    p.add_argument("--comments-file", metavar="FILE", default=None,
                   help="JSON list of {author, body} PR comments, scanned for "
                        "a coordinator [G-VAR-3 OVERRIDE] marker (#11708)")
    p.add_argument("--merged-prs-file", metavar="FILE", default=None,
                   help="JSON list of merged PRs {number, body, mergedAt}, to "
                        "resolve the lane's real predecessor from the merged "
                        "sequence instead of the frozen `prev:` field (#12095). "
                        "Same data source as variation_light_cap.py --replay.")
    p.add_argument("--pr-number", metavar="N", default=None, type=int,
                   help="PR number, to fetch the CURRENT PR's diff files for "
                        "the #14357 disjoint-files exemption. Without it the "
                        "exemption cannot be evaluated and the gate is "
                        "fail-closed (no exemption). Alone (no --body-file) : "
                        "self-sufficient recompute -- the exact command the "
                        "stale-red message tells a worker to paste (#15739).")
    args = p.parse_args(argv)

    if not args.body_file and not args.pr_number:
        p.error("--body-file ou --pr-number requis (mode CI : fichiers ; "
                "mode recalcul : --pr-number seul, #15739)")

    self_fetch = args.body_file is None
    override = None
    seq_as_of = None
    merged_prev = None
    merged_fallback_note = None
    merged_prs = None

    if self_fetch:
        # #15739 : la commande `--pr-number N` seule doit marcher telle
        # qu'elle est copier-collee depuis le message d'un rouge perime. Un
        # fetch qui echoue est un echec BRUYANT (exit 2) -- jamais un repli
        # silencieux sur le prev: declare, qui ferait recalculer le worker
        # contre le mauvais axe en croyant tenir le frais.
        payload = _gh_pr_body_comments(args.pr_number)
        if payload is None:
            print(json.dumps({
                "guard_pass": False, "blocking": False,
                "reason": (f"#15739 recalcul autonome : fetch gh pr view "
                           f"#{args.pr_number} illisible (gh absent, reseau, "
                           f"ou PR inexistante) -- aucun verdict rendu."),
            }), file=sys.stderr)
            return 2
        body = payload.get("body") or ""
        override = parse_override(payload.get("comments") or [])
        try:
            merged_prs = fetch_merged_window(since_date(21))
        except (RuntimeError, OSError) as e:
            print(json.dumps({
                "guard_pass": False, "blocking": False,
                "reason": f"#15739 recalcul autonome : fenetre de merges illisible ({e}).",
            }), file=sys.stderr)
            return 2
        # Filtre --base main (#18940) : elimine les PRs empilees sur une
        # branche de feature du comptage d'adjacence. Voir
        # scripts/ci/variation_base_main.py pour le contrat.
        merged_prs = _filter_base_main(
            merged_prs, warn=lambda m: print(m, file=sys.stderr)
        )
        g_probe = gt.parse_grain_tag(body)
        merged_prev = resolve_merged_prev_genre(
            merged_prs, g_probe["lane"] if g_probe else None)
        if merged_prev[0] is None and merged_prs:
            merged_fallback_note = (
                f"lane {g_probe['lane'] if g_probe else None} absente du window "
                f"merge ({len(merged_prs)} PRs) -- predecesseur resolu depuis "
                f"le prev: declare (#12636)"
            )
    else:
        try:
            with open(args.body_file, encoding="utf-8") as f:
                body = f.read()
        except OSError as e:
            print(json.dumps({"guard_pass": False, "reason": f"caller error: {e}"}),
                  file=sys.stderr)
            return 2

        if args.comments_file:
            try:
                with open(args.comments_file, encoding="utf-8") as f:
                    override = parse_override(json.load(f))
            except (OSError, ValueError) as e:
                print(json.dumps({"warning": f"comments unreadable: {e}"}),
                      file=sys.stderr)

        if args.merged_prs_file:
            try:
                with open(args.merged_prs_file, encoding="utf-8") as f:
                    merged_prs = json.load(f)
                # Filtre --base main (#18940) : voir scripts/ci/variation_base_main.py
                # pour le contrat. Sans ce filtre, un fichier de merges datant
                # d'avant le fix declencherait de faux adjacents (PRs empilees
                # sur une branche de feature).
                merged_prs = _filter_base_main(
                    merged_prs, warn=lambda m: print(m, file=sys.stderr)
                )
                g = gt.parse_grain_tag(body)
                merged_prev = resolve_merged_prev_genre(merged_prs, g["lane"] if g else None)
                if merged_prev[0] is None and merged_prs:
                    # #12636: the merged window was fetched and is non-empty, but the
                    # lane has no grain in it. The guard falls back to the declared
                    # `prev:` -- that fallback must be VISIBLE, never silent (the
                    # pre-#12095 silent fallback is exactly the defect fixed here,
                    # and a window that misses the lane deserves a note, not a mute).
                    merged_fallback_note = (
                        f"lane {g['lane'] if g else None} absente du window merge "
                        f"({len(merged_prs)} PRs) -- predecesseur resolu depuis le "
                        f"prev: declare (#12636)"
                    )
            except (OSError, ValueError) as e:
                # #15184: the unreadable path must be LOUD in the JSON verdict, not
                # only on stderr -- the pre-#12636 silent fallback is the defect
                # this closes, and a window that was fetched but could not be read
                # deserves the same note as a window that missed the lane.
                merged_fallback_note = (
                    f"window merge illisible ({e}) -- predecesseur resolu depuis le "
                    f"prev: declare (#15184)"
                )
                print(json.dumps({"warning": f"merged-prs unreadable: {e}"}),
                      file=sys.stderr)

    # #15739 : le referentiel du verdict. Sans fenetre de merges, le verdict
    # repose sur l'axe declared (prev_source le dit) et il n'y a pas de
    # sequence a dater.
    seq_as_of = sequence_as_of(merged_prs)

    # #14357: the disjoint-files exemption needs the current PR's diff AND a
    # MEASURED predecessor. When the predecessor resolved to the merged
    # sequence, fetch its files; when it fell back to the declared `prev:`
    # (unmeasured -- the silent-fallback defect), do NOT fetch and leave the
    # exemption closed. Any fetch failure yields None, which check() treats as
    # fail-closed (never "disjoint").
    current_files = None
    prev_files = None
    if args.pr_number:
        current_files = _gh_pr_files(args.pr_number)
        if merged_prev is not None and merged_prev[0] is not None:
            prev_files = _gh_pr_files(merged_prev[1])

    verdict = check(body, override=override, merged_prev=merged_prev,
                    prev_files=prev_files, current_files=current_files)
    verdict = dict(verdict)
    verdict["sequence_as_of"] = seq_as_of
    if merged_fallback_note:
        verdict["prev_source"] = "declared"
        verdict["prev_fallback"] = merged_fallback_note
        verdict["reason"] = f"{verdict.get('reason', '')} {merged_fallback_note}".strip()
    print(json.dumps(verdict, ensure_ascii=False))
    return 0 if verdict["guard_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
