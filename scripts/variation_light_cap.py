#!/usr/bin/env python3
"""Detect G-VAR-2 cap-reached: a LIGHT PR merged past the lane's daily budget.

G-VAR-2 (variation-protocol.md) caps the protocol at **max(1, lane grains
merged today // 3) LIGHT PRs per lane per day, all LIGHT sub-categories
confounded** (guard, doc, refs, ... share a single budget). The cap is a
RATIO, not a flat one-per-day: see `light_budget()` below and the rationale
block above it. It is the only gate of the protocol that is **cross-PR** -- it
needs to know what the lane has ALREADY merged today -- so until now it was
counted by hand by the coordinator, who merged a 2nd LIGHT twice in one cycle
(issue #8964: measured firsthand on the 2026-07-30 wave). This tool makes the
fact VISIBLE (advisory, exit 0), it does not block.

Input: a JSON array of the day's merged PRs, each `{number, body, mergedAt,
baseRefName, ...}`, produced by:

    gh pr list --state merged --search 'merged:<YYYY-MM-DD>' --limit 500 \
        --json number,body,mergedAt,labels,files,baseRefName

`baseRefName` est **obligatoire** depuis #18940 : sans lui, les PRs empilees
sur une branche de feature seraient comptées dans le budget G-VAR-2 de la
lane. Les producteurs anterieurs au fix restent charges tels quels (filtre
retrocompatible) ; le contrat d'entrée est en `scripts/ci/variation_base_main.py`.

Modes
-----
  --replay <file>      Acceptance-test mode (#8964): for every LIGHT PR in the
                       dataset, report whether it is cap-reached (a LIGHT of the
                       same lane merged EARLIER today). Prints a table + a JSON
                       summary on stdout. The replay over the 2026-07-30 wave
                       must flag #8951 (2nd LIGHT of myia-po-2023:CoursIA) and
                       NOT flag #8909 / #8910 / #8913 (each the 1st LIGHT of its
                       lane).

  --check-pr <N>       CI mode (the current PR): report whether PR <N> would be
                       cap-reached given the already-merged PRs in <file>.
                       Consumes BOTH cap axes as a single source (#10480): the
                       TIER cap (declared/effective LIGHT count) AND the GENRE
                       cap (LIGHT-genre count, regardless of declared tier). A
                       MED/readme can therefore be `cap_reached` even though its
                       declared tier never spends the TIER budget -- closing the
                       bypass where --check-pr returned `false` while
                       --genre-signals returned `CAP-EXCEEDED-BY-GENRE` on the
                       same lane-day. Emits `cap_reached` (the union, when the
                       candidate carries the LIGHT-genre motif, #10341),
                       `tier_cap_reached`, `cap_exceeded_by_genre`, `lane`,
                       `consumed_by`, `budget_spent_by` (#14899: a ready-made
                       citation of the grain(s) that spent the budget -- the
                       merged LIGHT for the TIER axis, the merged light-genre
                       grains for the GENRE axis -- so the guard's message
                       never falls back to naming nothing), and a
                       `counts: "tier+genre"` disclosure.

Parsing
-------
Bodies are read as FULL TEXT, never line-by-line. The line-by-line bug measured
hand counted "18/38 untagged" when the true figure was "2/38": the tag is often
on the 2nd+ line of a multi-line body, and a per-line scan misses it (#8964).

Agnostic to separator and case (#8938): the three shapes observed in the wild
all parse identically after markdown noise is stripped --

    Grain: LIGHT/guard -- lane myia-po-2023:CoursIA      (em-dash)
    **Grain:** LIGHT/guard - lane myia-ai-01:CoursIA     (bold, hyphen)
    `Grain: LIGHT/refs` . **Lane:** myia-po-2024:CoursIA-2  (backticks, middot)

Exit 0 always (advisory).
"""
from __future__ import annotations

import argparse

# Filtre ``--base main`` partage (#18940) : elimine les PRs empilees sur
# une branche de feature du comptage G-VAR-2. Voir scripts/ci/variation_base_main.py
# pour la justification et le controle positif (#18910).
try:
    from variation_base_main import filter_base_main as _filter_base_main
except ImportError:
    # Fallback : un no-op (la liste est conservee telle quelle). Les anciens
    # contextes d'execution ou le module n'est pas sur sys.path continuent
    # de fonctionner -- mais le filet de comptage reste present.
    def _filter_base_main(merged_prs, *, warn=None):  # type: ignore[no-redef]
        return list(merged_prs)
import json
import re
import shlex
import subprocess
import sys
from pathlib import Path

# --- parsing ---------------------------------------------------------------

# The Grain-tag reader lives in scripts/grain_tag.py -- a SHARED extractor so
# the CI guard (variation-tag-guard.yml) and this organ read the tag the SAME
# way (#9485). The historical divergence -- a bash `grep 'Grain:'` here, a
# Python `Grain:\s*` there -- left 38% of a day's merges unattributed because
# both required the colon and a `## Grain` title form matched neither. See
# grain_tag.parse_grain_tag for the tolerated forms (title, no-colon, bold).
#
# `parse_grain` keeps the historical {tier, lane} return (no genre -- the organ
# never needed it) so the 21 existing tests asserting that exact shape do not
# break; the genre the extractor also reads is simply dropped here.
from grain_tag import GENRES, parse_grain_tag  # noqa: E402


def parse_grain(body: str) -> dict | None:
    """Extract {tier, lane} from a PR body, form-tolerant via the shared reader.

    Returns None when no `<TIER>/<GENRE>` can be read anywhere (the guard then
    flags `variation-tag-missing`). `tier` is upper-cased (LIGHT/MED/DEEP);
    `lane` is the "<machine>:<workspace>" token or None (the guard then flags
    `variation-tag-lane-missing`).
    """
    g = parse_grain_tag(body)
    if g is None:
        return None
    # #13633 -- a genre-absent tag is NOT a confident tier. The shared reader
    # always yields a genre (the regex requires `/GENRE`), but the acceptance
    # criterion is explicit ("un tag dont le genre est absent doit rendre null,
    # pas un tier"), so guard here rather than rely on the regex invariant.
    if not g.get("genre"):
        return None
    return {"tier": g["tier"], "lane": g["lane"]}


# --- requalification (coordinator override of the declared tag) ------------

# variation-protocol says the DECLARED `Grain:` tag is not self-executing: the
# coordinator re-qualifies it at merge (up: a declared LIGHT read as MED on the
# strength of the diff; down: a declared DEEP read as LIGHT). Until #8970 that
# decision lived only in a dashboard post -- invisible to this job, which then
# flagged legitimately re-qualified work (1 FP / 2 flags on the 2026-07-30
# wave: #8930, re-qualified LIGHT->MED, was still flagged CAP-REACHED).
#
# The channel is a GitHub LABEL applied at merge -- `grain-requalified:<TIER>`
# -- machine-readable, leaves the worker's body intact, cheap to query
# (`gh pr list --json ...,labels` adds the field to the SAME call, no extra
# quota). A present label OVERRIDES the declared tier for counting, in BOTH
# directions: up-qualification spares the LIGHT budget, down-qualification
# consumes it (the symmetric case #8970 asks for). The LANE is structural
# (the worker's workspace) and is never re-qualified -- it still comes from
# the declared body.
_REQUAL_LABEL_RE = re.compile(
    r"grain-requalified:\s*(LIGHT|MED|DEEP)", re.IGNORECASE
)


def label_names(pr: dict) -> list[str]:
    """Flatten a PR's `labels` field to a list of names.

    Robust to the two shapes `gh ... --json labels` can return: a list of
    strings (names) or a list of objects `{name, color, ...}` (the default).
    """
    out: list[str] = []
    for lab in pr.get("labels") or []:
        if isinstance(lab, str):
            out.append(lab)
        elif isinstance(lab, dict):
            name = lab.get("name")
            if name:
                out.append(name)
    return out


# Veine detection (#11343): a "veine" is a (lane, cited_issue#) pair. When
# 2+ PRs of the same lane cite the same issue within the same day, the
# declared/tier axis is FRANCHISSABLE (no LIGHT cap, no genre cap) and the
# only signal left is the VEIN. Extracted by lightest discipline possible:
# first `#N` AFTER the `Grain:` tag line that is NOT inside a `prev:`
# clause and is NOT the PR number itself. Title refs (e.g.
# `feat(lean,#2874)`) carry the same discipline because the merge flat-text
# contains the commit subject line, which most PRs prefix with `#N` from
# the squashed message. Returns None when no citation is found -- the
# VEIN-RUN signal is then inactive (not a false positive).
_NUMBER_REF_RE = re.compile(r"#(\d{4,6})\b")
_PREV_CLAUSE_RE = re.compile(r"prev:\s*[^—\n]*#(\d{4,6})\b")


def extract_vein_key(pr: dict) -> int | None:
    """The first issue# cited in `pr`'s body (excluding `prev:` and self).

    The vein is the issue the PR is *working on* -- the one named in the
    body or the squash-commit subject. Cross-references to OTHER PRs (the
    `prev:` field, sibling PRs in an EPIC) are NOT the vein: only the
    target issue counts. The discipline (#11343, fix c.1331p236): we
    ignore any `#N` that appears INSIDE a `prev:` clause (e.g.
    `prev: MED/tooling #11479`) because that is *adjacency* (the previous
    grain of the lane), not the vein. Without this guard, the detector
    always returns the previous-PR number -- a structural false negative
    that defeats the entire VEIN-RUN signal.

    Algorithm:
      1. Skip the first line of the body (the `Grain:` tag) -- the tag
         itself never carries the vein (it carries `lane`/`genre`/`prev`).
      2. Find every `#N` outside `prev:` clauses.
      3. Return the first `#N` that is not the PR number itself.

    Returns None when no citation is found -- the VEIN-RUN signal is
    then inactive.
    """
    body = pr.get("body", "") or ""
    pr_num = pr.get("number")
    if not body:
        return None

    # Mask out `prev: ... #N` clauses so the regex skips them.
    masked = _PREV_CLAUSE_RE.sub("prev: <adj>", body)

    # Skip the first line (the `Grain:` tag).
    if "\n" in masked:
        body_after_tag = masked.split("\n", 1)[1]
    else:
        body_after_tag = ""

    for m in _NUMBER_REF_RE.finditer(body_after_tag):
        n = int(m.group(1))
        if pr_num and n == pr_num:
            continue
        return n
    return None


def load_labels_file(path: Path) -> list[str]:
    """Load the current PR's labels from a JSON file written by the CI workflow.

    The workflow writes ``gh pr view --json labels`` output, which is the
    OBJECT ``{"labels": [{name,...}]}`` -- not a bare array (#9971). ``gh pr
    list`` returns a bare array of PR objects (each carrying ``.labels``), and
    a hand-written file may hold a bare ``[{...}]`` or ``["str"]``. Accept all
    three shapes so the verdict never depends on which ``gh`` subcommand fed
    the file: previously the object form was double-wrapped into
    ``{"labels": {"labels": [...]}}`` and ``label_names`` iterated only the key
    string ``"labels"``, silently dropping every real label.
    """
    if path.exists() and path.read_text(encoding="utf-8").strip():
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            raw = []
    else:
        # Tolerate a missing/empty file (treat as no labels) rather than crash:
        # the CI workflow always writes valid JSON (`gh pr view` or a `printf
        # '[]'` fallback), but a manual invocation should not hard-fail.
        raw = []
    if isinstance(raw, dict):
        raw = raw.get("labels") or []
    return label_names({"labels": raw})


def effective_tier(body: str | None, labels: list[str]) -> str | None:
    """The TIER that counts for G-VAR-2.

    A `grain-requalified:<TIER>` label (if present) OVERRIDES the declared
    `Grain:` tag, in both directions -- up (LIGHT->MED spares the budget) and
    down (DEEP->LIGHT consumes it). Returns the declared tier when no
    requalification label is present, or None when neither is readable.
    """
    for lab in labels:
        m = _REQUAL_LABEL_RE.search(lab)
        if m:
            return m.group(1).upper()
    g = parse_grain(body or "")
    return g["tier"] if g else None


# --- cap logic -------------------------------------------------------------

# G-VAR-2 is a RATIO, not an absolute cap (2026-07-31, user sign-off).
#
# The old `1 LIGHT/lane/day` scored a 1-PR lane and a 19-merge/13-DEEP lane
# identically -- the second is the OPPOSITE of monoculture and was sanctioned
# the same. A cap blind to throughput does not measure monoculture, it caps
# throughput. Worse, it MANUFACTURES the duplicate work it claims to save:
# #8961 (the strip->update ordering doc) sat held for a day; during that hold
# the doc never reached `main`, and two other sessions rewrote it (#8983,
# #8996, closed as duplicates) -- ~98 lines written three times.
#
# Budget = max(1, lane_grains_merged_today // 3). A lane merging 1-3 grains
# keeps EXACTLY the old ceiling of one LIGHT (the small-lane case was never
# the problem); a lane merging 19 gets six. The floor is what makes this a
# strict relaxation: no lane is worse off than under the absolute cap.
#
# Anti-blanchiment corollary (#10290, 2026-08-10): the 1-LIGHT/lane/day cap
# that the ratio replaced manufactured duplicate work. The same shape of
# blindness would attach to any "anti-blanchiment de genre" organ that flags
# by file-class signature (e.g. "this PR is .ipynb-only + zero code modif +
# declared MED/notebook-*") without measuring throughput-adjusted signal.
# The 7-day census (Aug 3-10, see docs/reference/variation-genre-census-
# 2026-08-10.md) measured markdown-only `.ipynb` PRs at 1.51 % of the merge
# universe (15/996) -- all 5 heuristically-flagged drift candidates were
# spot-checked as legitimate MED-declared GFM-table or cost-metadata fixes.
# An organ that flips the SAME ratio cap into a per-file-class signal would
# have flagged genuine work for zero genuine blanchiment: same blind-spot,
# inverted direction. Hence the organ was retired; the census remains the
# deliverable so the question can be re-asked if the proportion rises.
LIGHT_RATIO_DIVISOR = 3


def light_budget(lane_grain_count: int) -> int:
    """LIGHT allowance for a lane that merged `lane_grain_count` grains today.

    `max(1, n // 3)`: floor of 1 so a low-output lane keeps the old ceiling,
    then one extra LIGHT per full slice of 3 grains.
    """
    return max(1, lane_grain_count // LIGHT_RATIO_DIVISOR)


def _lane_of(pr: dict) -> str | None:
    """Declared lane of a PR, or None when untagged.

    The lane is STRUCTURAL (the worker's workspace) and is never re-qualified:
    it always comes from the body, even when a `grain-requalified:` label
    overrides the tier. An untagged PR has no lane, so it cannot be attributed
    -- it counts neither as a LIGHT nor in any lane's denominator.
    """
    g = parse_grain(pr.get("body", "") or "")
    return g["lane"] if g else None


def unattributed(merged_prs: list[dict]) -> list[dict]:
    """PRs the organ could NOT attribute to any lane (no readable `Grain:` tag).

    These are invisible to every count above: absent from each lane's
    numerator AND denominator. That is the right arithmetic -- guessing a lane
    would be worse -- but it must never be reported as a clean day. An audit
    that says `cap-reached: 0` over a set where most PRs landed here has
    measured nothing; the summary prints this count so the two cannot be
    confused (#9465).
    """
    return [pr for pr in merged_prs if _lane_of(pr) is None]


def prev_lane_mismatches(merged_prs: list[dict]) -> list[dict]:
    """Witness (#13383): PRs whose `prev:` cites a PR of a DIFFERENT lane.

    `prev:` documents "le grain precedent DE LA LANE" (variation-protocol §1),
    so the cited PR must carry the SAME lane by construction. When it does
    not, exactly one of the two tags is mis-attributed -- and the gate cannot
    see it: #10045 blocks a lane that is ABSENT, never one that is WRONG.
    That hole is what #13383 measured (8 PRs whose `lane` was the tagger's,
    not the producer's); case #13350 is the mechanically visible instance --
    it chained `prev:` onto #13349, a PR of po-2027.

    Deliberately NOT a guess. Three silences, each because the alternative
    would be to invent an attribution:

      * the PR itself carries no readable lane -> `unattributed()` reports it;
      * the cited PR is OUTSIDE the loaded set (another day, another page)
        -- its lane is unknown here, and unknown is not mismatched;
      * the cited PR carries no lane of its own.

    KNOWN BLIND SPOT -- it sees the BOUNDARY of a mis-tagged run, not its
    interior. When several consecutive PRs carry the same wrong lane AND chain
    `prev:` onto each other, the pairs agree and the witness stays silent;
    only the pair that crosses back into a correctly-tagged PR shows. Measured
    on the #13383 set itself (2026-09-02, real GitHub bodies): #13371 -> #13369
    and #13373 -> #13371 are both invisible, because the correction moved both
    ends together. So a null result bounds the DAMAGE, it never proves the tags
    are right; `unattributed()` and a human reading of the run remain the other
    two organs.

    Pure and offline: it reads only the bodies already loaded, so it adds no
    `gh` call and cannot spend quota -- the organ never touches the network
    (`_load` reads the JSON the workflow wrote).

    Measured when introduced (2026-09-02): silent over 80 consecutive merged
    PRs (#14075..#14342, 79 lane-tagged) -- it is not a noise generator; and it
    finds 2 live residuals in the #13383 window that the manual pass left
    behind, #13350 (po-2026:CoursIA -> prev #13349 of po-2027:CoursIA-2) and
    #13369 (po-2026:CoursIA -> prev #13370 of ai-01:CoursIA).

    Returns one entry per mismatch: `{number, lane, prev_number, prev_lane}`.
    """
    by_number = {
        pr["number"]: pr
        for pr in merged_prs
        if isinstance(pr.get("number"), int)
    }

    out: list[dict] = []
    for pr in merged_prs:
        lane = _lane_of(pr)
        if lane is None:
            continue
        m = _PREV_CLAUSE_RE.search(pr.get("body", "") or "")
        if not m:
            continue
        prev_number = int(m.group(1))
        if prev_number == pr.get("number"):
            # A tag citing itself is a typo, not an adjacency claim between
            # two lanes -- nothing to compare, and flagging it here would
            # report a lane mismatch that does not exist.
            continue
        prev = by_number.get(prev_number)
        if prev is None:
            continue
        prev_lane = _lane_of(prev)
        if prev_lane is None or prev_lane == lane:
            continue
        out.append({
            "number": pr.get("number"),
            "lane": lane,
            "prev_number": prev_number,
            "prev_lane": prev_lane,
        })
    return out


def lane_grains(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """Every merged PR attributed to `target_lane`, ANY tier.

    This is the ratio's denominator: DEEP and MED grains are what EARN the
    LIGHT budget, so they must be counted, not just the LIGHTs.
    """
    return [pr for pr in merged_prs if _lane_of(pr) == target_lane]


def lane_lights(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """Merged PRs of `target_lane` whose EFFECTIVE tier is LIGHT (#8970).

    A declared LIGHT re-qualified up to MED does NOT spend the budget; a
    declared DEEP re-qualified down to LIGHT DOES.
    """
    out = []
    for pr in merged_prs:
        if _lane_of(pr) != target_lane:
            continue
        if effective_tier(pr.get("body", ""), label_names(pr)) != "LIGHT":
            continue
        out.append(pr)
    return out


def light_cap_status(merged_prs: list[dict], target_lane: str) -> dict:
    """Given the day's ALREADY-MERGED PRs, would a NEW LIGHT of `target_lane`
    exceed its budget?

    CI semantics: the current PR is OPEN (not yet merged), so it is NOT in
    `merged_prs`. It is nonetheless counted in the denominator (`+ 1`): the
    candidate is itself a grain of the day. Counting it is deliberately
    conservative early in the day -- it stops a lane front-loading LIGHTs at
    02:00 against a throughput it has not produced yet.

    Returns {cap_reached, budget, spent, lane_grains, consumed_by} where
    consumed_by is the earliest merged LIGHT of the lane (kept for the
    workflow's message), or None.
    """
    grains = lane_grains(merged_prs, target_lane)
    lights = lane_lights(merged_prs, target_lane)
    budget = light_budget(len(grains) + 1)  # +1 = the open candidate
    lights.sort(key=lambda p: p.get("mergedAt", ""))
    reached = len(lights) >= budget
    first = lights[0] if lights else None
    return {
        "cap_reached": reached,
        "budget": budget,
        "spent": len(lights),
        "lane_grains": len(grains) + 1,
        "consumed_by": (
            {"number": first.get("number"), "mergedAt": first.get("mergedAt")}
            if reached and first else None
        ),
    }


def replay(merged_prs: list[dict]) -> list[dict]:
    """For every LIGHT PR in the set, decide cap_reached against the FULL set.

    The day is over here (audit path), so each lane's denominator is KNOWN:
    its budget is `max(1, lane_grains // 3)` over the whole set. The k-th LIGHT
    of a lane (chronological, 1-based) is cap-reached iff `k > budget`. Under a
    budget of 1 this reduces exactly to the old rule -- the first LIGHT of each
    lane is never flagged.

    Returns the list sorted by mergedAt (chronological replay).
    """
    # denominator per lane: ALL attributed grains, any tier (they earn budget)
    grains_by_lane: dict[str, int] = {}
    for pr in merged_prs:
        lane = _lane_of(pr)
        if lane:
            grains_by_lane[lane] = grains_by_lane.get(lane, 0) + 1

    lights = []
    for pr in merged_prs:
        lane = _lane_of(pr)
        if not lane:
            continue
        if effective_tier(pr.get("body", ""), label_names(pr)) != "LIGHT":
            continue
        lights.append({**pr, "_tier": "LIGHT", "_lane": lane})
    lights.sort(key=lambda p: p.get("mergedAt", ""))

    # one pass: per lane, the k-th LIGHT spends the k-th unit of budget
    spent: dict[str, list[int]] = {}
    out = []
    for pr in lights:
        lane = pr["_lane"]
        budget = light_budget(grains_by_lane.get(lane, 0))
        prior = spent.setdefault(lane, [])
        cap = len(prior) >= budget
        out.append({
            "number": pr.get("number"),
            "lane": lane,
            "mergedAt": pr.get("mergedAt"),
            "cap_reached": cap,
            "budget": budget,
            "lane_grains": grains_by_lane.get(lane, 0),
            # the LIGHT that spent the last budget unit, for the message
            "consumed_by": prior[-1] if cap and prior else None,
        })
        if not cap:
            prior.append(pr.get("number"))
    return out


# --- genre-based cap (G-VAR-2/3 by GENRE, #10020) ---------------------------
#
# The tier is an AUTO-DECLARATION (gameable without intent to game): a lane
# that never declares `LIGHT` is never capped, whatever the substance of the
# merges. Measured firsthand on the 2026-08-08 UTC day set (issue #10020,
# §Le defaut, mesure): po-2025:CoursIA-2 merged 16 grains, declared 0 LIGHT,
# 8 of which were GENRE-LIGHT (5 readme + 2 docs + 1 guard via alias). Five
# readme consecutive, all declared MED -- the G-VAR-3 ban "pas 2 meme genre
# LIGHT consecutif" was violated FOUR times without any gate turning red.
#
# The GENRE is harder to deviate than the TIER:
#
#   * the enumeration is CLOSED (#9485 §1: lean, qc, training, genai,
#     notebook-python, notebook-dotnet, docs, guard, refactor, ledger, readme,
#     test, tooling, research-code) and an ALIAS TABLE normalises the
#     observed variants (docs-translation -> docs, lean-ci -> guard,
#     test-coverage -> test, data -> ledger, <famille>-<genre> -> its HEAD);
#   * the genre is CORROBORATED by the diff paths -- a grain whose diff is
#     only `*.md` files (outside the durable `docs/**` background of a repo)
#     is readme/docs regardless of the declared genre.
#
# This module computes the parallel tally and emits FOUR advisory signals:
#
#   1. TIER-INFLATION         -- declared LIGHT count vs effective LIGHT-genre
#                                count diverge on a lane-day (the declaration
#                                and the substance disagree).
#   2. GENRE-RUN              -- >= 2 consecutive grains of the same LIGHT
#                                genre for a lane, regardless of declared TIER
#                                (G-VAR-3 by GENRE, the ban the defect
#                                bypassed).
#   3. CAP-EXCEEDED-BY-GENRE  -- LIGHT-genre count exceeds the G-VAR-2 budget
#                                (the cap that was empty because the LIGHT
#                                counter looked at the wrong axis).
#   4. GENRE-MISMATCH         -- declared genre disagrees with the genre
#                                inferred from the diff paths (e.g. declared
#                                `tooling` but the diff is README-only).
#
# Each signal is ADVISORY (exit 0, surfacing in the label of the workflow);
# the G-VAR-2 budget's hard arithmetic is preserved -- a lane can still be
# budget-capped the old way, and these signals stack ON TOP without
# rewriting either rule. No wildcard exemption: every whitelist (lane, genre)
# would be an explicit named argument, the same cliquet as `allow-axioms`
# and `--allow-unbuilt`.
#
# See issue #10020 for the full motivation and acceptance; the per-issue
# reference case (`po-2025:CoursIA-2` 2026-08-08) is replayed as
# `test_replay_po2025_signals_genre_run` below.

# variation-protocol §1 alias table -- the same one the §1 rule uses for
# self-correction (the worker is not sanctioned for an alias; the alias
# folds to its head). `<famille>-<genre>` patterns (`cjk-ci`,
# `audit-tooling`) are REDUCED to their head via `_FAMILY_GENRE_RE`
# below, and then matched against the synonym map.
_GENRE_ALIASES = {
    "docs-translation": "docs",
    "translation": "docs",          # po-2025 emits "MED/translation" (observed)
    "lean-ci": "guard",
    "cjk-ci": "guard",              # alias family: cjk-*-ci -> guard
    "audit-tooling": "tooling",
    "test-coverage": "test",
    "data": "ledger",
    "slidev": "slides",              # outil -> type de travail (cf #11059)
    # #12158 -- measured good-faith synonyms that were falling through
    # silently (each one was an adjacency hole: an unknown word can never
    # equal the previous genre, so G-VAR-3 was unreachable by word choice).
    "scripts": "tooling",
    "infra": "tooling",
    # #15897 -- la forme LONGUE de `infra`, celle qu'un humain ecrit
    # spontanement. Les deux abregees (`infra`, `infra-docker`) etaient
    # couvertes, pas celle-ci : un genre hors-table traversant le pipeline
    # sans etre corrige (#15839 a merge en portant `infrastructure`, puis
    # #15842 a propage la lacune par `prev: DEEP/infrastructure #15839`).
    # La classe entiere est desormais tenue par
    # `test_genre_alias_variant_families` (toute variante declaree doit
    # canonicaliser vers la meme cible que ses soeurs).
    "infrastructure": "tooling",
    "csp": "research-code",
    # #13475 -- the two words the RULE TEXT itself names (variation-protocol
    # §1 lists `documentation -> docs` among the normalising synonyms) and
    # the measured LIGHT witness (`LIGHT/prose` on the po-2023:CoursIA-2 day
    # of 2026-08-29: declared LIGHT, canonicalised to an off-list word, so
    # it consumed NO light budget). Bare `notebook` is deliberately NOT
    # aliased: notebook-python/dotnet/lean all exist and guessing between
    # them would launder a mis-tag -- it stays GENRE-UNKNOWN.
    "documentation": "docs",
    "prose": "docs",
    # #13585 (reserve ai-01) -- `docs-lean` : both segments are valid genres,
    # so the mechanical single-deletion ladder below cannot decide (`lean`
    # would win at drop-index 0). The protocol prescribes the head
    # (« le composé se réduit toujours à sa tête » -- the work is docs ABOUT
    # lean), so the ambiguous two-genre composites stay table-driven.
    # `infra-docker` : the genre rides on the ALIASED head (`infra` ->
    # tooling) and the tail `docker` is opaque -- rescuing the head would
    # violate the tail-preservation guard of the ladder (the `genai-reexec`
    # laundering case, #12158), so this form is table-driven too.
    "docs-lean": "docs",
    "infra-docker": "tooling",
}

# Compoments `<famille>-<genre>` always reduce to the head genre (the family
# is already the path of the diff, not the type of work). The pattern matches
# a hyphen-separated tail; the head token at the head of the tail is returned.
_FAMILY_GENRE_RE = re.compile(r"^[A-Za-z0-9]+-([A-Za-z0-9_-]+)$")


def canonicalize_genre(genre: str | None) -> str | None:
    """Return the genre that counts for G-VAR-2/3, after alias normalisation.

    The input is the token from the body (`grain_tag.parse_grain_tag`), already
    lower-cased by the extractor. The output is:
      * the input itself when it IS in the canonical GENRES list -- the
        canonical list contains hyphenated forms on purpose
        (`notebook-python`, `notebook-dotnet`) which the compound rule
        below would otherwise decapitate to `python` / `dotnet`
        (a real bug caught by `test_lane_genre_tally_po2025_day`
        on 2026-08-08: the tally raised `KeyError: 'notebook-python'`).
      * the alias-map hit (e.g. `translation` -> `docs`)
      * the head of a `<famille>-<genre>` compound (e.g. `cjk-ci` -> `ci`
        then `ci` is not aliased so it stays `ci` -- `ci` is NOT in the
        enumeration, it falls to `None`? No: `ci` as a head is preserved
        verbatim. The map is exhaustive for the observed compound forms.)
      * the input itself if no rule matches.

    Returns `None` when the input is `None` or empty.
    """
    if not genre:
        return None
    g = genre.strip().lower()
    if not g:
        return None
    # Canonical genres (including the hyphenated forms) are preserved verbatim.
    # Without this guard, `notebook-python` would fall to `python` under the
    # compound rule below, which is NOT in the canonical enumeration and
    # therefore not in `by_genre` keys.
    if g in GENRES:
        return g
    if g in _GENRE_ALIASES:
        return _GENRE_ALIASES[g]
    # Composite reduction (#13585 reserve ai-01, demande 1) : avant de
    # conclure GENRE-UNKNOWN, tenter la suppression d'UN segment --
    # n'importe lequel SAUF LE DERNIER (la queue est le candidat-genre,
    # #12158 : la sauver en la sacrifiant laverait un mis-tag), de gauche
    # a droite -- et accepter le premier candidat qui atterrit dans
    # l'enumeration fermee, directement ou via la table d'alias. Cela
    # reduit sans ambiguite les formes composees mesurees :
    #   `research-notebook-python` -> `notebook-python`  (prefixe famille)
    #   `notebook-genai-python`    -> `notebook-python`  (famille au milieu)
    #   `pedagogy-prose`           -> `prose` -> alias -> `docs`
    #   `lean-tooling`             -> `tooling` (drop-index 0 ; meme reponse
    #                                  que le rsplit historique ci-dessous)
    # Une suppression qui produit un autre mot hors-table est SAUTEE (jamais
    # devinee) : `genai-reexec` reste GENRE-UNKNOWN (queue `reexec`
    # irrecuperable, decision explicite #12158), `notebook-junk` aussi.
    if "-" in g:
        segs = g.split("-")
        for i in range(len(segs) - 1):
            cand = "-".join(segs[:i] + segs[i + 1:])
            if not cand:
                continue
            if cand in GENRES:
                return cand
            if cand in _GENRE_ALIASES and _GENRE_ALIASES[cand] in GENRES:
                return _GENRE_ALIASES[cand]
        # Compound form `<famille>-<genre>` -> head. The head is the LAST
        # hyphen-separated segment, NOT the first -- `lean-ci` is family=`lean`,
        # genre=`ci`; `cjk-ci` is family=`cjk`, genre=`ci`; `audit-tooling` is
        # family=`audit`, genre=`tooling`. The head is `ci` or `tooling`, and
        # the alias map handles those.
        head = g.rsplit("-", 1)[-1]
        if head in _GENRE_ALIASES:
            return _GENRE_ALIASES[head]
        return head
    return g


# LIGHT-genre set -- the genres G-VAR-3 bans consecutively AND G-VAR-2's
# budget counts against. Sourced from variation-protocol.md §1 / §3: a genre
# in this set is one where "pourrais-je en generer une douzaine en scannant
# l'instance suivante" lands on YES (the litmus that separates LIGHT from
# MED/DEEP). The compound of "the lockout genres" + "the budget genres" is
# intentional -- a genre banned from adjacency is, by the same litmus, a
# genre that counts against the budget.
LIGHT_GENRES = frozenset({"docs", "readme", "guard", "ledger", "test"})

# #13475 -- the sentinel an UNRESOLVED genre is accounted under. The GENRES
# enumeration is closed BY INTENTION (variation-protocol §1: the closure is
# what protects G-VAR-3 from being unreachable by word choice), so a genre
# that canonicalises outside the enumeration is a mis-tag, never a genre the
# caps should ignore. It is counted LIGHT (fail-CLOSED: the cap tightens on
# what the organ cannot read, it does not relax) and grouped under this key
# so two different unknown words still form one visible GENRE-UNKNOWN run
# instead of two invisible ones.
GENRE_UNKNOWN_KEY = "(genre-unknown)"


def genre_counts_light(genre: str | None, tier: str | None = None) -> bool:
    """G-VAR-2/3 LIGHT accounting for a genre token, fail-CLOSED (#13475).

    True when the canonical form lands in `LIGHT_GENRES` OR when it does
    not resolve into the closed `GENRES` enumeration at all. Before #13475
    an off-list word returned verbatim from `canonicalize_genre`, escaped
    the `LIGHT_GENRES` membership test AND stayed in the denominator --
    exactly backwards: a LIGHT-declared grain with an unknown genre word
    consumed NO light budget. A mis-tag that counts LIGHT is a false
    positive the worker contests by re-tagging; a silence that relaxes
    the cap proves nothing. `None` (no genre readable) is `False` -- the
    record does not exist upstream, untagged PRs are dropped before this.

    #13585 (reserve ai-01, demande 2) : the fail-CLOSED branch is now
    TIER-AWARE. An unresolved genre carried by a grain whose DECLARED tier
    is MED or DEEP no longer consumes the LIGHT budget nor forms a run --
    the tier is a separately-readable axis and a mis-chosen genre word
    must not requalify deep work as a throwaway grain. The signal stays
    (the `unknown_genres` ledger names the word and the retag is asked);
    only the budget and the run accounting are spared.
    """
    if not genre:
        return False
    c = canonicalize_genre(genre)
    if c is None:
        return False
    if c in GENRES:
        return c in LIGHT_GENRES
    return tier not in ("MED", "DEEP")


def genre_resolves(genre: str | None) -> bool:
    """True when `canonicalize_genre` lands inside the closed enumeration."""
    c = canonicalize_genre(genre)
    return c is not None and c in GENRES


def effective_genre(body: str | None, labels: list[str]) -> str | None:
    """The CANONICAL genre for G-VAR-2/3.

    The declared genre (read by `grain_tag.parse_grain_tag`) folded through
    `canonicalize_genre`. Labels are accepted for symmetry with
    `effective_tier` but do NOT currently override the genre (the
    `grain-requalified:<TIER>` label is tier-only; the genre is the worker's
    substance claim, not a coordinator re-qualification field). Returns
    `None` when no genre can be read from the body.
    """
    g = parse_grain_tag(body or "")
    if g is None:
        return None
    return canonicalize_genre(g["genre"])


def _candidate_record(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """For each merged PR, return the per-lane per-grain record.

    Each record is a dict with {number, lane, tier, genre, canonical_genre,
    genre_resolved, is_light_genre, vein_key, mergedAt} -- the flat shape the
    signals iterate over. `is_light_genre` is the fail-CLOSED predicate of
    #13475: an unresolved genre counts LIGHT. PRs without a readable Grain
    tag are dropped (unattributed, never counted, same policy as
    `lane_grains`).
    """
    out = []
    for pr in merged_prs:
        body = pr.get("body", "") or ""
        labels = label_names(pr)
        g = parse_grain_tag(body)
        if g is None or not g["lane"]:
            continue
        if g["lane"] != target_lane:
            continue
        tier = effective_tier(body, labels)
        out.append({
            "number": pr.get("number"),
            "lane": g["lane"],
            "tier": tier,
            "genre": g["genre"],
            "canonical_genre": canonicalize_genre(g["genre"]),
            "genre_resolved": genre_resolves(g["genre"]),
            "is_light_genre": genre_counts_light(g["genre"], tier),
            "vein_key": extract_vein_key(pr),
            "mergedAt": pr.get("mergedAt") or "",
        })
    out.sort(key=lambda r: r["mergedAt"])
    return out


def lane_genre_tally(merged_prs: list[dict], target_lane: str) -> dict:
    """The day-tally that G-VAR-2/3 by GENRE needs.

    Returns a dict with:
      * `lane_grains` -- same denominator as `lane_grains()` (every grain
        of the lane, any tier -- DEEP and MED earn the budget).
      * `light_declared` -- grains whose EFFECTIVE tier is LIGHT (the
        existing G-VAR-2 numerator, unchanged).
      * `light_genre` -- grains whose CANONICAL genre is in `LIGHT_GENRES`
        (the new numerator, regardless of declared tier). A declared
        LIGHT/refactor that aliases to nothing in the LIGHT set does NOT
        contribute; a declared MED/readme DOES contribute. Since #13475 an
        UNRESOLVED genre also contributes (fail-CLOSED -- see
        `genre_counts_light`).
      * `by_genre` -- dict {canonical_genre: count} over the lane's
        tagged grains, sorted by descending count (the histogram that
        surfaces the GENRE-RUN at a glance). Unresolved genres are
        excluded from this histogram and reported by `unknown_genres`
        instead, so off-list words do not spray verbatim keys.
      * `genre_unknown` -- count of grains whose genre does not resolve
        into the closed enumeration (#13475: the distinct GENRE-UNKNOWN
        signal -- "I could not read it" must never read as "not LIGHT").
      * `unknown_genres` -- dict {verbatim_word: count} of the unresolved
        genres, so the signal names the words to alias or fix.
      * `cap` -- the G-VAR-2 budget = `max(1, lane_grains // 3)`,
        identical to the existing organ's budget. The genre-cap and the
        tier-cap share the budget: same ratio, two numerators.

    Untagged PRs are EXCLUDED (matching `lane_grains`); a day whose lane
    has only untagged PRs returns `lane_grains == 0` and `cap == 1`,
    matching the existing floor.
    """
    recs = _candidate_record(merged_prs, target_lane)
    light_declared = sum(1 for r in recs if r["tier"] == "LIGHT")
    light_genre = sum(1 for r in recs if r["is_light_genre"])
    by_genre: dict[str, int] = {}
    unknown_genres: dict[str, int] = {}
    for r in recs:
        cg = r["canonical_genre"]
        if cg is None:
            continue
        if r["genre_resolved"]:
            by_genre[cg] = by_genre.get(cg, 0) + 1
        else:
            unknown_genres[cg] = unknown_genres.get(cg, 0) + 1
    return {
        "lane_grains": len(recs),
        "light_declared": light_declared,
        "light_genre": light_genre,
        "cap": light_budget(len(recs)),
        "by_genre": dict(sorted(by_genre.items(), key=lambda kv: (-kv[1], kv[0]))),
        "genre_unknown": sum(unknown_genres.values()),
        "unknown_genres": dict(sorted(unknown_genres.items(), key=lambda kv: (-kv[1], kv[0]))),
    }


def genre_runs(merged_prs: list[dict], target_lane: str) -> list[dict]:
    """Runs of consecutive grains of the SAME LIGHT-genre for `target_lane`.

    A run is a maximal sequence of chronologically-adjacent grains (no
    break by a different genre) whose canonical genre is in `LIGHT_GENRES`.
    Returns a list of `{genre, count, numbers, members}` dicts, one per
    run (`members`: `[{number, tier}]`, the per-grain detail the #14357
    exception evaluates pairs over -- additive, the historical keys keep
    their shape).

    The unit is a run of `count >= 1`. G-VAR-3 by GENRE bans runs of
    `count >= 2`: the organ reports each run that crosses the threshold,
    `run_exception_status` decides whether the mechanical exception
    (#14357) lifts it, the merger step decides whether to HOLD. An
    isolated `readme` (count 1) is NOT a run -- it is a single grain of
    a banned genre, the budget catches that, not the adjacency rule.

    The function is pure (the order is `mergedAt` ascending, the same as
    `_candidate_record`); it does not consult the declared tier HERE --
    the #10020 "regardless of declared tier" detection stays whole (a
    MED/readme adjacent to a MED/readme still forms a run). What changed
    with #14357 is the VERDICT layer, not the detection layer: the
    second grain's tier is now an input of the exception
    (`run_exception_status`), not of the run detection.

    Since #13475 an unresolved genre counts LIGHT and groups under the
    `GENRE_UNKNOWN_KEY` sentinel, so two consecutive mis-tags with
    DIFFERENT words (`layout` then `ict`) still form one visible run --
    before, each sprayed its own verbatim key and neither run reached
    the count >= 2 threshold.
    """
    recs = _candidate_record(merged_prs, target_lane)
    runs: list[dict] = []
    current: dict | None = None
    for r in recs:
        if not r["is_light_genre"]:
            # Non-LIGHT-genre grain breaks the run; the current LIGHT-genre
            # streak (if any) closes and starts fresh on the next LIGHT-genre.
            current = None
            continue
        cg = r["canonical_genre"] if r["genre_resolved"] else GENRE_UNKNOWN_KEY
        if current is not None and current["genre"] == cg:
            current["count"] += 1
            current["numbers"].append(r["number"])
            current["members"].append({"number": r["number"], "tier": r["tier"]})
        else:
            current = {
                "genre": cg,
                "count": 1,
                "numbers": [r["number"]],
                "members": [{"number": r["number"], "tier": r["tier"]}],
            }
            runs.append(current)
    return runs


def _pr_file_paths(pr: dict) -> set[str] | None:
    """Diff paths of one merged-PR record, as a set -- None when unreadable.

    Reads the `files` key the producer embeds (`gh pr list --json
    ...,files` since #14357): a list of `{path, ...}` dicts (the gh shape)
    or of plain path strings (hand-built replay fixtures). A record
    WITHOUT the key is UNKNOWN, not empty -- the caller must never read
    "files unreadable" as "no files shared": the #14357 exception is
    fail-CLOSED exactly there.
    """
    files = pr.get("files")
    if files is None:
        return None
    out: set[str] = set()
    for f in files:
        if isinstance(f, dict):
            p = f.get("path")
            if p:
                out.add(p)
        elif isinstance(f, str) and f:
            out.add(f)
    return out


def collect_files_by_pr(
    merged_prs: list[dict],
    numbers: set[int],
    fetch_missing: bool = True,
) -> dict[int, set[str]]:
    """Files-by-PR map for `numbers`, bounded to the run members (#14357).

    Embedded `files` first (the producer includes them since #14357);
    PRs of `numbers` whose record carries none are lazily fetched via
    `gh pr view <n> --json files` when `fetch_missing` -- ONE call per
    PR, only ever invoked for the members of a count >= 2 run (a
    handful), never for the whole day set. A fetch that fails (no gh, no
    network, timeout) leaves the PR ABSENT from the map: unreadable !=
    exempt, the fail-CLOSED posture of #13475 applied to the exception.
    """
    out: dict[int, set[str]] = {}
    missing: list[int] = []
    for pr in merged_prs:
        n = pr.get("number")
        if n not in numbers:
            continue
        paths = _pr_file_paths(pr)
        if paths is None:
            missing.append(n)
        else:
            out[n] = paths
    if fetch_missing:
        for n in missing:
            try:
                res = subprocess.run(
                    ["gh", "pr", "view", str(n), "--json", "files", "--jq",
                     "[.files[].path]"],
                    capture_output=True, text=True, timeout=20,
                    encoding="utf-8", errors="replace",
                )
                paths = set(json.loads(res.stdout)) if res.returncode == 0 else None
            except (OSError, subprocess.TimeoutExpired, json.JSONDecodeError):
                paths = None
            if paths is not None:
                out[n] = paths
    return out


def run_exception_status(
    run: dict,
    files_by_pr: dict[int, set[str]] | None,
) -> dict | None:
    """The #14357 mechanical G-VAR-3 exception for ONE run of `count >= 2`.

    An adjacent pair (i, i+1) QUALIFIES iff (i) member i+1's tier is MED
    or DEEP, and (ii) files(i) INTERSECTION files(i+1) is empty -- the
    two grains touch disjoint parts of the tree. The run is exempt
    (`all_qualify`) iff EVERY adjacent pair qualifies; a run of 2 has
    exactly one pair.

    Fail-Closed (#13475 posture): a member whose files are unknown (not
    in `files_by_pr`, or `files_by_pr` is None) makes each of its pairs
    NOT qualify -- "I could not read the diff" is never "the diffs are
    disjoint". Same for a member with an unreadable tier (None): the
    exception needs a POSITIVE MED/DEEP read, not an absence of LIGHT.

    Returns `{"pairs": [{prev, next, second_tier, files_overlap,
    files_known, qualifies}], "all_qualify": bool}` or None when
    `count < 2` (nothing to exempt).
    """
    members = run.get("members") or []
    if run.get("count", 0) < 2 or len(members) < 2:
        return None
    pairs = []
    for prev, nxt in zip(members, members[1:]):
        second_tier = nxt.get("tier")
        fp = (files_by_pr or {}).get(prev["number"])
        fn = (files_by_pr or {}).get(nxt["number"])
        files_known = fp is not None and fn is not None
        files_overlap = sorted(fp & fn) if files_known else None
        qualifies = (
            second_tier in ("MED", "DEEP")
            and files_known
            and not files_overlap
        )
        pairs.append({
            "prev": prev["number"],
            "next": nxt["number"],
            "second_tier": second_tier,
            "files_overlap": files_overlap,
            "files_known": files_known,
            "qualifies": qualifies,
        })
    return {"pairs": pairs, "all_qualify": all(p["qualifies"] for p in pairs)}


# Veine runs (#11343): a "veine" is a (lane, cited_issue#) pair. Unlike
# genre, the adjacency is LANE-DAY-AGGREGATE, not chronological: any N
# grains of the same lane citing the same issue, on the same day, and the
# runner-up survives the declared-tier arbitration (the rotation/cross-
# genre argument that validated #11436). The threshold is NOT a
# declared value but a checkable one: `vein_cap=2` trips the first time
# 2 distinct PRs of the lane cite the same issue. A PR body that links
# 2 umbrella issues contributes to BOTH veins. A PR without a readable
# citation is not part of any vein (it is its own, unnamed, harmless).
def vein_runs(
    merged_prs: list[dict],
    target_lane: str,
    vein_cap: int = 2,
) -> list[dict]:
    """Veins (lane, issue#) with count >= `vein_cap` for `target_lane`.

    Returns a list of `{vein_key, count, numbers}` dicts, one per vein
    that crosses the threshold. `vein_key` is the issue# (int) the lane
    cited; `numbers` are the PRs that contributed. PRs with no readable
    citation (`vein_key is None`) are skipped (they are not in any vein).
    Order of the returned list is descending count then ascending vein_key.
    """
    recs = _candidate_record(merged_prs, target_lane)
    bucket: dict[int, list[int]] = {}
    for r in recs:
        vk = r.get("vein_key")
        if vk is None:
            continue
        bucket.setdefault(vk, []).append(r["number"])
    out: list[dict] = []
    for vk, nums in bucket.items():
        if len(nums) >= vein_cap:
            out.append({"vein_key": vk, "count": len(nums), "numbers": nums})
    out.sort(key=lambda x: (-x["count"], x["vein_key"]))
    return out


# Chaining outside the belt (#21067 correctif 2, 2026-10-29). The vein axis
# counts how many PRs of a lane cite the same issue; this axis counts how
# many of those are chained onto EACH OTHER through `prev:`. The two measure
# different defects: a vein can be fed by unrelated grains (the lane draws
# the same EPIC twice in a day, belt or not), whereas a chain is the lane
# walking from one grain to the next INSIDE the same EPIC -- `prev:` cites
# the previous grain and no draw from the belt happened in between. That
# walk is what #21067 measured: #16334 absorbed 43 markers from 8 lanes,
# and 7 of its notebooks 10..18 came from a chain, not from a draw.
_PREV_CHAIN_CAP = 2


def prev_chain_runs(
    merged_prs: list[dict],
    target_lane: str,
    chain_cap: int = _PREV_CHAIN_CAP,
    candidate: dict | None = None,
) -> list[dict]:
    """Chains of `>= chain_cap` consecutive `prev:` links on the SAME issue.

    A LINK is a pair (a, b) of merged PRs of `target_lane` where `b`'s
    `prev:` cites `a` AND the two cite the same issue (`extract_vein_key`).
    `chain_cap=2` therefore means "three grains in a row on the same EPIC",
    which is the walk #21067 §Correctif 2 asks the organ to surface.

    `candidate` (`{"number": N, "body": "..."}`) is the OPEN PR being
    assessed -- the "nouveau grain" of the correctif, which is by
    construction NOT in the merged set. When supplied it is appended as the
    last link, so the signal fires on the PR that EXTENDS the chain rather
    than one day later on the next merged grain. A candidate whose `Grain:`
    tag declares another lane is ignored (this organ audits one lane).

    Silences, each because the alternative would invent an attribution:

      * `b` carries no readable `prev:` -- that is a fresh draw, the very
        gesture the correctif wants, so it BREAKS the chain and is clean;
      * the cited PR is outside the loaded set (another day, another page):
        its issue citation is unknown here, and unknown is not chained;
      * either side has no readable issue citation (`vein_key is None`);
      * the two cite DIFFERENT issues -- a rotation between EPICs, which is
        legitimate variety, not a chain;
      * the cited PR carries a different lane (that is `prev_lane_mismatches`,
        #13383, a separate defect).

    A chain is broken by any of the above: the walk restarts at the next
    link, so a run of `n` consecutive links reports `count = n + 1` PRs
    (the first PR of a chain is cited by the second, never by itself).

    Returns one entry per chain: `{vein_key, count, numbers,
    includes_candidate}`, ordered by descending count then ascending
    vein_key (same convention as `vein_runs`). Pure and offline: it reads
    only the bodies already loaded, so it adds no `gh` call and cannot
    spend quota.
    """
    records = _candidate_record(merged_prs, target_lane)
    candidate_number = None
    if candidate is not None:
        cand_number = candidate.get("number", -1)
        cand_body = candidate.get("body", "") or ""
        cand_tag = parse_grain_tag(cand_body)
        if cand_tag is not None and cand_tag.get("lane") == target_lane:
            candidate_number = cand_number
            records.append({
                "number": cand_number,
                "lane": target_lane,
                "tier": None,
                "genre": cand_tag.get("genre"),
                "canonical_genre": canonicalize_genre(cand_tag.get("genre")),
                "genre_resolved": genre_resolves(cand_tag.get("genre")),
                "is_light_genre": False,
                "vein_key": extract_vein_key(
                    {"number": cand_number, "body": cand_body}),
                # Sorts after every ISO timestamp: the open candidate is the
                # last link of the walk by construction.
                "mergedAt": "~",
            })
    by_number = {r["number"]: r for r in records if isinstance(r["number"], int)}
    body_by_number = {
        pr["number"]: pr.get("body", "") or ""
        for pr in merged_prs
        if isinstance(pr.get("number"), int)
    }
    if candidate_number is not None:
        body_by_number[candidate_number] = candidate.get("body", "") or ""

    chains: list[dict] = []
    current_key: int | None = None
    current_numbers: list[int] = []
    links = 0

    def _close() -> None:
        nonlocal current_key, current_numbers, links
        if current_key is not None and links >= chain_cap:
            chains.append({
                "vein_key": current_key,
                "count": links + 1,
                "numbers": list(current_numbers),
                "includes_candidate": (
                    candidate_number is not None
                    and candidate_number in current_numbers
                ),
            })
        current_key, current_numbers, links = None, [], 0

    for record in records:
        number = record["number"]
        match = _PREV_CLAUSE_RE.search(body_by_number.get(number, ""))
        if not match:
            _close()
            continue
        prev_number = int(match.group(1))
        prev = by_number.get(prev_number)
        key = record["vein_key"]
        linked = (
            prev is not None
            and prev_number != number
            and key is not None
            and prev["vein_key"] == key
        )
        if not linked:
            _close()
            continue
        if current_key == key:
            links += 1
            current_numbers.append(number)
        else:
            _close()
            current_key = key
            current_numbers = [prev_number, number]
            links = 1
    _close()
    chains.sort(key=lambda c: (-c["count"], c["vein_key"]))
    return chains


# Picker-call helper (#11343 tranche 2, amendement ai-01 2026-08-16T22:53Z) :
# when VEINE-RUN trips, the cap is no longer advisory. The lane must
# DRAW the next grain from `pick_idle_grain.py`, the same posture as
# `queue vide` -- the picker knows the 300-deep pool, the 30-issue gh
# truncation, and does not bias by family. The function returns the
# shell command string to run, or None when no vein is over the cap.
# `vein` is one entry of `vein_runs()`: `{vein_key, count, numbers}`.
def picker_command_for_vein(
    vein: dict,
    lane: str,
    vein_cap: int = 2,
) -> str | None:
    """Return the `pick_idle_grain.py` shell command for a tripped vein.

    The command shape is fixed by the picker CLI (`--lane` mandatory,
    `--prev-genre` optional but recommended after a vein -- the lane has
    just spent its budget on one genre of work and the picker should
    lean away from it). We pass `--prev-genre tooling` as the SAFE
    default: when the actual genre of the contributing PRs is
    unknown to this function (it usually is, the picker-call happens
    on the *next* grain, not the contributing ones), `tooling` is
    the lightest penalty in the picker's urn -- it does not block
    any genre, only de-prioritises tooling, which is what we want
    when a tooling-vein is what's tripping.

    Returns None when the vein is below the cap (defensive: callers
    should filter on `count >= vein_cap` first; the function refuses
    to print a picker command for a non-tripped vein).
    """
    if vein.get("count", 0) < vein_cap:
        return None
    return (
        f"python scripts/pick_idle_grain.py "
        f"--lane {shlex.quote(lane)} "
        f"--prev-genre tooling"
    )


def _genre_from_paths(files: list[str] | None) -> str | None:
    """Best-effort GENRE inferred from a PR's diff file paths.

    Issue #10020 §Corroboration, refined by #10102: the heuristic can only
    arbitrate the `docs`/`readme` axis, and ONLY for diffs that are 100%
    `*.md`. Implemented as:

      * paths absent or empty                    -> None (no signal)
      * any non-`*.md` path present              -> None (a code PR; the
        heuristic cannot distinguish `lean`/`notebook-python`/`qc`/...,
        so it abstains -- forcing `tooling` here would MISMATCH 12 of 14
        honest code declarations, #10102)
      * any `*.md` under `docs/ledgers/`         -> None (a ledger canonique
        md-only under docs/ would otherwise infer `docs` and MISMATCH
        every honest `ledger` declaration -- the ledger genus lives under
        the docs/ tree by design, the declared genre does the disambig;
        abstention mirrors the code-PR abstention above, #13965)
      * any `*.md` under `docs/` or `.claude/`   -> `docs` (prose/rule work)
      * all `*.md` named `README*`               -> `readme`
      * other `*.md`-only diffs                  -> None (cannot classify
        confidently, e.g. a lone series .md; abstain)

    The signal therefore fires ONLY in the case the heuristic can decide: a
    100%-`*.md` diff whose paths pin the genre to `docs` or `readme`,
    contrasted with a declared genre that disagrees. A code PR (any
    non-`*.md` file) sees NO GENRE-MISMATCH -- the previous `tooling`
    inference flagged every honest code declaration (#10102 measured 6 of 7
    open PRs). A missing `--files` is INACTIVE: a missing input is a missing
    signal, never a false positive.
    """
    if not files:
        return None
    # Normalise Windows backslashes to forward slashes for the prefix test.
    norm = [f.replace("\\", "/") for f in files]
    if not all(f.endswith(".md") for f in norm):
        # Any non-md file -> a code-change PR. The heuristic cannot
        # distinguish code genres (`lean`/`notebook-python`/`qc`/...), so it
        # abstains (None) rather than force a `tooling` inference that would
        # MISMATCH 12 of 14 honest code declarations (#10102).
        return None
    # md-only diff: classify the prose work.
    # Ledger canonique (#13965): un ledger md-only sous docs/ledgers/ ne
    # peut pas etre infere `docs` sans MISMATCHer toute declaration
    # `ledger` honnete. On s'abstient comme pour un PR code -- l'enonce
    # declare fait foi, l'heuristique ne peut pas trancher.
    if any(f.startswith("docs/ledgers/") for f in norm):
        return None
    if any(f.startswith("docs/") or f.startswith(".claude/") for f in norm):
        return "docs"
    if all(f.rsplit("/", 1)[-1].upper().startswith("README") for f in norm):
        return "readme"
    # md-only but neither docs/.claude/ nor all-README (e.g. a lone series
    # .md): the heuristic cannot confidently classify -> abstain.
    return None


def compute_signals(
    merged_prs: list[dict],
    target_lane: str,
    *,
    candidate_genre: str | None = None,
    candidate_files: list[str] | None = None,
    files_by_pr: dict[int, set[str]] | None = None,
    candidate_number: int | None = None,
    candidate_body: str | None = None,
) -> dict:
    """Compute the four advisory G-VAR-2/3-by-GENRE signals for `target_lane`.

    The tally is over the merged PRs (the day set); the candidate is the
    OPEN PR currently being assessed (NOT in the merged set, but counted
    in the denominator for G-VAR-2 status). For signal emission:

      * `TIER-INFLATION`         -- `tally["light_genre"] > tally["light_declared"] + 1`
                                    at the lane-day level. The +1 tolerance
                                    absorbs the open candidate without
                                    declaring every single-MED-then-LIGHT
                                    day as inflation.
      * `GENRE-RUN`              -- any run in `genre_runs()` of `count >= 2`
                                    NOT lifted by the #14357 mechanical
                                    exception (second grain MED/DEEP + zero
                                    shared files). Exempt runs leave
                                    `exempt_runs` (with per-pair detail) as
                                    the organ-computed override trace; the
                                    violations stay in `long_runs`.
      * `CAP-EXCEEDED-BY-GENRE`  -- `tally["light_genre"] > tally["cap"]`.
      * `GENRE-MISMATCH`         -- `candidate_genre is not None` AND
                                    `_genre_from_paths(candidate_files)` is
                                    not None AND the two disagree.
      * `GENRE-UNKNOWN`          -- `canonicalize_genre(candidate_genre)`
                                    returned a word outside the closed GENRES
                                    enumeration (#12158): an adjacency hole,
                                    surfaced for coordinator requalification.
      * `VEIN-RUN`               -- ANY vein in `vein_runs()` of `count >= 2`.
                                    The 5th axis (#11343): a (lane, issue#)
                                    pair cited by 2+ PRs of the lane on the
                                    same day. The vein is independent of the
                                    declared tier/genre (a CONTENT tranche
                                    on the same umbrella IS the vein -- the
                                    defect the axis catches). The list of
                                    veins is returned for the workflow to
                                    label, the same posture as `long_runs`.
      * `PREV-CHAIN-RUN`         -- ANY chain in `prev_chain_runs()` of
                                    `count >= 3` PRs (i.e. `chain_cap=2`
                                    consecutive `prev:` links on the SAME
                                    issue). The 6th axis (#21067 correctif 2):
                                    a VEIN says "the lane cited this EPIC
                                    twice today", a CHAIN says "the lane
                                    walked from grain to grain inside that
                                    EPIC without drawing from the belt". The
                                    chain is what the correctif sends back to
                                    the belt; the vein alone is compatible
                                    with two independent draws. Like
                                    VEIN-RUN, it is a LANE-DAY aggregate; the
                                    chains are returned for the workflow to
                                    comment and label.
      * `PREV-LANE-MISMATCH`     -- `prev_lane_mismatches()` found, among the
                                    merged set, a PR of `target_lane` whose
                                    `prev:` cites a PR carrying a DIFFERENT
                                    lane (#13383). `prev:` is the lane's own
                                    adjacency, so the two lanes must agree;
                                    when they do not, one of the two tags is
                                    mis-attributed. Complementary to #10045,
                                    which blocks an ABSENT lane and is blind
                                    to a WRONG one. Advisory: the organ says
                                    the pair is inconsistent, never which of
                                    the two to believe.

    Three of the four aggregate signals (TIER-INFLATION, GENRE-RUN,
    CAP-EXCEEDED-BY-GENRE) are LANE-DAY aggregates: they are True when the
    lane's merged set of the day trips the rule, regardless of whether the
    OPEN candidate contributes. GENRE-MISMATCH alone carries on the
    candidate (declared genre vs its own diff paths). VEIN-RUN is also a
    LANE-DAY aggregate -- a vein is a property of the merged set, the
    candidate contributes only by being the N-th PR that cites the issue.
    The function therefore also exposes `candidate_is_light_genre` so the
    workflow can avoid posing an aggregate label on a CONTENT candidate
    that does not contribute to the pattern it denounces (#10341).

    The function returns the tally, the list of runs, and the five signals
    ON the tally/candidate -- the workflow decides what to label. The
    G-VAR-2 organ (the original `light_cap_status`) is unchanged: a PR
    that is `cap_reached=False` for the TIER can still trip
    `CAP-EXCEEDED-BY-GENRE` here, and vice versa -- the two signals are
    independent axes of the same day arithmetic.

    `candidate_genre` defaults to `None` (no claim from the open PR's tag)
    which makes GENRE-MISMATCH inactive; `candidate_files` defaults to
    `None` which makes it inactive too. Pass both to opt in.

    `files_by_pr` (None by default) carries the diff paths per PR number
    that the #14357 exception evaluates intersections over. When None,
    the organ self-collects from the EMBEDDED `files` keys of the merged
    records -- no I/O: a day set whose producer included `files`
    (#14357 producer change) gets full exception evaluation, a legacy
    set without them gets none (fail-CLOSED: every count >= 2 run stays
    a violation, the pre-#14357 behaviour). CLI callers that want the
    `gh pr view` backfill pass an explicit `collect_files_by_pr(...,
    fetch_missing=True)` map.
    """
    tally = lane_genre_tally(merged_prs, target_lane)
    runs = genre_runs(merged_prs, target_lane)
    # #14357: partition the count >= 2 runs into violations vs exemptions.
    # Detection is unchanged (every adjacent same-LIGHT-genre pair still
    # forms a run); the VERDICT layer applies the mechanical exception:
    # second grain MED/DEEP AND disjoint files, pair by pair. Runs whose
    # files cannot be read are NOT exempt (fail-CLOSED).
    flagged = [r for r in runs if r["count"] >= 2]
    if files_by_pr is None:
        need = {m["number"] for r in flagged for m in r["members"]}
        files_by_pr = (
            collect_files_by_pr(merged_prs, need, fetch_missing=False)
            if need else {}
        )
    long_runs: list[dict] = []
    exempt_runs: list[dict] = []
    for r in flagged:
        status = run_exception_status(r, files_by_pr)
        if status is not None and status["all_qualify"]:
            exempt_runs.append({
                "genre": r["genre"],
                "count": r["count"],
                "numbers": r["numbers"],
                "pairs": status["pairs"],
            })
        else:
            # Copy, not mutate: `runs` (returned whole) holds the same
            # dicts -- the raw run stays shape-stable for its historical
            # consumers, the violation carries WHY the exception refused.
            long_runs.append({**r, "exception": status})

    # TIER-INFLATION: the GENRE-LIGHT count is more than 1 above the
    # DECLARED-LIGHT count. Tolerance +1 absorbs the natural case "one
    # declared MED that reads as a LIGHT-genre (e.g. MED/readme) -- that
    # is NOT inflation, that is the subtler observation the defect
    # tracks". The signal is raised when the inflation is sustained (>1).
    inflation = tally["light_genre"] > tally["light_declared"] + 1

    cap_exceeded = tally["light_genre"] > tally["cap"]

    inferred = _genre_from_paths(candidate_files) if candidate_files is not None else None
    can_canon = canonicalize_genre(candidate_genre) if candidate_genre else None
    genre_mismatch = (
        inferred is not None
        and can_canon is not None
        and inferred != can_canon
    )

    # VEIN-RUN (#11343): complementary to the genre axis. The genre axis
    # sees a rotation `notebook-python -> notebook-dotnet` as a fresh
    # grain (the cap counts the LIGHT-genre, the run is broken). The vein
    # axis sees the citation in the body and counts it independently: 2
    # PRs of the same lane citing the same issue within the day ARE a
    # vein, regardless of what tier/genre each declares. The `vein_runs`
    # threshold is 2 (one PR is not a vein, two is a trend) -- mirrors
    # the GENRE-RUN threshold, the same adjacency convention.
    vein_list = vein_runs(merged_prs, target_lane)

    # PREV-CHAIN-RUN (#21067 correctif 2): independent of the vein. Two draws
    # on the same EPIC are a vein and are legitimate; a `prev:` that cites the
    # previous grain INSIDE that EPIC is a walk, and the walk is what keeps a
    # lane off the belt. The correctif sends the NEXT grain of such a chain to
    # the picker, so the organ must see the chain, not only the vein. The OPEN
    # candidate rides along as the last link when its body is supplied: the
    # correctif names "un nouveau grain", which is by construction not merged.
    chain_list = prev_chain_runs(
        merged_prs,
        target_lane,
        candidate=(
            {"number": candidate_number if candidate_number is not None else -1,
             "body": candidate_body}
            if candidate_body is not None else None
        ),
    )

    # GENRE-UNKNOWN (#12158): the canonical folding produced a word that is
    # NOT in the closed enumeration. By construction such a word can never
    # equal the previous genre, so it silently defeats G-VAR-3 adjacency --
    # the signal surfaces it so the coordinator can requalify in the body
    # (what the protocol already asks; it lacked the visibility). The word
    # itself rides along in `candidate_genre_unknown_word`.
    genre_unknown = can_canon is not None and can_canon not in GENRES

    # PREV-LANE-MISMATCH (#13383): the adjacency field contradicts the lane
    # field. Scoped to `target_lane` -- the mis-attributed PR declares THIS
    # lane, so this is the audit that must see it; posing another lane's
    # defect here would misattribute it a second time. Advisory, never
    # blocking: which of the two tags is wrong is a coordinator call
    # (variation-protocol §3, "re-qualifier le tag soi-meme"), not something
    # the organ can decide from the bodies alone.
    prev_mismatches = [
        m for m in prev_lane_mismatches(merged_prs) if m["lane"] == target_lane
    ]

    return {
        "lane": target_lane,
        "tally": tally,
        "runs": runs,
        "signals": {
            "TIER-INFLATION": inflation,
            "GENRE-RUN": bool(long_runs),
            "CAP-EXCEEDED-BY-GENRE": cap_exceeded,
            "GENRE-MISMATCH": genre_mismatch,
            "VEIN-RUN": bool(vein_list),
            "PREV-CHAIN-RUN": bool(chain_list),
            "GENRE-UNKNOWN": genre_unknown,
            "PREV-LANE-MISMATCH": bool(prev_mismatches),
        },
        "long_runs": long_runs,
        "exempt_runs": exempt_runs,
        "vein_runs": vein_list,
        "prev_chain_runs": chain_list,
        "prev_lane_mismatches": prev_mismatches,
        "inferred_genre_from_paths": inferred,
        "candidate_genre_canonical": can_canon,
        "candidate_genre_unknown_word": can_canon if genre_unknown else None,
        # Whether the OPEN candidate is itself a LIGHT-genre grain, i.e. a
        # CONTRIBUTOR to the pattern the three aggregate signals denounce.
        # False when the candidate is CONTENT (genai/lean/qc/notebook-.../)
        # or carries no readable genre -- in both cases it cannot contribute
        # to light_genre / a genre-run / the cap numerator, so an aggregate
        # label posed on it would misattribute a lane-day pattern to a grain
        # that does not carry it (#10341). GENRE-MISMATCH is unaffected: it
        # is the one signal whose subject IS the candidate by construction.
        "candidate_is_light_genre": can_canon in LIGHT_GENRES,
    }


# --- CLI -------------------------------------------------------------------

# `gh pr list` pagine a 30 par defaut et ne le dit pas. Un dataset de
# *exactement* 30 PRs est donc presque toujours une page tronquee, pas une
# journee a 30 merges -- et la troncature attaque le DENOMINATEUR du ratio
# G-VAR-2 : lane_grains sous-compte, `max(1, n // 3)` retombe sur son plancher
# de 1, et l'organe accuse de CAP-EXCEEDED la lane la plus productive du jour
# (exactement l'inverse de ce que le ratio existe pour proteger). Constate le
# 2026-08-10 sur #10328 : 60 PRs mergees, l'organe en voyait 30, la lane
# `myia-po-2024:CoursIA` comptait 11 grains vus comme <=2 -> cap=1, faux
# positif. Le correctif est le `--limit` cote workflow ; ce tell existe pour
# que la PROCHAINE copie de l'idiome ne puisse pas le reintroduire en silence.
_GH_DEFAULT_PAGE = 30


class CapInputError(Exception):
    """The merged-PR replay file is absent, unreadable, or not a JSON array.

    #14849: this is an UNKNOWN verdict, never a permissive False. Pre-fix,
    _load crashed (or sys.exit'd) before any JSON hit stdout, the workflow's
    `|| echo "False"` reader turned the crash into "cap not reached", and a
    LIGHT over budget was silently re-authorized. Raising lets main() emit
    {"cap_reached": null, "verdict": "unknown"} so the workflow can warn and
    leave labels untouched instead of guessing.
    """


def _files_map_for_runs(merged: list[dict], lane: str, fetch: bool) -> dict[int, set[str]]:
    """#14357 CLI backfill: files map for the members of count >= 2 runs only.

    Bounded by construction -- `collect_files_by_pr` never sees a number
    outside a flagged run, so the `gh pr view` backfill is a handful of
    calls on a lane-day that actually trips G-VAR-3, zero otherwise.
    """
    runs = [r for r in genre_runs(merged, lane) if r["count"] >= 2]
    if not runs:
        return {}
    need = {m["number"] for r in runs for m in r["members"]}
    return collect_files_by_pr(merged, need, fetch_missing=fetch)


def _load(path: str, raw_count: int | None = None) -> list[dict]:
    try:
        text = Path(path).read_text(encoding="utf-8")
    except OSError as e:
        raise CapInputError(f"replay file absent/unreadable: {path} ({e})") from e
    try:
        data = json.loads(text)
    except json.JSONDecodeError as e:
        raise CapInputError(f"replay file is not valid JSON: {path} ({e})") from e
    if not isinstance(data, list):
        raise CapInputError(
            f"--replay/--check-pr expects a JSON array, got {type(data).__name__}"
        )
    # #27012 (R1) : le compte BRUT decide l'alerte de troncature. Le filtre
    # --base main (#18940) retire les PRs empilees APRES ce compte ; decider
    # l'alerte sur la liste FILTREE la faisait taire des qu'une page pleine de
    # 30 contenait une PR empilee (28 entrees filtrees -> plus d'alerte,
    # troncature silencieuse). Le producteur qui filtre lui-meme (jq) passe
    # `--raw-count` pour que l'organe decide sur le meme nombre.
    brut = len(data) if raw_count is None else int(raw_count)
    # Filtre --base main (#18940) : elimine les PRs empilees du comptage
    # G-VAR-2. Voir scripts/ci/variation_base_main.py pour le contrat et
    # le controle positif #18910 (PR empilee sur test/18775-...).
    data = _filter_base_main(data, warn=lambda m: print(m, file=sys.stderr))
    if brut == _GH_DEFAULT_PAGE:
        reste = (
            f" ({len(data)} entrees apres le filtre --base main.)"
            if len(data) != brut
            else ""
        )
        print(
            f"AVERTISSEMENT: le jeu BRUT fait exactement {_GH_DEFAULT_PAGE} "
            "entrees = la taille de page par defaut de `gh pr list`. Si le "
            "producteur du dataset n'a pas passe --limit, le set est TRONQUE : "
            "le denominateur de G-VAR-2 sous-compte et le cap retombe a son "
            "plancher de 1 (faux CAP-EXCEEDED sur les lanes productives)."
            + reste,
            file=sys.stderr,
        )
    return data


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--replay", metavar="FILE",
                   help="JSON array of the day's merged PRs (the counting set)")
    p.add_argument("--raw-count", metavar="N", type=int,
                   help="nombre d'entrees du set BRUT, avant tout filtrage cote "
                        "producteur (jq --base main). Decide l'alerte de "
                        "troncature (#27012 R1) : sans lui, l'organe ne voit que "
                        "le set filtre, et une page pleine de 30 contenant une PR "
                        "empilee ne declenche plus rien. Defaut : la taille du "
                        "fichier lu, avant le filtre de l'organe.")
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--replay-mode", action="store_true",
                   help="acceptance-test mode: report cap_reached for every "
                        "LIGHT in the --replay set")
    g.add_argument("--check-pr", metavar="N", type=int,
                   help="CI mode: assess PR <N> (the current open PR) against "
                        "the --replay merged set")
    g.add_argument("--genre-signals", action="store_true",
                   help="emit the four G-VAR-2/3-by-GENRE signals (#10020): "
                        "TIER-INFLATION, GENRE-RUN, CAP-EXCEEDED-BY-GENRE, "
                        "GENRE-MISMATCH. Pairs with --lane (the lane to "
                        "assess). Advisory, exit 0; signal carried in the "
                        "output JSON and intended for the workflow label.")
    p.add_argument("--body", metavar="TEXT",
                   help="--check-pr / --genre-signals: body of the current PR "
                        "(used to read its Grain tag -- not in the merged set)")
    p.add_argument("--body-file", metavar="FILE",
                   help="--check-pr / --genre-signals: path to a file holding "
                        "the current PR body (alternative to --body)")
    p.add_argument("--labels-file", metavar="FILE",
                   help="--check-pr / --genre-signals: JSON array of the "
                        "current PR's labels (so a requalification label on "
                        "the open PR is honored; symmetric to the "
                        "requalification read on merged PRs)")
    p.add_argument("--lane", metavar="LANE",
                   help="--genre-signals only: target lane (machine:workspace). "
                        "Required for --genre-signals; not used by the other "
                        "modes (which read the lane from the current PR body)")
    p.add_argument("--files", metavar="LIST",
                   help="--genre-signals only: comma-separated list of diff "
                        "paths of the current PR (for the GENRE-MISMATCH "
                        "corroboration). If absent, GENRE-MISMATCH is "
                        "inactive (no false positive on missing input).")
    p.add_argument("--no-fetch-files", action="store_true",
                   help="disable the `gh pr view --json files` backfill of "
                        "the #14357 exception (offline / test contexts). "
                        "Embedded `files` keys are still honored; PRs whose "
                        "diff cannot be read are NOT exempt (fail-CLOSED).")
    args = p.parse_args(argv)

    if not args.replay:
        p.error("--replay FILE (the merged-PR set) is required")

    try:
        merged = _load(args.replay, args.raw_count)
    except CapInputError as e:
        # #14849: unassessable input = UNKNOWN verdict (same family as the
        # no-Grain-tag / no-lane paths: cap_reached null), never a permissive
        # False. Advisory organ -> exit 0; the workflow surfaces ::warning::
        # and leaves labels untouched. A valid empty array `[]` still computes
        # a legitimate False (it goes through _load without raising).
        print(f"ENTREE NON EXPLOITABLE : {e} -- verdict UNKNOWN, cap non calcule.",
              file=sys.stderr)
        print(json.dumps({"cap_reached": None, "verdict": "unknown", "reason": str(e)}))
        return 0

    if args.check_pr is not None:
        # CI mode: the current PR is OPEN, so its body is NOT in the merged set.
        #
        # G-VAR-2 by GENRE (#10480): the verdict consumes BOTH cap axes -- the
        # TIER cap (declared/effective LIGHT count, `light_cap_status`) AND the
        # GENRE cap (LIGHT-genre count, `lane_genre_tally`). The defect this
        # closes: a lane declared MED on readme grains saw `cap_reached: false`
        # from --check-pr (the tier axis was empty) while --genre-signals
        # screamed `CAP-EXCEEDED-BY-GENRE` (the genre axis was saturated) --
        # same lane, same day, same script, contradictory verdicts, and the
        # merge-gate (which reads --check-pr) let the bypass through. The
        # single-source fix: --check-pr surfaces both axes, the `counts` field
        # discloses which were tallied, and `cap_reached` is the UNION when the
        # candidate itself carries the LIGHT-genre motif (#10341 preserves the
        # innocent-CONTENT candidate from a lane-day aggregate it does not
        # contribute to).
        body = None
        if args.body is not None:
            body = args.body
        elif args.body_file:
            body = Path(args.body_file).read_text(encoding="utf-8")
        if body is None:
            p.error("--check-pr requires --body or --body-file")
        cur_labels: list[str] = []
        if args.labels_file:
            cur_labels = load_labels_file(Path(args.labels_file))
        # Effective tier (#8970): a requalification label overrides the declared
        # one. Only an EFFECTIVE LIGHT spends the TIER budget. The GENRE budget
        # is read off the declared genre (`effective_genre`), which a
        # requalification label does NOT override -- the genre is the worker's
        # substance claim, not a coordinator re-qualification field.
        eff = effective_tier(body, cur_labels)
        g = parse_grain(body)
        cand_genre = effective_genre(body, cur_labels)
        candidate_is_light_genre = cand_genre in LIGHT_GENRES

        # UNASSESSABLE vs ASSESSED (#9465). `cap_reached: false` must mean one
        # thing only: "assessed, and within budget". A body with no readable
        # tag, or a tag without a lane, is not an exemption -- it is a
        # measurement the organ could not take, and reporting it as `false`
        # made the gate green precisely where it was blind. `null` is the
        # third state; the caller (variation-tag-guard.yml) compares against
        # "True", so this stays advisory and no CI behaviour changes.
        if eff is None or not g:
            print(json.dumps({
                "cap_reached": None,
                "reason": "unassessable -- no Grain: tag in body",
            }))
            return 0
        lane = g["lane"]
        # A non-LIGHT tier never spends the TIER budget; a non-LIGHT-GENRE
        # grain never spends the GENRE budget. A candidate that carries
        # NEITHER axis (DEEP/lean, MED/tooling) gets the historical "not
        # LIGHT" verdict -- the #10341 guard: a lane-day aggregate pattern
        # must not be posed on a CONTENT candidate that does not carry it.
        # Only a non-LIGHT tier that IS a LIGHT-genre (the MED/readme defect
        # case) falls through to the structured assessment where the genre
        # cap can flip `cap_reached`.
        if eff != "LIGHT" and not candidate_is_light_genre:
            out: dict = {"cap_reached": False, "reason": f"not LIGHT (effective {eff})"}
            if lane:
                # The lane's genre-cap may already be saturated by OTHER
                # grains of the day. Surface it informationally (it does NOT
                # flip `cap_reached` -- this candidate does not carry the
                # motif) so the coordinator sees the lane-day pattern at
                # merge time without the gate holding an innocent grain.
                tally_info = lane_genre_tally(merged, lane)
                if tally_info["light_genre"] > tally_info["cap"]:
                    out["lane_genre_saturated"] = True
                # VEIN-RUN (#11343 tranche 2) : the vein is INDEPENDENT
                # of tier/genre -- a CONTENT candidate may still find
                # its lane's day tripping a vein. Surface picker_command
                # so the lane points at the picker regardless of where
                # in the assessment it branched.
                sig_early = compute_signals(
                    merged, lane,
                    files_by_pr=_files_map_for_runs(
                        merged, lane, fetch=not args.no_fetch_files) or None,
                    candidate_number=args.check_pr,
                    candidate_body=body,
                )
                vein_early = sig_early.get("vein_runs", [])
                if vein_early:
                    out["vein_exceeded"] = True
                    out["vein_key"] = vein_early[0]["vein_key"]
                    out["vein_count"] = vein_early[0]["count"]
                    out["picker_command"] = picker_command_for_vein(
                        vein_early[0], lane,
                    )
                else:
                    out["vein_exceeded"] = False
                    out["vein_key"] = None
                    out["vein_count"] = 0
                    out["picker_command"] = None
                # PREV-CHAIN-RUN (#21067 correctif 2) : meme posture que la
                # veine -- le signal est independant du tier et du genre, et
                # une branche non-LIGHT le porte aussi. Une chaine dit que la
                # lane a ENCHAiNE dans le meme EPIC ; le grain suivant se tire
                # au tapis. Informatif ici : le correctif ne HOLD pas la
                # tranche en cours (meme amendement que #11343).
                chain_early = sig_early.get("prev_chain_runs", [])
                out["prev_chain_exceeded"] = bool(chain_early)
                out["prev_chain_key"] = (
                    chain_early[0]["vein_key"] if chain_early else None
                )
                out["prev_chain_count"] = (
                    chain_early[0]["count"] if chain_early else 0
                )
            print(json.dumps(out))
            return 0
        if not lane:
            # An effective LIGHT (or a LIGHT-genre MED) with no lane is the one
            # case where an axis is known and the answer still cannot be
            # computed: both budgets are per-lane, so without a lane there is
            # no denominator to compare to on either axis.
            print(json.dumps({
                "cap_reached": None,
                "reason": "unassessable -- LIGHT (or LIGHT-genre) but no lane in tag",
            }))
            return 0
        # Structured assessment: effective LIGHT, OR a LIGHT-genre MED/DEEP.
        # The two cap axes share the SAME CI window (lane_grains + 1 -- the
        # open candidate is itself a grain of the day, counted in both
        # denominators). The GENRE axis is aligned on the TIER window here;
        # --genre-signals (the audit path) keeps the merged-only window
        # because the day is over there and the denominator is KNOWN.
        status = light_cap_status(merged, lane)
        tally = lane_genre_tally(merged, lane)
        light_genre_count = tally["light_genre"] + (1 if candidate_is_light_genre else 0)
        genre_cap = light_budget(tally["lane_grains"] + 1)  # +1 candidate, aligned
        cap_exceeded_by_genre = light_genre_count > genre_cap
        tier_cap_reached = status["cap_reached"]
        # UNION only when the candidate carries the axis motif (#10341 for
        # genre, #13632 for tier): a LIGHT/tooling (tier LIGHT, genre not
        # LIGHT) cannot trip the genre cap; a MED/readme (tier MED, genre
        # LIGHT) can -- and symmetrically a non-LIGHT-tier candidate cannot
        # inherit the TIER budget spent by other grains of the day
        # (`tier_cap_reached` is a lane-day aggregate, blind to the
        # candidate's declared tier; unguarded it blocked DEEP/guard on a
        # budget only an EFFECTIVE LIGHT spends, cf L1022 comment).
        cap_reached = (tier_cap_reached and eff == "LIGHT") \
            or (cap_exceeded_by_genre and candidate_is_light_genre)
        # VEIN-RUN (#11343 tranche 2) : when the lane's day trips a vein
        # (2+ PRs citing the same issue), the cap must point the lane
        # at the picker. The picker-call is informationally added to
        # the JSON, NOT a hard HOLD: the existing tranche in flight
        # still merges (amendement ai-01 verbatim : « le plafond ne
        # bloque PAS le merge de la tranche en cours, c'est la
        # SUIVANTE de la meme veine qui declenche le tirage »).
        sig = compute_signals(
            merged, lane,
            files_by_pr=_files_map_for_runs(
                merged, lane, fetch=not args.no_fetch_files) or None,
            candidate_number=args.check_pr,
            candidate_body=body,
        )
        vein_runs_list = sig.get("vein_runs", [])
        picker_cmd = None
        if vein_runs_list:
            picker_cmd = picker_command_for_vein(vein_runs_list[0], lane)
        # #14899 : the workflow's "budget deja consomme" message must NAME the
        # grain(s) that spent it. `consumed_by` only knows the TIER axis
        # (earliest merged LIGHT); when the GENRE axis is what fired (MED/readme,
        # MED/guard, ... -- "light-genre, quel que soit le tier declare"), it is
        # null and the message fell back to "une LIGHT anterieure de cette
        # lane", naming nothing. That anonymity is what forced the manual
        # forensics behind #14899 (and the misread that followed).
        if status["consumed_by"]:
            budget_spent_by = (
                f"#{status['consumed_by']['number']} "
                f"(merge a {status['consumed_by']['mergedAt']})"
            )
        else:
            genre_consumers = [
                r for r in _candidate_record(merged, lane) if r["is_light_genre"]
            ]
            if genre_consumers:
                detail = ", ".join(
                    f"#{r['number']} ({r['tier']}/{r['genre']}, "
                    f"merge a {r['mergedAt']})"
                    for r in genre_consumers
                )
                budget_spent_by = (
                    "axe genre G-VAR-2/3 (light-genre, quel que soit le "
                    f"tier declare) : {detail}"
                )
            else:
                budget_spent_by = None
        print(json.dumps({
            "pr": args.check_pr,
            "lane": lane,
            "cap_reached": cap_reached,
            "tier_cap_reached": tier_cap_reached,
            "cap_exceeded_by_genre": cap_exceeded_by_genre,
            "vein_exceeded": sig["signals"]["VEIN-RUN"],
            "vein_key": vein_runs_list[0]["vein_key"] if vein_runs_list else None,
            "vein_count": vein_runs_list[0]["count"] if vein_runs_list else 0,
            "prev_chain_exceeded": sig["signals"]["PREV-CHAIN-RUN"],
            "prev_chain_key": (sig["prev_chain_runs"][0]["vein_key"]
                               if sig["prev_chain_runs"] else None),
            "prev_chain_count": (sig["prev_chain_runs"][0]["count"]
                                 if sig["prev_chain_runs"] else 0),
            "picker_command": picker_cmd,
            "budget": status["budget"],
            "spent": status["spent"],
            "light_genre": light_genre_count,
            "genre_cap": genre_cap,
            "lane_grains": status["lane_grains"],
            "consumed_by": status["consumed_by"],
            "budget_spent_by": budget_spent_by,
            "counts": "tier+genre+vein",
        }))
        return 0

    if args.genre_signals:
        # --genre-signals mode (#10020): emit the four advisory signals for
        # `--lane`. The candidate PR's body is read for GENRE-MISMATCH
        # (compared to the diff paths passed via --files). When the body
        # is absent, GENRE-MISMATCH stays inactive -- a missing input is
        # a missing signal, never a false positive.
        if not args.lane:
            p.error("--genre-signals requires --lane LANE")
        cand_body = None
        if args.body is not None:
            cand_body = args.body
        elif args.body_file:
            cand_body = Path(args.body_file).read_text(encoding="utf-8")
        cand_labels: list[str] = []
        if args.labels_file:
            cand_labels = load_labels_file(Path(args.labels_file))
        cand_genre = effective_genre(cand_body, cand_labels) if cand_body else None
        cand_files = [f.strip() for f in (args.files or "").split(",") if f.strip()] \
            if args.files is not None else None
        sig = compute_signals(
            merged,
            args.lane,
            candidate_genre=cand_genre,
            candidate_files=cand_files,
            files_by_pr=_files_map_for_runs(
                merged, args.lane, fetch=not args.no_fetch_files) or None,
            candidate_body=cand_body,
        )
        # Picker-call wiring (#11343 tranche 2) : the signals are
        # advisory, but the FIRST tripped vein (highest count, lowest
        # vein_key per `vein_runs` order) carries the picker command
        # the lane must run for its NEXT grain. The coordinator reads
        # `picker_command` alongside the labels.
        vein_runs_list = sig.get("vein_runs", [])
        if vein_runs_list:
            sig["picker_command"] = picker_command_for_vein(
                vein_runs_list[0], args.lane,
            )
        else:
            sig["picker_command"] = None
        # The workflow reads the JSON and applies a label per True signal;
        # we do NOT throw a non-zero exit -- the gate is advisory, the
        # consumer is the coordinator at merge time. Same posture as
        # --check-pr's cap_reached branch.
        print(json.dumps(sig, ensure_ascii=False))
        return 0

    # replay mode: the acceptance test
    rows = replay(merged)
    flagged = [r for r in rows if r["cap_reached"]]
    blind = unattributed(merged)
    print(f"LIGHT PRs replayed: {len(rows)} | cap-reached: {len(flagged)}"
          f" | unattributed: {len(blind)}/{len(merged)}")
    if blind:
        # Without this line a day whose PRs are all untagged prints exactly
        # like a clean day (#9465): `replayed: 0 | cap-reached: 0`.
        print(f"  WARNING: {len(blind)} of {len(merged)} merged PRs carry no "
              f"readable `Grain:` tag -- they are counted in NO lane, so the "
              f"figures above measure only the tagged remainder.")
        print("  unattributed: "
              + ", ".join(f"#{pr.get('number')}" for pr in blind))
    print(f"{'PR':>7}  {'lane':<28} {'mergedAt':<21} cap")
    for r in rows:
        mark = "CAP-REACHED" if r["cap_reached"] else "ok"
        print(f"  #{r['number']:<5} {r['lane']:<28} {r['mergedAt']:<21} {mark}"
              + (f"  (consumed by #{r['consumed_by']})" if r["cap_reached"] else ""))
    print(json.dumps({
        "rows": rows,
        "unattributed": [pr.get("number") for pr in blind],
    }, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
