#!/usr/bin/env python3
"""Shared `Grain:` tag extractor (variation-protocol §1, fix #9485).

THE single reader of the `Grain: <TIER>/<GENRE> -- lane <machine:workspace>`
tag, AND of the short-header trio `Quoi: / Preuve: / Perimetre:` introduced
by issue #9861 (one-line answers to "what does this PR change?", "what
attests it?", "what does it touch? -- and what is explicitly out of scope?").

WHERE THE CODE IS (#26364, tranche T7) -- since that tranche, the PARSING
lives in the pure module `scripts/grain_tag_parse.py` (no I/O, no clock, no
network, no printing); THIS file keeps the CLI (`--check-body`) and
RE-EXPORTS the 27 names it used to define. Every consumer keeps working
unchanged: `import grain_tag as gt`, `from grain_tag import parse_grain_tag`,
`python3 scripts/grain_tag.py`.

Consumed by:

  - scripts/variation_light_cap.py  (G-VAR-2 organ, via import)
  - .github/workflows/variation-tag-guard.yml (CI guard, via CLI `--check-body`)

#9485 -- why this module exists. The guard (bash `grep '^Grain:'`) and the
organ (Python `Grain:\\s*`) were TWO divergent implementations, and BOTH
required the colon form. A body titled `## Grain` with the tag on the next
line matched NEITHER: 38% of the 2026-08-05 merges were invisible to the
G-VAR-2 cap (counted in no lane's numerator nor denominator). This module
unifies the two readers and tolerates the observed presentational variants,
WITHOUT tolerating the absence of substance: a body with no `<TIER>/<GENRE>`
anywhere still returns None (the guard keeps flagging `variation-tag-missing`).

Recognised forms (after markdown noise -- * ` # > -- is stripped):
    Grain: LIGHT/guard -- lane myia-po-2023:CoursIA       (canonical)
    **Grain:** LIGHT/guard - lane ...                     (bold)
    ## Grain\n\nLIGHT/guard ... lane ...                  (title + next line)
    `Grain` LIGHT/guard ...                               (no colon)
    **Grain** : DEEP/research-code -- ...                 (bold, space before :)
    lane declared elsewhere: `**Lane** : myia-...`        (extracted independently)

#9861 -- short-header trio (added in the same module, same source-of-truth
discipline). Each key is a single line, anywhere after the Grain tag:

    Quoi:       <one-line -- what the PR changes>
    Preuve:     <one-line -- command or run that attests it>
    Perimetre:  <one-line -- files/domain touched, and what is explicitly
                         out of scope>

Tolerant to bold (`**Quoi** :`), case, and extra whitespace. c.10330 / PR
retired the `check-short-header` CI job that labelled `variation-short-header-missing`
on 69 % of PRs without the convention ever being promulgated in the harness
(#10330). The parser stays in place (`scripts/grain_tag_parse.py`, pure
function, no cost when no caller invokes it); a future convention rollout
would re-cable a job and pair it with a harnais rule.

`parse_short_header` returns {quoi, preuve, perimetre} (each | None).
`parse_grain_tag` is unchanged (back-compat for the variation_light_cap
organ) -- it now comes from `scripts/grain_tag_parse.py` and is re-exported
here.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

# Couche de parsing pure extraite (#26364, tranche T7) : l'organe la reexporte.
#
# L'import ci-dessous est NU : il suppose que le dossier de ce fichier est
# dans `sys.path`. La CLI (`python3 scripts/grain_tag.py`) et les workflows
# (`PYTHONPATH=scripts`) le fournissent, mais un consommateur qui charge ce
# fichier par `importlib.util.spec_from_file_location`, sans ajouter le
# dossier, echouerait en `ModuleNotFoundError`. L'insertion ci-dessous rend
# le contrat explicite et le module autonome sur SON propre dossier. Elle
# se fait en FIN de liste, jamais en tete : un module de meme nom ailleurs
# dans le chemin doit rester prioritaire.
sys.path.append(str(Path(__file__).resolve().parent))

from grain_tag_parse import (  # noqa: E402
    CLOSE_KW_REF_RE,
    CLOSING_KEYWORDS,
    CODE_SPAN_RE,
    NON_CLOSING_REF_RE,
    _GRAIN_FULL_RE,
    _LANE_FALLBACK_RE,
    _LANE_RE,
    _LANE_RESIDUE_BARE_DATE_RE,
    _NOISE,
    _PREV_NONE_RE,
    _PREV_RE,
    _SHORT_HEADER_KEYS,
    _SHORT_HEADER_RES,
    _TITLE_HASH_WORDS,
    _TITLE_LINE_RE,
    _blank_keeping_shape,
    _strip_title_hashes,
    extract_lane,
    find_close_keyword_pr_refs,
    find_non_closing_refs,
    find_prev_close_keywords,
    lane_marker_residues,
    mask_code_spans,
    mask_fenced_blocks,
    parse_grain_tag,
    parse_prev,
    parse_short_header,
)


# --- CLI (guard consumer) ---------------------------------------------------

# The §1 enumeration is the guard's business (which labels to pose), not the
# extractor's. The extractor reports WHAT it read; the guard decides if it is
# admissible. Kept here only so `--check-body` can emit a convenience flag for
# the bash, which would otherwise re-implement the case statement.
TIERS = ("DEEP", "MED", "LIGHT")
# `notebook-rust` (Q46, reponse mainteneur du 21/12) : un carnet a noyau Rust
# (evcxr) est un type de travail a part entiere, sur le modele de
# `notebook-dotnet` et `notebook-lean`. Avant cette entree, le composé se
# reduisait a sa queue `rust`, hors enumeration : l'organe de variation
# comptait ces grains LIGHT (GENRE-UNKNOWN, fail-CLOSED) au lieu de CONTENU.
GENRES = (
    "lean", "qc", "training", "genai", "notebook-python", "notebook-dotnet",
    "notebook-lean", "notebook-rust", "slides", "docs", "guard", "refactor",
    "ledger", "readme", "test", "tooling", "research-code",
)


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(
        description="Read a Grain tag from a PR body (shared extractor, #9485)."
    )
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--body", metavar="TEXT", help="the PR body inline")
    src.add_argument("--body-file", metavar="FILE", help="path to the PR body")
    args = p.parse_args(argv)

    body = args.body if args.body is not None else Path(args.body_file).read_text(
        encoding="utf-8"
    )
    g = parse_grain_tag(body)
    # Short-header trio (#9861) is parsed independently of the Grain tag: a
    # body can carry it (or part of it) even when the Grain tag is absent.
    # The guard reads both and applies separate labels.
    sh = parse_short_header(body)
    short_complete = all(sh[k] is not None for k in ("quoi", "preuve", "perimetre"))
    # `prev:` close-keyword scan (#10093): runs on the body the same way the
    # blocking job runs on commit messages. Reported as a field so the
    # advisory job can label without re-implementing the scan.
    prev_hits = find_prev_close_keywords(body)
    if g is None:
        # No TIER/GENRE anywhere: the one substance the protocol will not
        # relax. The guard poses `variation-tag-missing`. Short-header is
        # reported anyway (its own job consumes it).
        print(json.dumps({"present": False, "tier": None, "genre": None,
                          "lane": None, "tier_valid": False, "genre_valid": False,
                          "prev_present": False, "prev_exempt": False,
                          "prev_tier": None, "prev_genre": None, "prev_pr": None,
                          "quoi": sh["quoi"], "preuve": sh["preuve"],
                          "perimetre": sh["perimetre"],
                          "short_header_complete": short_complete,
                          "prev_close_keyword_hits": prev_hits}))
        return 0
    tier_valid = g["tier"] in TIERS
    genre_valid = g["genre"] in GENRES
    pv = parse_prev(body)
    print(json.dumps({
        "present": True,
        "tier": g["tier"],
        "genre": g["genre"],
        "lane": g["lane"],
        "tier_valid": tier_valid,
        "genre_valid": genre_valid,
        "prev_present": pv["present"],
        "prev_exempt": pv["exempt"],
        "prev_tier": pv["tier"],
        "prev_genre": pv["genre"],
        "prev_pr": pv["pr_number"],
        "quoi": sh["quoi"],
        "preuve": sh["preuve"],
        "perimetre": sh["perimetre"],
        "short_header_complete": short_complete,
        "prev_close_keyword_hits": prev_hits,
    }, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
