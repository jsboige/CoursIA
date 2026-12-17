#!/usr/bin/env python3
"""Measure the token fidelity of a Lean FR/EN i18n sibling pair (#4980).

The sibling checker (``check_i18n_siblings.py``) proves that the **code bodies**
of a FR canonical and its ``_en`` mirror are byte-identical. It says nothing
about the **prose** the convention mandates to differ: the docstrings and
comments of the mirror are supposed to be a faithful *translation* of the
canonical ones, and nothing in the toolchain measures that.

This checker measures it, comment by comment:

* **code spans** (backticked literals) -- a backticked token is a reference to
  code. A span that names a **declaration of the very file** and is missing
  from the translation is a HARD finding; any other span (a file path, a
  syntax example, a generic word) is ADVISORY, because a translation may
  legitimately drop it.
* **numbers** -- a numeric literal in prose (an arc count, a bound, a date)
  must survive the translation. HARD finding. A **date** is compared as a
  *multiset of its parts*, so ``2026-10-27`` and ``27/10/2026`` match; any
  other numeric group is ONE literal, its decimal separator normalized
  (``1,5`` and ``1.5`` are the same number) but not split -- splitting it
  made ``1.5`` and ``5.1`` compare equal.
* **technical identifiers** outside code spans (camelCase, ``snake_case``,
  ``ALLCAPS``) -- a translation may legitimately rephrase such a mention, so
  these are ADVISORY.

Six mechanisms keep the measure from drowning in false positives:

* the ``_en`` anti-collision suffix is collapsed **symmetrically** on both
  sides (the convention's two validated variants name the same entity ``Foo``
  or ``Foo_en``);
* a **counterpart cross-designation** is exempted: when one side names a file
  ``Knots/Conway.lean`` and the other names the same file ``Conway_en.lean``
  (or with a different path prefix), both mentions are dropped from the
  comparison -- they designate the same artefact, spelled in the convention's
  own way;
* the two comment sequences are paired **by code anchor** (the number of code
  tokens preceding the comment), not by index: a mirror that carries one
  extra comment must not shift the comparison of every later comment. The
  anchor offset between the two sequences is measured (a constant shift) and
  the leftovers are repaired within a small tolerance of code tokens, so an
  alignment artefact is not published as an orphan;
* a **metadata header** is excluded, and the test reads the **bodies** of the
  pair: the ``_en`` header declares itself the mirror of the canonical file
  ("English mirror of ``Foo.lean``"), which has no FR counterpart **by
  design** -- the FR file carries its own translated docstring at the same
  code position. Comparing the two would report every metadata token of one
  side as the loss of the other;
* a number is excused only when it belongs to a **full date** on one side and
  the other side carries a full date too. The mere presence of a year
  somewhere in the body excuses nothing: that exemption hid 29 findings of
  the repository, among them plain arc counts.
* an **OK-CONSUMER** sibling is excluded wholesale, on the verdict of the
  sibling organ (``check_i18n_siblings.check_pair``): when the ``_en`` file
  ``import``s its FR canonical and reuses the declarations, the FR
  per-declaration docstrings have no EN counterpart by design, and comparing
  them would publish a false HARD finding for each one.

Every file reports its **coverage**: how many comment pairs were compared, how
many were excluded as headers, how many were repaired by alignment, and how
many are left unpaired. A file where no pair could be aligned says so
explicitly -- a "0 finding" on such a file means "nothing was measured", not
"nothing was wrong".

What the checker does **not** do: it does not replace a phrase-by-phrase
relecture. A translation can keep every token and still mistranslate the
sentence. This instrument **bounds** the technical loss; the semantic reading
stays a human act.

Usage::

    python scripts/lean/check_i18n_token_fidelity.py --all
    python scripts/lean/check_i18n_token_fidelity.py path/to/Foo_en.lean
    python scripts/lean/check_i18n_token_fidelity.py --all --json

Exit code: ``1`` when at least one HARD finding is reported, ``0`` otherwise
(ADVISORY findings never flip the code).
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_i18n_siblings import (  # noqa: E402
    check_pair,
    find_en_files,
    fr_sibling,
)

from i18n_token_fidelity_analyse import (  # noqa: E402
    ADVISORY,
    ANCHOR_TOLERANCE,
    HARD,
    MAX_PER_FILE,
    _CodeCounter,
    _CODE_SPAN,
    _DATE_GROUP,
    _DECL,
    _EN_SUFFIX,
    _FENCED_BLOCK,
    _FILE_EXT,
    _I18N_CONVENTION,
    _MIRROR_DECLARATION,
    _NUMBER_GROUP,
    _NUMBER_WORDS,
    _SIBLING_DECLARATION,
    _WORD,
    _best_shift,
    _file_stem,
    _skip_char,
    _skip_string,
    code_spans,
    collapse_en,
    compare_bodies,
    declares_sibling_mirror,
    date_groups,
    declaration_names,
    designation_exemptions,
    drops_fr_token,
    format_report,
    is_i18n_convention_block,
    is_mirror_metadata_header,
    is_technical,
    number_is_carried_elsewhere,
    number_parts,
    pair_comments,
    prose_only,
    scan_comments,
    span_is_decl_ref,
    span_severity,
    technical_identifiers,
)


# --------------------------------------------------------------------------
# File comparison: the effectful wrapper (reads the pair, delegates the
# analysis to i18n_token_fidelity_analyse)
# --------------------------------------------------------------------------

def compare_files(fr_path: Path, en_path: Path) -> dict:
    """Compare the FR canonical and its EN mirror; return a pair report."""
    fr_src = fr_path.read_text(encoding="utf-8", errors="replace")
    en_src = en_path.read_text(encoding="utf-8", errors="replace")

    # OK-CONSUMER sibling: the EN file ``import``s the FR module and reuses its
    # declarations instead of redeclaring them, so the FR canonical's
    # per-declaration docstrings have **no EN counterpart by design**. Paired
    # positionally, the organ would report every one of them as a loss -- a
    # wall of HARD findings that is an artefact of the shape, not a translation
    # gap. The sibling organ (``check_i18n_siblings.check_pair``) already
    # classifies exactly this shape as ``"OK-CONSUMER"``; we reuse that verdict
    # (single source of truth) and skip the comparison for such a pair.
    if check_pair(fr_path, en_path)[0] == "OK-CONSUMER":
        return {
            "fr": str(fr_path),
            "en": str(en_path),
            "ok_consumer": True,
            "fr_comments": 0,
            "en_comments": 0,
            "anchor_shift": 0,
            "pairs_repaired": 0,
            "pairs_compared": 0,
            "pairs_excluded": 0,
            "pairs": [],
            "unpaired": [],
            "findings": [],
        }

    fr_comments = scan_comments(fr_src)
    en_comments = scan_comments(en_src)
    decls = declaration_names(fr_src) | declaration_names(en_src)

    # The module docstring is the file's first (lowest-anchor) block-doc
    # comment. A pair whose FR or EN side is that docstring is a summary,
    # compared as such (see ``compare_bodies`` / ``is_module``).
    fr_module_anchor = min((c[3] for c in fr_comments if c[1] == "doc"),
                           default=None)
    en_module_anchor = min((c[3] for c in en_comments if c[1] == "doc"),
                           default=None)

    shift = _best_shift({c[3] for c in fr_comments},
                        {c[3] for c in en_comments})
    raw_pairs, orphans_fr, orphans_en, repaired = pair_comments(
        fr_comments, en_comments, shift)

    pairs: list[dict] = []
    unpaired: list[dict] = []
    compared = 0
    excluded = 0
    for fr_group, en_group, anchor in raw_pairs:
        for k in range(max(len(fr_group), len(en_group))):
            if k < len(fr_group):
                fr_line, fr_kind, fr_body, fr_anchor = fr_group[k]
            else:
                fr_line, fr_kind, fr_body, fr_anchor = (0, "-", "", None)
            if k < len(en_group):
                en_line, en_kind, en_body, en_anchor = en_group[k]
            else:
                en_line, en_kind, en_body, en_anchor = (0, "-", "", None)
            # A pair whose side is the module docstring is a summary, not
            # translatable content: its cross-references are advisory.
            is_module = (fr_anchor == fr_module_anchor
                         or en_anchor == en_module_anchor)
            # A mirror header or a `### i18n` convention note has no
            # counterpart by design: exclude it from the comparison.
            is_header = (is_mirror_metadata_header(fr_body, en_body)
                         or is_i18n_convention_block(fr_body)
                         or is_i18n_convention_block(en_body))
            sibling = False
            pair_excluded = False
            if fr_body and en_body:
                sibling = declares_sibling_mirror(fr_body, en_body)
                # The findings are needed only when the pair is COMPARED, or
                # to decide whether a `sibling` header drops a FR token. A
                # plain mirror header (excluded by design) never needs them:
                # computing them for every excluded header doubled the work
                # over the whole `--all` corpus (188 excluded pairs out of
                # 9541, measured on the repository; review of #24591).
                if sibling or not is_header:
                    findings = compare_bodies(fr_body, en_body, decls,
                                              is_module=is_module)
                    # A `EN sibling of `X`` header is a mirror header too, but
                    # only when it drops NOTHING the FR side carries: a
                    # header that also translates the FR summary and loses a
                    # token holds a real loss, and stays compared.
                    # The sibling branch is evaluated FIRST, so a body
                    # carrying BOTH declarations and dropping a FR token is
                    # reported rather than excluded: the exclusion must
                    # never hide a real loss (review of #24591).
                    if sibling and drops_fr_token(findings):
                        compared += 1
                    elif is_header or sibling:
                        excluded += 1
                        findings = []
                        pair_excluded = True
                    else:
                        compared += 1
                else:
                    # Plain mirror header: excluded by design, no comparison
                    # performed.
                    findings = []
                    excluded += 1
                    pair_excluded = True
            else:
                findings = []
            pair = {
                "index": len(pairs) + 1,
                "anchor": anchor,
                "fr_line": fr_line,
                "en_line": en_line,
                "fr_kind": fr_kind,
                "en_kind": en_kind,
                "excluded": pair_excluded,
                "findings": findings,
            }
            pairs.append(pair)

    for line, kind, body, anchor in orphans_fr:
        # A `### i18n` convention note is metadata, not a lost comment: the
        # EN mirror owes it nothing (control Conway/Doomsday.lean, #24148).
        if is_i18n_convention_block(body):
            continue
        unpaired.append({"severity": ADVISORY, "kind": "unpaired-comment",
                         "side": "FR", "line": line, "anchor": anchor,
                         "body": body.strip()[:120]})
    for line, kind, body, anchor in orphans_en:
        # A mirror header has no FR counterpart by design: it is a header,
        # not an orphan comment. A `### i18n` note is metadata, same reason.
        if (_MIRROR_DECLARATION.search(body)
                or _SIBLING_DECLARATION.search(body)
                or is_i18n_convention_block(body)):
            continue
        unpaired.append({"severity": ADVISORY, "kind": "unpaired-comment",
                         "side": "EN", "line": line, "anchor": anchor,
                         "body": body.strip()[:120]})

    report = {
        "fr": str(fr_path),
        "en": str(en_path),
        "fr_comments": len(fr_comments),
        "en_comments": len(en_comments),
        "anchor_shift": shift,
        "pairs_repaired": repaired,
        "pairs_compared": compared,
        "pairs_excluded": excluded,
        "pairs": pairs,
        "unpaired": unpaired,
        "findings": [dict(f, pair=p["index"], fr_line=p["fr_line"],
                          en_line=p["en_line"])
                     for p in pairs for f in p["findings"]],
    }
    if len(fr_comments) != len(en_comments):
        report["count_mismatch"] = {
            "severity": ADVISORY,
            "kind": "comment-count",
            "fr": len(fr_comments),
            "en": len(en_comments),
        }
    return report


# --------------------------------------------------------------------------
# Entry point
# --------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Measure the token fidelity of Lean FR/EN i18n siblings.")
    parser.add_argument("paths", nargs="*", help="files or directories to scan")
    parser.add_argument("--all", action="store_true",
                        help="scan every *_en.lean of the repository")
    parser.add_argument("--json", action="store_true",
                        help="emit the report as JSON")
    parser.add_argument("--max-per-file", type=int, default=MAX_PER_FILE,
                        help="findings printed per file (totals always are)")
    args = parser.parse_args(argv)

    # Windows consoles default to a legacy code page: a Lean docstring may
    # carry any Unicode character, and the report must not die on it.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")

    repo_root = Path(__file__).resolve().parents[2]
    if args.all:
        roots = [repo_root]
    elif args.paths:
        roots = [Path(p) for p in args.paths]
    else:
        parser.error("give PATH(s) or --all")

    reports: list[dict] = []
    for en_path in find_en_files(roots):
        fr_path = fr_sibling(en_path)
        if not fr_path.exists():
            continue
        try:
            reports.append(compare_files(fr_path, en_path))
        except ValueError as exc:
            print("skip %s: %s" % (en_path, exc), file=sys.stderr)

    if args.json:
        print(json.dumps(reports, ensure_ascii=False, indent=2))
    else:
        print(format_report(reports, args.max_per_file))

    hard = sum(1 for r in reports for f in r["findings"] if f["severity"] == HARD)
    return 1 if hard else 0


if __name__ == "__main__":
    raise SystemExit(main())
