#!/usr/bin/env python3
"""La couche d'ANALYSE de l'effondrement de source (#26364, tranche T7).

`scripts/notebook_tools/check_source_collapse.py` (l'organe) mesure : il
resout la base, lit les carnets aux deux refs et rend les codes de sortie.
Ce module ne lit RIEN : il recoit des carnets DEJA PARSES et rend des
structures. Aucune lecture de fichier, aucun appel reseau, aucune ecriture,
aucun code de sortie, aucune lecture de l'horloge, aucune journalisation,
aucun `print`.

Ce que ce module decide
-----------------------
* le VOLUME d'une cellule (perte absolue et ratio, #15901) ;
* la STRUCTURE d'une cellule (cellules videes, sortie orpheline, #16110) ;
* le signal INDEPENDANT DU KERNEL (delta des items sans saut de ligne,
  #17468) ;
* les EXEMPTIONS mecaniques (contenu deplace, purge de diagnostic) et leur
  arbitrage : elles ne suppriment jamais un signal cote tete ;
* le VERDICT par carnet (lignes de constat, drapeau `regressed`).

Ce qui reste dans l'organe
--------------------------
La lecture et la mesure : resolution de la base, lecture git des carnets,
comparaison entre refs, impression du rapport et codes de sortie.

Le partage des assistants purs
------------------------------
`_is_python_kernel`, `_scan_line` et `_strip_ipython_magics` viennent du
frere BLOQUANT `check_cell_source_parses` (#13326) : la semantique des
magics est la sienne, et la reutiliser est ce qui empeche les organes de
diverger sur la meme cellule. `_cell_source` et `_cell_key` suivent le meme
contrat que leurs organes d'origine. Aucun de ces assistants n'ouvre de
fichier ni ne parle au monde.
"""

from __future__ import annotations

import ast
import re
import unicodedata
from collections import Counter

from check_cell_source_parses import (
    _is_python_kernel,
    _scan_line,
    _strip_ipython_magics,
)
from check_output_failure_text import _cell_source
from check_output_flood import _cell_key

# A base source below this many chars is noise (a stub, a two-line cell):
# never judged. The founding case's guilty cell sits at 8425 chars.
BASE_FLOOR = 500

# Absolute loss floor: the founding case removed 3116 characters. Below this
# the contraction is ordinary refactoring churn, whatever its ratio.
LOSS_FLOOR = 1000

# Ratio floor: the founding case lost 37.0 % of the cell. Set well under it so
# the incident clears it with margin, and well over benign churn (a 10 %
# rewrite of a cell is not a collapse).
LOSS_FRACTION = 0.25

# Moved-content exemption: this fraction of the REMOVED characters must be
# found again in the head source of ANOTHER cell of the same notebook.
MOVED_FRACTION = 0.8

# A removed line shorter than this (after stripping) is not evidence of a
# move: punctuation and blank lines reappear everywhere. Counting them would
# manufacture the exemption, so they are excluded from the numerator only --
# the denominator stays the full removed volume, which biases the organ
# towards REPORTING, never towards silence.
MIN_MOVED_LINE_CHARS = 4

# Diagnostic-purge exemption: same constant and same contract as the
# output-side sibling (Sudoku-06 #15144 purged 21 CS8632 warnings).
DIAGNOSTIC_LINE_FRACTION = 0.8

# Kernel-independent collapse signal (#17468): the count of source items that
# do NOT end with a newline, in a code cell's `source` LIST (not the joined
# string), base vs head. A repair that re-emits items without their trailing
# \n -- nbformat then joins the lines into ONE, turning the cell into a
# single-line comment -- is the founding shape. The criterion is the DELTA
# of that count, not the count itself: a per-character serializer
# (`GenAI/Texte/Texte-21-LoRA_FineTuning-Python.ipynb` cell 69b296cb on main: 820 lines,
# 803 unterminated items, healthy, verified by first-hand measurement) sees
# base == head and stays silent. The threshold is calibrated against a sweep
# of main: no healthy code cell has more than 1 unterminated item, so a
# delta >= 4 is the smallest that excludes the legitimate single-line
# unterminated item.
UNTERMINATED_DELTA_FLOOR = 4


# Diagnostic-shaped lines (removed-text classification). CS#### is the C#
# compiler; the warning family covers Python and both spellings of the French
# "warning : CS####".
DIAGNOSTIC_RE = re.compile(
    r"\bCS\d{4}\b"
    r"|warning"
    r"|deprecationwarning"
    r"|futurewarning"
    r"|userwarning"
    r"|runtimewarning"
    r"|pendingdeprecationwarning"
)


def _normalize(text):
    """Lowercase, accents stripped: motif matching is accent-blind."""
    decomposed = unicodedata.normalize("NFD", text)
    stripped = "".join(c for c in decomposed
                       if unicodedata.category(c) != "Mn")
    return stripped.lower()


def _cell_chars(cell):
    """Source volume of one code cell, in characters."""
    return len(_cell_source(cell))


def _unterminated_count(cell):
    """Number of source items of a cell's `source` LIST that lack a trailing
    newline. Returns 0 when ``source`` is a plain string (the serializer has
    already collapsed it -- the test is then meaningless, which is exactly
    why the criterion is a diff against the base).

    The point is the serialization GRANULARITY of the head, not its content:
    a `\\n`-terminated re-emission reads cleanly to nbformat; a non-terminated
    one joins items into a single line whose first character wins as the cell
    body. The founding shape (0 -> N) re-emits N items without `\\n` against
    a base of 0 -- the join collapses the whole cell.
    """
    if not cell:
        return 0
    src = cell.get("source", "")
    if not isinstance(src, list):
        return 0
    return sum(1 for s in src if not s.endswith("\n"))


def _code_cells(nb):
    """{(id-or-positional-key): cell} for every code cell."""
    if not nb:
        return {}
    out = {}
    for i, c in enumerate(nb.get("cells", []) or []):
        if c.get("cell_type") != "code":
            continue
        out[_cell_key(c, i)] = c
    return out


def _removed_lines(base_text, head_text):
    """Multiset of lines the diff removed from one cell (duplicates count)."""
    return Counter(base_text.splitlines()) - Counter(head_text.splitlines())


def _has_ipython_magic(src):
    """True iff the source carries a `!`/`%` line at a LOGICAL line start.

    Mirrors `_strip_ipython_magics` exactly (same state machine, same rule:
    a magic can only open a logical line, never continue one), because this
    predicate exists to know whether stripping REMOVED executable content --
    and a stripper that dropped a line is the only witness of that.
    """
    depth, in_triple = 0, None
    for line in src.splitlines():
        if depth == 0 and in_triple is None:
            stripped = line.lstrip()
            if stripped.startswith("!") or stripped.startswith("%"):
                return True
        depth, in_triple = _scan_line(line, depth, in_triple)
    return False


def _python_statements(src):
    """Statement count of a cell's Python, or None when not measurable.

    None means "no verdict possible", never "zero statements" -- the
    distinction is the whole predicate:

      - the magic-stripped source holds nothing (a magic-only cell, an empty
        cell): there is no Python to count, so nothing is claimed;
      - the source does not parse: the BLOCKING ``notebook-cell-source-parses``
        guard (#13326) owns that case, and a heuristic count here would only
        duplicate it worse.

    A fully commented cell -- the founding case -- parses fine and yields 0,
    which is exactly the reading that no other instrument produces.
    """
    stripped = _strip_ipython_magics(src)
    if not stripped.strip():
        return None
    try:
        return len(ast.parse(stripped).body)
    except (SyntaxError, ValueError):
        return None


def _diagnostic_fraction(removed):
    """Char-weighted fraction of the REMOVED lines that is diagnostic-shaped.

    Weighted by CHARS, not lines: the ratchet guards source VOLUME, so a
    purge that also swallows a large real statement must not ride along a
    handful of short warnings.
    """
    total = sum(len(line) * n for line, n in removed.items())
    if total == 0:
        return 0.0
    diag = sum(len(line) * n for line, n in removed.items()
               if DIAGNOSTIC_RE.search(_normalize(line)))
    return diag / total


def _moved_fraction(removed, other_head_text):
    """Char-weighted fraction of the REMOVED lines found again elsewhere.

    ``other_head_text`` is the concatenated head source of every OTHER code
    cell of the same notebook. Only substantial lines (>= MIN_MOVED_LINE_CHARS
    after stripping) count as evidence of a move; the denominator is the full
    removed volume, so the exemption is hard to obtain by accident.
    """
    total = sum(len(line) * n for line, n in removed.items())
    if total == 0:
        return 0.0
    moved = sum(len(line) * n for line, n in removed.items()
                if len(line.strip()) >= MIN_MOVED_LINE_CHARS
                and line in other_head_text)
    return moved / total


def _format_delta(finding):
    """Signed character delta of one finding, or `no baseline` when there is
    none.

    Signed on purpose: a STRUCTURE finding can GROW -- the founding case gains
    596 characters, because the same write that stripped the newlines also
    appended a recovery note -- and printing that as a negative loss would
    hide exactly why the volume signal stayed silent.
    """
    if finding.get("loss") is None:
        return "no baseline"
    pct = ("n/a" if finding.get("ratio") is None
           else str(int(finding["ratio"] * 100)) + "%")
    return "%+d chars, %s" % (finding["loss"], pct)


def analyze(base_nb, head_nb):
    """Pure per-notebook source-collapse analysis on two parsed notebooks.

    ``base_nb`` is None for a notebook ADDED by the branch (never judged).
    Returns one row dict; every finding carries its own exemption verdict.
    """
    added = base_nb is None
    b_cells, h_cells = _code_cells(base_nb), _code_cells(head_nb)

    b_total = sum(_cell_chars(c) for c in b_cells.values())
    h_total = sum(_cell_chars(c) for c in h_cells.values())

    findings = []
    python = _is_python_kernel(head_nb.get("metadata") or {})
    for key, h_cell in h_cells.items():
        b_cell = b_cells.get(key)
        b_chars = _cell_chars(b_cell) if b_cell is not None else 0
        h_chars = _cell_chars(h_cell)
        h_src = _cell_source(h_cell)

        # VOLUME signal (#15901): a substantial base cell that contracted past
        # both floors. Blind to a fold, which is why #16110 exists.
        volume = None
        if b_cell is not None and b_chars >= BASE_FLOOR and h_chars < b_chars:
            loss = b_chars - h_chars
            if loss >= LOSS_FLOOR and (loss / b_chars) >= LOSS_FRACTION:
                volume = loss

        # STRUCTURE signals (#16110), Python kernels only: what is counted is
        # the statement, and only Python has one. A .NET cell lands on None
        # (no parse), which is already a no-verdict.
        b_body = h_body = None
        structural = []
        if python and not added:
            h_body = _python_statements(h_src)
            if b_cell is not None:
                b_body = _python_statements(_cell_source(b_cell))
            # A magic line is executable content whose output the cell MAY
            # have produced: `_python_statements` cannot see it (the stripper
            # removed it), so the cell is not orphan. Measured necessity --
            # without this guard the sweep flags 6 healthy cells of `main`,
            # all `# comment` + `!python ...`.
            no_magic = not _has_ipython_magic(h_src)
            if (h_cell.get("outputs") or []) and h_body == 0 and no_magic:
                structural.append("orphan-output")
            if b_body is not None and b_body > 0 and h_body == 0 and no_magic:
                structural.append("emptied")

        # KERNEL-INDEPENDENT source-collapse signal (#17468): the delta of the
        # unterminated-item count on a code cell's `source` LIST. The founding
        # shape re-emits items WITHOUT their trailing `\n`,
        # and nbformat joins them into one line -- a single-line comment cell
        # is invisible to VOLUME (it can pass through unchanged in volume)
        # and to STRUCTURE (a Python-less Lean cell never reaches the AST
        # pass). The DELTA, not the count, discriminates a repair from a
        # per-character serializer: `main`'s `Texte-21-LoRA_FineTuning-Python.ipynb` cell
        # `69b296cb` carries 803 unterminated items and stays healthy, so
        # base == head and the criterion stays silent there (verified by
        # first-hand measurement of the cell on `main`). The threshold
        # is calibrated against a sweep: no healthy code cell of `main` has
        # more than 1 unterminated item, so a delta >= 4 is the smallest
        # that excludes the legitimate single-line tail.
        signals = (["magnitude"] if volume is not None else []) + structural
        b_unterm = _unterminated_count(b_cell) if b_cell is not None else 0
        h_unterm = _unterminated_count(h_cell)
        unterm_delta = h_unterm - b_unterm
        if unterm_delta >= UNTERMINATED_DELTA_FLOOR:
            signals.append("unterminated-items")

        if not signals:
            continue

        b_src = _cell_source(b_cell) if b_cell is not None else ""
        removed = (_removed_lines(b_src, h_src) if b_cell is not None
                   else Counter())
        other_head = "".join(_cell_source(c) for k, c in h_cells.items()
                             if k != key)
        diag_frac = _diagnostic_fraction(removed)
        moved_frac = _moved_fraction(removed, other_head)
        exempt = None
        if diag_frac >= DIAGNOSTIC_LINE_FRACTION:
            exempt = "exempt-diagnostic"
        elif moved_frac >= MOVED_FRACTION:
            exempt = "exempt-moved"

        # An exemption says "no collapse happened here", i.e. it speaks about
        # the base->head RELATION: it therefore arbitrates only the
        # comparative signals. `orphan-output` claims something about the head
        # CELL alone (an asserted result no statement can produce) and is true
        # whatever happened to the code, so it is never suppressed. The same
        # logic holds for `unterminated-items` (#17468): it is a HEAD-side
        # fact -- a list of items lacking a trailing `\n` -- that survives
        # the base->head comparative exemption unchanged. Without this
        # exemption carve-out, a moved-block rewrite would silence a real
        # signal on the cell the move LEFT BEHIND.
        if exempt:
            signals = [s for s in signals
                       if s in ("orphan-output", "unterminated-items")]

        finding = {
            "cell": key, "base": b_chars, "head": h_chars,
            "loss": b_chars - h_chars if b_cell is not None else None,
            "ratio": (round((b_chars - h_chars) / b_chars, 3)
                      if b_cell is not None and b_chars else None),
            "diagnostic_fraction": round(diag_frac, 2),
            "moved_fraction": round(moved_frac, 2),
            "signals": signals,
            "base_body": b_body, "head_body": h_body,
            "base_unterminated": b_unterm,
            "head_unterminated": h_unterm,
            "unterminated_delta": unterm_delta,
        }
        if exempt:
            finding["kind"] = exempt
        elif any(s in ("emptied", "orphan-output") for s in signals):
            finding["kind"] = "structure"
        elif "unterminated-items" in signals and len(signals) == 1:
            finding["kind"] = "unterminated"
        else:
            finding["kind"] = "magnitude"
        findings.append(finding)

    regressed = (not added) and any(
        not f["kind"].startswith("exempt-") for f in findings)
    return {
        "added": added,
        "base_total": b_total,
        "head_total": h_total,
        "cells": findings,
        "regressed": regressed,
    }
