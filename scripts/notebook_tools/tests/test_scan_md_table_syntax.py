"""Tests for scripts/notebook_tools/scan_md_table_syntax.py -- GFM markdown table
syntax defect detector (#10097, sub-issue of #3966).

Tests cover:
  - the core ``detect_md_table_syntax`` line-list API and its table pathologies;
  - the GFM-correct column counter (``_column_count``): backtick code spans,
    escaped ``\\|``, inline math ``$...$``, and borderless rows are NOT false
    positives;
  - notebook-only ``MATH_SPAN_PIPE`` detection with controls for pipe-free LaTeX,
    escaped conditionals, currency columns, and regular Markdown scope;
  - the fence-aware block grouping (pipes inside ``` blocks are ignored);
  - the notebook / markdown walkers (``scan_notebook`` / ``scan_markdown``);
  - the CLI (``--json`` shape, ``--check`` exit codes, empty-scan exit 2).

Uses synthetic fragments (no real-notebook coupling) for isolation.
See #10097, #3966.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_md_table_syntax import (  # noqa: E402
    SEP_ROW_RE,
    _column_count,
    _find_table_blocks,
    _has_delimiter_pipe,
    _is_out_of_scope,
    detect_md_table_syntax,
    iter_targets,
    main,
    scan_markdown,
    scan_notebook,
)


# ---------------------------------------------------------------------------
# _column_count -- the GFM-correct column counter (the FP-control heart)
# ---------------------------------------------------------------------------

class TestColumnCount:
    def test_bordered_row(self):
        # | a | b | c | -> 3 columns
        assert _column_count("| a | b | c |") == 3

    def test_borderless_row(self):
        # Borderless rows are valid GFM and have the SAME column count.
        assert _column_count("a | b | c") == 3

    def test_single_column_with_text(self):
        assert _column_count("| only |") == 1

    def test_backtick_span_pipe_not_counted(self):
        # A | inside `...` is a literal, not a delimiter (GFM protects code
        # spans). This is the #10097 MGS-3 canonical case (`Crossover | Mutation`)
        # -- it must NOT inflate the column count.
        assert _column_count("| Scope | `Crossover | Mutation` | x |") == 3

    def test_escaped_pipe_not_counted(self):
        # \| is the GFM-correct literal pipe; the author did it right, it must
        # not be counted (Infer-4 cell[7] `P(S=T\|C=T)`).
        assert _column_count("| S | P(T\\|C) | note |") == 3

    def test_inline_math_pipe_not_counted(self):
        # A | inside $...$ is a LaTeX norm bar; cannot be escaped without
        # breaking the math, so it is excluded (non-actionable).
        assert _column_count("| $|x|$ | description |") == 2

    def test_currency_price_columns_not_col_mismatch(self):
        # Cost tables with $amount values are NOT inline math: the bare
        # `$[^$\n]*$` regex bridged `$15.00 | ~$` across the cell-delimiter
        # pipe, false-positive-ing every price column as COL_MISMATCH
        # (fleet-wide currency FP class, #10097). A KaTeX-faithful boundary
        # (closing $ not followed by an alnum) refuses to close at `$0.75`,
        # so the pipe counts normally -> 3 columns.
        assert _column_count("| OpenAI tts-1 | $15.00 | ~$0.75 |") == 3
        assert _column_count("| a | $1 | $2 | $3 |") == 4

    def test_currency_unit_bridged_span_keeps_delimiter(self):
        # A `$/1M tokens` UNIT differs from an amount: its `$` is preceded by
        # `(` and the next `$` is followed by `/`, both non-alnum, so the
        # KaTeX-faithful boundary DOES close the span -- across the cell
        # delimiter. The neutralized match must keep that pipe, else the header
        # counts one column short and every data row is flagged COL_MISMATCH
        # (measured on g1-genai's pricing tables, 2026-09-13).
        assert _column_count(
            "| Modèle | Input ($/1M tokens) | Output ($/1M tokens) |"
        ) == 3
        assert _column_count(
            "| Modèle | Input ($/1M tokens) | Output ($/1M tokens) | "
            "Vitesse | Précision |"
        ) == 5

    def test_multiple_backtick_spans(self):
        assert _column_count("| a | `b|c` | `d|e` |") == 3


# ---------------------------------------------------------------------------
# _has_delimiter_pipe / math-pipe exclusion -- the P(X|Y) false-positive guard
# ---------------------------------------------------------------------------

class TestHasDelimiterPipe:
    def test_real_table_row_has_delimiter_pipe(self):
        assert _has_delimiter_pipe("| a | b |") is True
        assert _has_delimiter_pipe("a | b | c") is True

    def test_conditional_probability_pipe_excluded(self):
        # ``P(X|Y)`` plain-text conditional notation: the pipe is a math bar,
        # not a delimiter. The dominant Probas false-positive source (#10097).
        assert _has_delimiter_pipe("- P(Cloudy | Rain=True) = **0.800**") is False
        assert _has_delimiter_pipe("calculez P(Sprinkler | Rain=True)") is False

    def test_big_o_set_notation_excluded(self):
        # ``O(|A| x |S|)`` complexity notation -- pipes are abs/norm bars.
        assert _has_delimiter_pipe("complexite O(|A| x |S|)") is False

    def test_inline_math_pipe_excluded(self):
        assert _has_delimiter_pipe("- $P(z_t | z_{t-1})$ transition") is False

    def test_table_row_with_conditional_in_cell_still_detected(self):
        # A real table cell may legitimately contain P(A|B); the OUTER cell
        # delimiters remain, so it is still a table row.
        assert _has_delimiter_pipe("| Var | P(A|B) | note |") is True

    def test_english_aside_still_has_delimiter_pipe(self):
        # "a | b" flowing prose is unchanged (still a candidate; the >=2-row
        # block rule handles it, not this guard).
        assert _has_delimiter_pipe("text a | text b") is True

    def test_list_item_abs_value_pipe_excluded(self):
        # A list item whose content holds a bare abs-value math pipe is NOT a
        # table row (GFM parses list items before tables). ``- |r| > 0.7`` is the
        # 7_Code_Interpreter Pearson-correlation FP that drove the c.198 #10221
        # retraction; ``|Z|`` / ``|z-score|`` are the QC-pairs-trading FPs flagged
        # independently by po-2024 c.72 (#10224). Three lanes hit this class.
        assert _has_delimiter_pipe("- |r| > 0.7 : Forte correlation") is False
        assert _has_delimiter_pipe("- **Entree**: |Z| > 2 + prediction ML") is False
        assert _has_delimiter_pipe("- Sortie quand |z-score| < 0.5") is False
        # Indented sub-list item + ordered-list marker are also list items.
        assert _has_delimiter_pipe("  - |r| < 0.3 : Faible") is False
        assert _has_delimiter_pipe("1. |z-score| < 2 : regime normal") is False

    def test_real_table_with_abs_value_cell_still_detected(self):
        # FALSIFIABILITY: a real table row whose cell legitimately contains an
        # abs-value (bordered with outer cell pipes) is still a table row -- the
        # list-marker guard only excludes lines that START with a marker.
        assert _has_delimiter_pipe("| |r| | description |") is True
        assert _has_delimiter_pipe("| seuil | |Z| | note |") is True


class TestMathPipeBlockExclusion:
    def test_consecutive_conditional_probs_not_a_table(self):
        # Two consecutive ``P(X|Y)`` exercise lines must NOT be mistaken for a
        # 2-row table block (was the #10097 Probas NO_BLANK false positive).
        lines = [
            "**Resultats** :",
            "- P(Cloudy | Rain=True) = **0.800** -- observationnel",
            "- P(Cloudy | do(Rain=True)) = **0.500** -- interventionnel",
        ]
        assert detect_md_table_syntax(lines) == []

    def test_conditional_probs_above_real_table_not_flagged(self):
        # A ``P(X|Y)`` line directly before a real table must not be treated as
        # the table's first row (no NO_BLANK_BEFORE on the real table's account,
        # and no spurious block merging).
        lines = [
            "",
            "| Algorithme | Usage |",
            "|---|---|",
            "| naive | P(C|X) bayesien |",
        ]
        f = detect_md_table_syntax(lines)
        # The table is clean (blank before, has sep); no finding expected.
        assert [x for x in f if x["pathology"] == "NO_BLANK_BEFORE"] == []

    def test_list_item_abs_value_block_not_a_table(self):
        # Three consecutive list items holding bare ``|r|`` abs-value pipes must
        # NOT be grouped as a 3-row table block (was the NO_SEP false positive on
        # 7_Code_Interpreter cell 36, the root cause of the c.198 #10221
        # retraction). The escape ``\|r\|`` was a visual no-op (renders identical
        # to ``|r|``) -- the real fix lives here, in the detector.
        lines = [
            "**Interpretation** :",
            "  - |r| > 0.7 : Forte correlation",
            "  - 0.3 < |r| < 0.7 : Correlation moderee",
            "  - |r| < 0.3 : Faible correlation",
        ]
        assert detect_md_table_syntax(lines) == []

    def test_real_table_following_list_items_still_detected(self):
        # FALSIFIABILITY: a genuine table (header + separator + data) that sits
        # after list items must still be detected -- the list-marker guard only
        # drops list-item lines from block membership, it does not blind the
        # detector to a real bordered table below them.
        lines = [
            "- intro bullet one",
            "- intro bullet two",
            "",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
        ]
        f = detect_md_table_syntax(lines)
        # The real table is clean (blank before it); no defect on its account,
        # and crucially the two intro list items are not flagged either.
        assert [x for x in f if x["pathology"] == "NO_SEP"] == []


class TestNavAndMetadataStripExcluded:
    """#15719: navigation / metadata strips are prose, never tables.

    Both classes were reported fleet-wide as ORPHAN_TABLE_ROW (29 nav + 5
    metadata findings on the 2026-09-12 scan). The epic contract says to kill
    them at the scanner source with positive/negative tests, never by inventing
    a header in the notebook that reported them.
    """

    def test_navigation_strip_excluded(self):
        # The dominant fleet form: a bold ``Navigation`` label, then links.
        assert _has_delimiter_pipe(
            "**Navigation** : [Index](README.md) | [Suivant >> ML-2](ML-2.ipynb)"
        ) is False
        # Space before the colon is optional; a bare ``Index`` word may be a cell.
        assert _has_delimiter_pipe(
            "**Navigation**: Index | [Suivant: Tweety-2-Basic-Logics →](Tweety-2.ipynb)"
        ) is False
        # Three-link variant with a code span in the link text.
        assert _has_delimiter_pipe(
            "**Navigation** : [`<< SW-9 JSONLD`](SW-9.ipynb) | [Index](README.md)"
            " | [SW-11 >>](SW-11.ipynb)"
        ) is False

    def test_bare_navigation_link_line_excluded(self):
        # QC-Py-Cloud footer: two links and no bold label.
        assert _has_delimiter_pipe(
            "[< Retour au sommaire](../README.md)"
            " | [Suivant : Risk Parity >](./QC-Py-Cloud-03-Risk-Parity.ipynb)"
        ) is False
        assert _has_delimiter_pipe(
            "[RL DQN <](./QC-Py-Cloud-10-RL-DQN-Trading.ipynb)"
            " | [Retour au sommaire](../README.md)"
        ) is False

    def test_metadata_strip_excluded(self):
        # ``**Durée estimée** : ... | **Prérequis** : ...``.
        assert _has_delimiter_pipe(
            "**Duree estimee** : ~2h (GPU sweep 104 combos)"
            " | **Prerequis** : PyTorch, panier"
        ) is False
        # Colon inside the bold (Claude-Code README form).
        assert _has_delimiter_pipe(
            "**Durée totale : 2h10** | [README des notebooks](notebooks/README.md)"
        ) is False

    def test_metadata_strip_with_an_unlisted_label_excluded(self):
        # #15850 residual, measured on ``GameTheory/LEAN_INVENTORY.md``: seven
        # ``**Compilation** : ... | **...**`` banners survived the label
        # whitelist. The colon before the first pipe is the property; the label
        # is not, so any bold label of the family is excluded.
        assert _has_delimiter_pipe(
            "**Compilation** : `lake build` — SUCCESS | **COMPLET : 0 sorry**"
        ) is False
        assert _has_delimiter_pipe(
            "**Compilation** : `lake build` — SUCCESS | voir README"
        ) is False
        # And a label nobody has written yet.
        assert _has_delimiter_pipe("**Build status** : green | **Tests** : 31/31") is False

    def test_borderless_row_with_unlisted_label_still_detected(self):
        # FALSIFIABILITY: generalising the label must NOT generalise away the
        # colon requirement -- a borderless row opening on a bold word with no
        # colon before the pipe is still a row.
        assert _has_delimiter_pipe("**Compilation** | 0 sorry") is True
        assert _has_delimiter_pipe("**Build status** | green") is True
        # A real table row keeps its leading cell pipe, whatever its label.
        assert _has_delimiter_pipe("| **Compilation** : x | y |") is True

    def test_bordered_row_starting_with_nav_label_still_detected(self):
        # FALSIFIABILITY: a real bordered row merely CONTAINING the label is a
        # row -- the guard anchors the bold label at line start, and a GFM table
        # row starts with its cell pipe.
        assert _has_delimiter_pipe("| **Navigation** : x | y |") is True

    def test_real_link_table_row_still_detected(self):
        # FALSIFIABILITY: a genuine link table keeps its outer cell pipes, so it
        # is not mistaken for a nav footer -- even with nav-looking link texts.
        assert _has_delimiter_pipe("| [a](a.md) | [b](b.md) |") is True
        assert _has_delimiter_pipe("| [Index](README.md) | [Back](b.md) |") is True

    def test_borderless_row_starting_with_metadata_word_still_detected(self):
        # FALSIFIABILITY: the metadata guard requires a colon BEFORE the first
        # pipe; a borderless row whose first cell opens with such a word is a
        # row and stays one.
        assert _has_delimiter_pipe("**Durée** | 2h") is True
        assert _has_delimiter_pipe("**Prérequis** | PyTorch") is True

    def test_navigation_strip_after_table_not_orphan(self):
        # End-to-end: the footer that follows every notebook's last table must
        # not be read as an orphan continuation row.
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "**Navigation** : [Index](README.md) | [Suivant >> X](x.ipynb)",
        ]
        assert not any(
            f["pathology"] == "ORPHAN_TABLE_ROW"
            for f in detect_md_table_syntax(lines)
        )

    def test_metadata_strip_after_table_not_orphan(self):
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "**Duree estimee** : ~2 min | **Prerequis** : pandas, numpy",
        ]
        assert not any(
            f["pathology"] == "ORPHAN_TABLE_ROW"
            for f in detect_md_table_syntax(lines)
        )

    def test_unlisted_metadata_label_after_table_not_orphan(self):
        # The measured #15850 residual, end to end: the seven
        # ``LEAN_INVENTORY.md`` banners are ORPHAN_TABLE_ROW findings that a
        # whitelist could not reach.
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "**Compilation** : `lake build` — SUCCESS | **COMPLET : 0 sorry**",
        ]
        assert not any(
            f["pathology"] == "ORPHAN_TABLE_ROW"
            for f in detect_md_table_syntax(lines)
        )

    def test_real_orphan_after_nav_strip_still_flagged(self):
        # FALSIFIABILITY: skipping the nav strip must not blind the lookahead --
        # a genuine orphan further down is still reported.
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "**Navigation** : [Index](README.md) | [Suivant >> X](x.ipynb)",
            "",
            "| 3 | 4 |",
        ]
        assert any(
            f["pathology"] == "ORPHAN_TABLE_ROW" and f["line"] == 7
            for f in detect_md_table_syntax(lines)
        ), f"expected ORPHAN_TABLE_ROW at L7, got {detect_md_table_syntax(lines)}"


# ---------------------------------------------------------------------------
# detect_md_table_syntax -- the 4 pathologies (positive + clean)
# ---------------------------------------------------------------------------

class TestDetectColMismatch:
    def test_bare_pipe_in_cell_flagged(self):
        # A BARE unescaped | in a cell -> genuine phantom column (true positive).
        lines = [
            "| a | b | c |",
            "|---|---|---|",
            "| 1 | x | y z | extra |",  # 4 cols vs 3
        ]
        f = detect_md_table_syntax(lines)
        p = [x for x in f if x["pathology"] == "COL_MISMATCH"]
        assert len(p) == 1
        assert p[0]["line"] == 3

    def test_backtick_pipe_not_flagged(self):
        # The MGS-3 canonical case: backtick-protected pipe renders fine, must
        # NOT be flagged (the #10097 preliminary sample miscounted it).
        lines = [
            "| Strat | Valeur | Note |",
            "|------|--------|------|",
            "| Scope | `Crossover | Mutation` | ok |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "COL_MISMATCH"] == []

    def test_escaped_pipe_not_flagged(self):
        lines = [
            "| Var | CPT |",
            "|-----|-----|",
            "| S | P(T\\|C) |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "COL_MISMATCH"] == []

    def test_borderless_data_row_not_flagged(self):
        # Header bordered, data borderless -> same 3 logical columns, NOT a
        # mismatch (valid GFM).
        lines = [
            "| a | b | c |",
            "|---|---|---|",
            "1 | 2 | 3",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "COL_MISMATCH"] == []

    def test_currency_price_table_not_flagged(self):
        # A real cost/comparison table whose cells hold $amount values must
        # NOT be flagged COL_MISMATCH. The bare `$[^$\n]*$` math regex used to
        # bridge two currency cells across the delimiter pipe (fleet-wide FP
        # on every price column, #10097). After the KaTeX-boundary fix the
        # pipes count normally and the table is clean.
        lines = [
            "| Modele | Cout / 1M caracteres | Cout / 1 heure narration |",
            "|--------|---------------------|-------------------------|",
            "| OpenAI tts-1 | $15.00 | ~$0.75 |",
            "| OpenAI tts-1-hd | $30.00 | ~$1.50 |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "COL_MISMATCH"] == []


class TestDetectCodeSpanPipe:
    """CODE_SPAN_PIPE (raffinement #10097, cas 2.8c) : un ``|`` brut dans un code
    span au sein d'une ligne de table reconnue. Le compte logique de colonnes
    (COL_MISMATCH) l'exclut -- mais le renderer notebook (notebooks.github.com)
    decoupe les cellules sur le ``|`` SANS proteger les code spans, donc une ligne
    comme ``P[|emp-true|>eps]`` derive de l'en-tete et fait tomber toute la table
    en paragraphe. Echapper en ``\\|`` est sur sur tous les renderers."""

    def test_bare_pipe_in_code_span_flagged(self):
        # Cas MLC-08c-Borne-Temoin-Concentration-Python cell[12] (#12220) : P[|emp-true|>eps]
        # dans des backticks casse la mise en page de la table cote notebook.
        lines = [
            "| Triptyque | Borne | Concentration |",
            "|-----------|-------|---------------|",
            "| Hoeffding | `P[|emp-true|>eps] <= 2e` | `O(1/sqrt(n))` |",
        ]
        f = detect_md_table_syntax(lines)
        p = [x for x in f if x["pathology"] == "CODE_SPAN_PIPE"]
        assert len(p) == 1, f"got {f}"
        assert p[0]["line"] == 3
        # Ce n'est PAS un COL_MISMATCH : le compte logique reste a 3 colonnes.
        assert [x for x in f if x["pathology"] == "COL_MISMATCH"] == []

    def test_escaped_pipe_in_code_span_not_flagged(self):
        # \\| dans un code span est deja sur sur tous les renderers -> pas flagge.
        lines = [
            "| a | b |",
            "|---|---|",
            "| x | `a\\|b` |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "CODE_SPAN_PIPE"] == []

    def test_clean_table_no_code_span_pipe(self):
        lines = [
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "CODE_SPAN_PIPE"] == []

    def test_mgs3_crossover_mutation_now_advisory_flagged(self):
        # Echantillon canonique #10097 (MGS-3, `Crossover | Mutation` protege par
        # backticks) : toujours AUCUN COL_MISMATCH sur le compte logique, mais il
        # est desormais signale en CODE_SPAN_PIPE advisoire -- le renderer notebook
        # ne protege pas les code spans, echapper en \\| est le fix portable.
        lines = [
            "| Strat | Valeur | Note |",
            "|------|--------|------|",
            "| Scope | `Crossover | Mutation` | ok |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "COL_MISMATCH"] == []
        assert [x for x in f if x["pathology"] == "CODE_SPAN_PIPE"] != []


class TestDetectMathSpanPipe:
    """MATH_SPAN_PIPE: raw absolute-value bars break notebook table rendering."""

    def test_raw_pipe_in_math_span_flagged_for_notebooks(self):
        lines = [
            "| Objet | Definition | Mesure |",
            "|---|---|---|",
            "| $r$ | rapport $|F_B| / |A|$ | ratio |",
        ]
        findings = detect_md_table_syntax(
            lines, detect_math_span_pipes=True)
        math_findings = [
            item for item in findings
            if item["pathology"] == "MATH_SPAN_PIPE"
        ]
        assert len(math_findings) == 1
        assert math_findings[0]["line"] == 3
        assert [
            item for item in findings
            if item["pathology"] == "COL_MISMATCH"
        ] == []

    def test_pipe_free_latex_not_flagged(self):
        lines = [
            "| Objet | Definition | Mesure |",
            "|---|---|---|",
            "| $r$ | rapport $\\lvert F_B\\rvert / \\lvert A\\rvert$ | ratio |",
        ]
        findings = detect_md_table_syntax(
            lines, detect_math_span_pipes=True)
        assert [
            item for item in findings
            if item["pathology"] == "MATH_SPAN_PIPE"
        ] == []

    def test_detail_recipe_cannot_produce_broken_latex(self):
        """The `detail` IS the product here: the CLI prints it (main()), the
        grain reads it, and it can rewrite a document on that reading alone --
        without ever consulting the payload.

        It advertised ``\\lvert``/``\\rvert`` with no spacing rule, and named
        no operator for a conditional. Both grains that met this pathology
        followed it literally and emitted a control word glued to the next
        letter (absorbed, command undefined) where a ``\\mid`` was meant:
        ``Planners-12-LOOP-Python.ipynb`` (#15958), ``Search-01-StateSpace-Python.ipynb``
        (#15965). Those two defects are what this guards -- not the detector,
        which has never read LaTeX.
        """
        lines = [
            "| Objet | Definition | Mesure |",
            "|---|---|---|",
            "| $r$ | rapport $|F_B| / |A|$ | ratio |",
        ]
        findings = detect_md_table_syntax(
            lines, detect_math_span_pipes=True)
        detail = [
            item for item in findings
            if item["pathology"] == "MATH_SPAN_PIPE"
        ][0]["detail"]
        assert "\\mid" in detail          # the conditional case is named
        assert "espac" in detail          # the spacing rule is stated

    def test_currency_columns_not_flagged(self):
        lines = [
            "| Modele | Cout | Estimation |",
            "|---|---|---|",
            "| OpenAI tts-1 | $15.00 | ~$0.75 |",
        ]
        findings = detect_md_table_syntax(
            lines, detect_math_span_pipes=True)
        assert [
            item for item in findings
            if item["pathology"] == "MATH_SPAN_PIPE"
        ] == []

    def test_currency_header_not_flagged(self):
        lines = [
            "| Modele | Input ($/1M tokens) | Output ($/1M tokens) |",
            "|---|---|---|",
            "| local | 0 | 0 |",
        ]
        findings = detect_md_table_syntax(
            lines, detect_math_span_pipes=True)
        assert [
            item for item in findings
            if item["pathology"] == "MATH_SPAN_PIPE"
        ] == []

    def test_escaped_math_pipe_not_flagged(self):
        lines = [
            "| Objet | Definition |",
            "|---|---|",
            "| politique | $\\pi(a\\|s)$ |",
        ]
        findings = detect_md_table_syntax(
            lines, detect_math_span_pipes=True)
        assert [
            item for item in findings
            if item["pathology"] == "MATH_SPAN_PIPE"
        ] == []

    def test_regular_markdown_scope_stays_clean(self, tmp_path):
        path = tmp_path / "table.md"
        path.write_text(
            "| Objet | Definition | Mesure |\n"
            "|---|---|---|\n"
            "| $r$ | rapport $|F_B| / |A|$ | ratio |\n",
            encoding="utf-8",
        )
        result = scan_markdown(path)
        assert [
            item for item in result["findings"]
            if item["pathology"] == "MATH_SPAN_PIPE"
        ] == []

    def test_notebook_scope_reports_math_pipe(self, tmp_path):
        path = tmp_path / "table.ipynb"
        path.write_text(json.dumps({
            "cells": [{
                "cell_type": "markdown",
                "metadata": {},
                "source": [
                    "| Objet | Definition | Mesure |\n",
                    "|---|---|---|\n",
                    "| $r$ | rapport $|F_B| / |A|$ | ratio |\n",
                ],
            }],
            "metadata": {},
            "nbformat": 4,
            "nbformat_minor": 5,
        }), encoding="utf-8")
        result = scan_notebook(path)
        findings = [
            item for item in result["findings"]
            if item["pathology"] == "MATH_SPAN_PIPE"
        ]
        assert len(findings) == 1
        assert findings[0]["cell_index"] == 0
        assert findings[0]["line"] == 3


class TestDetectNoSep:
    def test_three_pipe_lines_no_sep_flagged(self):
        # 3+ pipe-lines, no |---| separator -> GFM renders as <pre>, not a table.
        lines = [
            "Some prose.",
            "",
            "| a | b |",
            "| 1 | 2 |",
            "| 3 | 4 |",
        ]
        f = detect_md_table_syntax(lines)
        p = [x for x in f if x["pathology"] == "NO_SEP"]
        assert len(p) == 1

    def test_valid_table_not_no_sep(self):
        lines = [
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "NO_SEP"] == []

    def test_two_pipe_lines_not_flagged(self):
        # A stray 2-line pipe snippet is not meant to be a table (3-line floor).
        lines = [
            "text a | text b",
            "more | stuff",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "NO_SEP"] == []


class TestBlockquoteTableNotFalsePositive:
    """FP classe #10097 (po-2023 c.189) : table GFM valide enveloppee dans un
    blockquote. Chaque ligne porte un prefixe ``>`` ; la ligne separateur
    ``> |---|---|`` est un separateur GFM VALIDE, mais ``SEP_ROW_RE`` (``^\\s*``)
    ne matchait pas le ``>`` -> faux NO_SEP. Cas fondateur : ICT-0-Annexe."""

    def test_blockquote_table_not_no_sep(self):
        # Table blockquote complete : header + separateur + 2 data, toutes prefixees `> `.
        # Le separateur `> |---|---|` doit etre reconnu -> pas de NO_SEP.
        lines = [
            "> | Pattern original | Restaure en |",
            "> |---|---|---|",
            "> | `\\text{X}*_\\text{Y}` | `\\text{X}_\\text{Y}` | 4 |",
            "> | `\\min*` | `\\min_*` | 2 |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "NO_SEP"] == [], (
            f"blockquote table with valid `> |---|` separator must not be NO_SEP, "
            f"got {[x for x in f if x['pathology'] == 'NO_SEP']}")

    def test_blockquote_sep_row_regex_match(self):
        # Test unitaire du regex : la ligne separateur blockquote matche SEP_ROW_RE.
        assert SEP_ROW_RE.match("> |---|---|---|")
        assert SEP_ROW_RE.match("> |:---:|---:|")
        assert SEP_ROW_RE.match("> ---|---|---")
        # Un separateur SANS blockquote matche toujours (regression guard).
        assert SEP_ROW_RE.match("|---|---|---|")
        assert SEP_ROW_RE.match("  |---|---|")

    def test_blockquote_table_no_col_mismatch(self):
        # La table blockquote est bien formee (3 colonnes logiques) -> pas de
        # COL_MISMATCH non plus. (Le prefixe `> ` ajoute une "cellule" fantome a
        # toutes les lignes de maniere CONSISTANTE, donc la detection de mismatch
        # header-vs-data reste correcte.)
        lines = [
            "> | a | b | c |",
            "> |---|---|---|",
            "> | 1 | 2 | 3 |",
            "> | 4 | 5 | 6 |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "NO_SEP"] == []
        assert [x for x in f if x["pathology"] == "COL_MISMATCH"] == []

    def test_blockquote_table_real_col_mismatch_still_flagged(self):
        # Falsifiabilite : si une ligne blockquote a un vrai drift de pipes (5 au
        # lieu de 3), COL_MISMATCH DOIT etre flagge -- le fix blockquote ne masque
        # pas les vrais defauts.
        lines = [
            "> | a | b | c |",
            "> |---|---|---|",
            "> | 1 | 2 | 3 | extra | extra2 |",
        ]
        f = detect_md_table_syntax(lines)
        cm = [x for x in f if x["pathology"] == "COL_MISMATCH"]
        assert len(cm) >= 1, (
            f"a real pipe-drift row in a blockquote table must still be flagged, "
            f"got {f}")


class TestDetectNoBlankBefore:
    def test_prose_directly_before_table_flagged(self):
        lines = [
            "This is a paragraph with no trailing blank.",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
        ]
        f = detect_md_table_syntax(lines)
        p = [x for x in f if x["pathology"] == "NO_BLANK_BEFORE"]
        assert len(p) == 1

    def test_blank_before_table_not_flagged(self):
        lines = [
            "Paragraph.",
            "",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "NO_BLANK_BEFORE"] == []

    def test_heading_before_table_not_flagged(self):
        # A heading directly above a table is valid (no blank needed).
        lines = [
            "### Results",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "NO_BLANK_BEFORE"] == []


class TestDetectNoBlankAfter:
    def test_prose_directly_after_table_flagged(self):
        lines = [
            "",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
            "Trailing paragraph glued to the table.",
        ]
        f = detect_md_table_syntax(lines)
        p = [x for x in f if x["pathology"] == "NO_BLANK_AFTER"]
        assert len(p) == 1

    def test_blank_after_table_not_flagged(self):
        lines = [
            "",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "Paragraph.",
        ]
        f = detect_md_table_syntax(lines)
        assert [x for x in f if x["pathology"] == "NO_BLANK_AFTER"] == []


class TestDetectClean:
    def test_clean_table_no_findings(self):
        lines = [
            "Intro.",
            "",
            "| a | b | c |",
            "|---|---|---|",
            "| 1 | 2 | 3 |",
            "| 4 | 5 | 6 |",
            "",
            "Outro.",
        ]
        assert detect_md_table_syntax(lines) == []

    def test_no_tables_no_findings(self):
        assert detect_md_table_syntax(["plain text", "no pipes here", ""]) == []


# ---------------------------------------------------------------------------
# _find_table_blocks -- fence awareness
# ---------------------------------------------------------------------------

class TestFindTableBlocks:
    def test_pipe_in_code_fence_ignored(self):
        # Pipes inside a ``` block are code, not table rows.
        lines = [
            "```",
            "| not | a | table |",
            "| 1 | 2 | 3 |",
            "| 4 | 5 | 6 |",
            "```",
        ]
        blocks = _find_table_blocks(lines)
        assert blocks == []

    def test_real_table_block_found(self):
        lines = [
            "",
            "| a | b |",
            "|---|---|",
            "| 1 | 2 |",
        ]
        blocks = _find_table_blocks(lines)
        assert len(blocks) == 1
        assert blocks[0]["has_sep"] is True


# ---------------------------------------------------------------------------
# ORPHAN_TABLE_ROW -- fence awareness (c.773, po-2025 adjoint FP on #13843)
# ---------------------------------------------------------------------------

class TestOrphanTableRowFenceAware:
    def test_orphan_after_prose_break_still_flagged(self):
        # Nominal positive case: a pipe-line after an image/italic break IS an
        # orphan (c.770/c.771 contract). Fix must NOT regress this.
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "*Figure extraite de foo.png*",
            "",
            "| 3 | 4 |",
        ]
        findings = detect_md_table_syntax(lines)
        assert any(
            f["pathology"] == "ORPHAN_TABLE_ROW" and f["line"] == 7
            for f in findings
        ), f"expected ORPHAN_TABLE_ROW at L7, got {findings}"

    def test_orphan_in_bash_fence_skipped(self):
        # The c.773 finding: a pipe-line inside a ```bash``` block (e.g. a
        # pipeline `cat ... | grep ... | wc -l`) is code, not a table
        # continuation. Must NOT be flagged as ORPHAN_TABLE_ROW.
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "```bash",
            "cat data.txt | grep foo | wc -l",
            "```",
            "",
            "| 3 | 4 |",  # this IS an orphan (after the fence)
        ]
        findings = detect_md_table_syntax(lines)
        # Only the L9 orphan is reported; L6 fence line is silently skipped.
        orphan_lines = [f["line"] for f in findings if f["pathology"] == "ORPHAN_TABLE_ROW"]
        assert orphan_lines == [9], (
            f"expected only orphan at L9 (fence L6 must be skipped), got {orphan_lines}"
        )

    def test_orphan_blocked_by_heading(self):
        # A heading between the table and the candidate orphan means a NEW
        # section; the pipe-line that follows starts a new table, not an
        # orphan continuation. Pre-existing guard (c.771 HEADING_RE), kept.
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "### Strate 1",
            "| Document | Contenu |",  # start of a new table, not orphan
        ]
        findings = detect_md_table_syntax(lines)
        assert not any(
            f["pathology"] == "ORPHAN_TABLE_ROW" for f in findings
        ), f"heading must break orphan scan, got {findings}"

    def test_orphan_blocked_by_redeclared_header(self):
        # If the candidate is itself followed by a separator row, it is the
        # start of a NEW table -- pre-existing guard (c.771 SEP_ROW_RE), kept.
        lines = [
            "| A | B |",
            "|---|---|",
            "| 1 | 2 |",
            "",
            "| X | Y |",      # new table starts here
            "|---|---|",
            "| 9 | 9 |",
        ]
        findings = detect_md_table_syntax(lines)
        assert not any(
            f["pathology"] == "ORPHAN_TABLE_ROW" for f in findings
        ), f"redeclared header must break orphan scan, got {findings}"


# ---------------------------------------------------------------------------
# Notebook / markdown walkers
# ---------------------------------------------------------------------------

def _write_nb(path, cells):
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {"cells": cells, "metadata": {"kernelspec": {"name": "python3"}},
          "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb), encoding="utf-8")


class TestScanNotebook:
    def test_finds_defect_in_markdown_cell(self, tmp_path):
        p = tmp_path / "nb.ipynb"
        _write_nb(p, [
            {"cell_type": "markdown", "source": [
                "| a | b |\n",
                "|---|---|\n",
                "| 1 | x | y |\n",  # COL_MISMATCH
            ]},
            {"cell_type": "code", "source": ["print('hi')"], "outputs": [],
             "execution_count": 1},
        ])
        r = scan_notebook(str(p))
        assert r["error"] is None
        assert len(r["findings"]) == 1
        assert r["findings"][0]["cell_index"] == 0
        assert r["findings"][0]["pathology"] == "COL_MISMATCH"

    def test_code_cell_not_scanned(self, tmp_path):
        p = tmp_path / "nb.ipynb"
        _write_nb(p, [
            {"cell_type": "code", "source": [
                "# | a | b |\n",
                "# | 1 | 2 | 3 | extra |\n",
            ], "outputs": [], "execution_count": 1},
        ])
        r = scan_notebook(str(p))
        assert r["findings"] == []

    def test_unreadable_notebook_returns_error(self, tmp_path):
        p = tmp_path / "broken.ipynb"
        p.write_text("{ not json", encoding="utf-8")
        r = scan_notebook(str(p))
        assert r["error"] is not None
        assert r["findings"] == []


class TestScanMarkdown:
    def test_finds_no_blank_before(self, tmp_path):
        p = tmp_path / "doc.md"
        p.write_text("Prose line.\n| a | b |\n|---|---|\n| 1 | 2 |\n",
                     encoding="utf-8")
        r = scan_markdown(str(p))
        assert r["error"] is None
        assert any(x["pathology"] == "NO_BLANK_BEFORE" for x in r["findings"])

    def test_clean_markdown(self, tmp_path):
        p = tmp_path / "doc.md"
        p.write_text("Intro.\n\n| a | b |\n|---|---|\n| 1 | 2 |\n\nOutro.\n",
                     encoding="utf-8")
        assert scan_markdown(str(p))["findings"] == []


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

class TestCli:
    def test_json_output_shape(self, tmp_path, capsys):
        p = tmp_path / "doc.md"
        p.write_text("Prose.\n| a | b |\n|---|---|\n| 1 | x | y |\n",
                     encoding="utf-8")
        rc = main([str(p), "--json"])
        out = json.loads(capsys.readouterr().out)
        assert rc == 0  # no --check -> always 0 on success
        assert out["total_findings"] >= 1
        assert out["files"][0]["path"] == str(p)

    def test_check_exits_one_on_finding(self, tmp_path):
        p = tmp_path / "doc.md"
        p.write_text("Prose.\n| a | b |\n|---|---|\n| 1 | x | y |\n",
                     encoding="utf-8")
        assert main([str(p), "--check"]) == 1

    def test_check_exits_zero_on_clean(self, tmp_path):
        p = tmp_path / "doc.md"
        p.write_text("Intro.\n\n| a | b |\n|---|---|\n| 1 | 2 |\n",
                     encoding="utf-8")
        assert main([str(p), "--check"]) == 0

    def test_empty_scan_exits_two(self, tmp_path):
        # A directory with no .ipynb/.md -> exit 2 (vacuous-zero guard).
        assert main([str(tmp_path)]) == 2

    def test_missing_path_exits_two(self):
        assert main(["definitely_does_not_exist_xyz123/"]) == 2


# ---------------------------------------------------------------------------
# _is_out_of_scope -- out-of-scope zone exclusion (#10097 re-measure)
# ---------------------------------------------------------------------------

class TestOutOfScopeExclusion:
    """The scanner excludes committed-transcript / generated-report / artefact
    zones by default (#10097: ~73% of the raw count is journal noise). Lock the
    classifier so a future refactor cannot silently re-include them."""

    def test_roo_code_corrections_transcript_excluded(self):
        # A committed Roo agent task transcript under Roo-Code/Corrections/.
        p = "MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/Corrections/roo_task.md"
        excluded, reason = _is_out_of_scope(p)
        assert excluded is True
        assert "transcript" in reason

    def test_argumentum_generated_report_excluded(self):
        p = "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentum/Documentation/Git_Archeology_Report.md"
        excluded, reason = _is_out_of_scope(p)
        assert excluded is True
        assert "generated report" in reason

    def test_output_ipynb_artefact_excluded(self):
        p = "MyIA.AI.Notebooks/Search/Part1-Foundations/03_Search_output.ipynb"
        excluded, reason = _is_out_of_scope(p)
        assert excluded is True
        assert "artefact" in reason

    def test_pedagogical_notebook_not_excluded(self):
        # A genuine teaching notebook must NOT be excluded.
        p = "MyIA.AI.Notebooks/QuantConnect/projects/QC-Py-28-Market-Regime-Detection.ipynb"
        assert _is_out_of_scope(p) == (False, None)

    def test_regular_markdown_not_excluded(self):
        p = "MyIA.AI.Notebooks/GameTheory/README.md"
        assert _is_out_of_scope(p) == (False, None)

    def test_roo_code_but_not_corrections_not_excluded(self):
        # Roo-Code content OUTSIDE Corrections is real authored prose -- keep it.
        p = "MyIA.AI.Notebooks/GenAI/Vibe-Coding/Roo-Code/03-assistant-pro/doc.md"
        assert _is_out_of_scope(p) == (False, None)

    def test_iter_targets_excludes_by_default(self, tmp_path):
        # Build a fake Corrections transcript + a real notebook, confirm the
        # transcript is dropped from the default walk but kept under --include-all.
        roo = tmp_path / "GenAI/Vibe-Coding/Roo-Code/Corrections"
        roo.mkdir(parents=True)
        (roo / "transcript.md").write_text("| a |\n|---|\n| 1 |\n", encoding="utf-8")
        nb_dir = tmp_path / "Search/Part1-Foundations"
        nb_dir.mkdir(parents=True)
        (nb_dir / "real.ipynb").write_text("{}", encoding="utf-8")

        default = list(iter_targets([str(tmp_path)]))
        full = list(iter_targets([str(tmp_path)], include_all=True))
        assert any("transcript.md" in t for t in full)
        assert not any("transcript.md" in t for t in default)
        assert any("real.ipynb" in t for t in default)

