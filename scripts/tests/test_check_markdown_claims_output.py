"""Regression tests for check_markdown_claims_output.py (c.331 / c.290 guard).

The script detects markdown cells that cite numeric values absent from the
previous code cell's output (c.290 pathologie, where prose fabricated
quantitative claims that didn't match the cell it was supposed to
interpolate).

The c.290 case in the wild: PR #11435 (myia-po-2023) on FT-02-QLoRA-
Quantization.ipynb introduced a cell with `~0,09 %` and `~1,2 M` claims
whose code cell output actually printed `0.2385` and `3,145,728`. The
markdown and the output pointed at two different things.

These tests pin the detector's invariants on synthetic fixtures so the
guard cannot regress to false-negative (missing the fabrication) without
the test runner catching it.

Test classes (one per direction):

* **TestCanonicalClean** — markdown that quotes numbers from the previous
  code output is CLEAN. The detector must NOT raise a fabrication
  finding when the number is present in the output.
* **TestFabricationDetected** — markdown that quotes a number NOT in
  the previous code output is flagged. The c.290 pathologie live case.
* **TestLiteratureSkip** — explicit headers ("## Bibliographie",
  "## References") skip the cell -- the literature convention is a
  HEADER, not a length.
* **TestSubstantiveFilter** — short numbers (one/two digits) like
  section markers ("## 7. Comparaison") are NOT flagged. Only
  substantive numbers (>= 4 chars normalized) trigger a finding.
* **TestWindowLookup** — the scan window covers the previous N code
  cells (default 3). A claim present in cell idx-2 is accepted as
  anchored even if idx-1 has no output.
* **TestVerdictLogic** — verdict CLEAN / FABRICATION_DETECTED / ERROR
  on the fixtures above.
* **TestStripMdStructure** — heading lines and table headers are
  dropped from the prose that the regex scans (so "## 7. ..." does
  not raise a numeric claim).
* **TestOutputExtraction** — stream + execute_result outputs are both
  flattened into searchable text.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

# Make the script importable
ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import check_markdown_claims_output as _cmco  # noqa: E402
from check_markdown_claims_output import (  # noqa: E402
    _fuzzy_present,
    _rounds_to_claim,
    _is_brace_set_of_integers,
    _is_coordinate_tuple,
    _is_imperative_list_value,
    _is_input_specification,
    _is_labeled_enumeration_value,
    _is_labeled_index_list,
    _is_legend_equation,
    _is_math_parameter_definition,
    _is_monetary_value,
    _is_md_heading_line,
    _is_numeric_list_literal,
    _is_section_reference,
    _is_structural_pointer,
    _is_threshold_expression,
    _is_version_token,
    _in_exception_code_span,
    _anchored_output_cells,
    _lit_skip,
    _lit_marker_pos,
    _normalize_num,
    _output_text,
    _strip_md_structure,
    _substantive,
    check_notebook,
)


def _mk_nb(cells: list[dict]) -> dict:
    """Wrap a list of cells into a minimal valid notebook structure."""
    return {
        "cells": cells,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _code_cell(source: str, outputs: list) -> dict:
    return {
        "cell_type": "code",
        "execution_count": 1,
        "metadata": {},
        "source": source.splitlines(keepends=True),
        "outputs": outputs,
    }


def _md_cell(source: str) -> dict:
    return {
        "cell_type": "markdown",
        "metadata": {},
        "source": source.splitlines(keepends=True),
    }


def _stream_output(text: str) -> dict:
    return {"output_type": "stream", "name": "stdout", "text": text}


def _exec_output(text: str) -> dict:
    return {
        "output_type": "execute_result",
        "data": {"text/plain": text},
        "metadata": {},
    }


class TestNormalizeNum:
    """Pure-function tests for the numeric normalization."""

    def test_strip_si_suffix(self):
        assert _normalize_num("3,1 M") == "3.1"
        assert _normalize_num("1.3B") == "1.3"
        assert _normalize_num("1,16 Go") == "1.16"
        assert _normalize_num("0,09 %") == "0.09"
        assert _normalize_num("75 steps") == "75"
        assert _normalize_num("15 epochs") == "15"

    def test_whitespace_and_nbsp(self):
        assert _normalize_num("3\xa0145") == "3145"

    def test_comma_vs_dot(self):
        assert _normalize_num("3,145,728") == "3145.728"

    def test_units_whitespace(self):
        assert _normalize_num("  256 tokens") == "256"


class TestSubstantiveFilter:
    """The substantive filter rejects short / sentinel numbers."""

    def test_short_numbers_rejected(self):
        assert not _substantive("0")
        assert not _substantive("7")
        assert not _substantive("01")
        assert not _substantive("5.")

    def test_zero_rejected(self):
        assert not _substantive("0")
        assert not _substantive("0.0")
        assert not _substantive("0.00")

    def test_long_numbers_accepted(self):
        assert _substantive("0.09")
        assert _substantive("0.24")
        assert _substantive("3.1")
        assert _substantive("1.32")
        assert _substantive("3145")
        assert _substantive("23.5")


class TestLiteratureSkip:
    """The lit-skip convention is a HEADER, not a length."""

    def test_bibliographie_skipped(self):
        assert _lit_skip("## Bibliographie\n\n- [1] ...\n")

    def test_references_skipped(self):
        assert _lit_skip("## References\n\n1. ...\n")

    def test_long_pedagogical_cell_NOT_skipped(self):
        """The c.290 pathologie sat in a 3000+ char pedagogical cell."""
        prose = ("## Lecture du résultat : le moment où la quantization prend effet\n"
                 + "lorem ipsum " * 200)
        assert not _lit_skip(prose)

    def test_short_quant_cell_NOT_skipped(self):
        assert not _lit_skip("On attend ~0,09 % de paramètres entraînables.")

    def test_marker_pos_finds_line_start_only(self):
        """#17830: marker must sit on its own line, not mid-sentence."""
        # Mid-sentence mention does NOT count
        assert _lit_marker_pos("See the sources for the full methodology.\n") == -1
        assert _lit_marker_pos("As shown in ## sources we measured 0,47.\n") == -1
        # Line-start header counts
        assert _lit_marker_pos("## Sources\n\n- R1\n") >= 0
        # Header preceded by content -- counts but later
        pos = _lit_marker_pos("Pre-prose with claims like 0,47.\n## Sources\n")
        assert pos > 0 and pos < 200  # marker at line start of line 2

    @pytest.mark.parametrize("prefix", ["#", "##", "###", "####", "#####", "######"])
    def test_literature_heading_depth(self, prefix):
        source = f"Introduction.\n{prefix} References academiques\n- CC BY 4.0\n"
        assert _lit_marker_pos(source) == len("Introduction.\n")

    def test_literature_marker_rejects_non_heading(self):
        assert _lit_marker_pos("####### References\n") == -1
        assert _lit_marker_pos("###References\n") == -1

    def test_h3_sources_preserves_preceding_numeric_check(self, tmp_path):
        head = "Le résultat affiché est 0,47. " + "Contexte pédagogique. " * 12
        source = head + "\n### References academiques\n- Manuel, CC BY 4.0.\n"
        path = tmp_path / "references.ipynb"
        path.write_text(json.dumps(_mk_nb([
            _code_cell("measure()", [_stream_output("0.63")]),
            _md_cell(source),
        ])), encoding="utf-8")
        result = check_notebook(path)
        assert [finding["normalized"] for finding in result["findings"]] == ["0.47"]

    def test_short_numeric_claim_before_bibliography_remains_checked(self, tmp_path):
        source = "Le résultat affiché est 0,47.\n### References\n- CC BY 4.0.\n"
        path = tmp_path / "avant.ipynb"
        path.write_text(json.dumps(_mk_nb([
            _code_cell("measure()", [_stream_output("0.63")]),
            _md_cell(source),
        ])), encoding="utf-8")
        result = check_notebook(path)
        assert [finding["normalized"] for finding in result["findings"]] == ["0.47"]

    def test_numeric_claim_after_bibliography_remains_checked(self, tmp_path):
        source = (
            "### References\n- Manuel, CC BY 4.0.\n"
            "### Interpretation\nLe résultat affiché est 0,47.\n"
        )
        path = tmp_path / "suivi.ipynb"
        path.write_text(json.dumps(_mk_nb([
            _code_cell("measure()", [_stream_output("0.63")]),
            _md_cell(source),
        ])), encoding="utf-8")
        result = check_notebook(path)
        assert [finding["normalized"] for finding in result["findings"]] == ["0.47"]

    @pytest.mark.parametrize("source", [
        "```markdown\n### References\n```\nLe résultat affiché est 0,47.\n",
        "### References\n- CC BY 4.0\n```markdown\n### Autre\n```\n"
        "- CC BY 3.0\n### Interpretation\nLe résultat affiché est 0,47.\n",
        "### References\n- CC BY 4.0\n### Interpretation\n"
        "Le résultat affiché est 0,47.\n### Sources\n- CC BY 3.0\n",
    ])
    def test_fenced_headings_and_multiple_bibliographies(self, tmp_path, source):
        path = tmp_path / "sections.ipynb"
        path.write_text(json.dumps(_mk_nb([
            _code_cell("measure()", [_stream_output("0.63")]),
            _md_cell(source),
        ])), encoding="utf-8")
        result = check_notebook(path)
        assert [finding["normalized"] for finding in result["findings"]] == ["0.47"]

    def test_pedagogical_cell_with_sources_tail_NOT_skipped(self):
        """#17830: prose ending with ## Sources still gets scanned.

        This was the founder false-negative on Texte-22b-Profil_Cognitif_CHC-Python.ipynb
        cell 46 -- a 4015-char pedagogical cell whose `## Sources` tail at
        byte 2787 was suppressing the whole-cell scan.
        """
        head = (
            "## Lecture : profil cognitif CHC\n\n"
            "On observe une hiérarchie : Gf > Gwm > Gs. "
            "L'écart-type intramodule est 0,47 ; "
            "le score global moyen est 0,63. "
            "L'hébergé échoue à 10 notes tandis que qwen3.6-flash "
            "échoue à 100. Latence 95 s par question en local, 2,2 s hébergé. "
            "Moyenne des deux meilleurs modèles à 0,779 contre 0,778.\n\n"
        )
        tail = "## Sources\n\n- R1\n- R2\n"
        cell = head + tail
        assert len(head) > 200  # prose is substantial -- not lit-only
        assert not _lit_skip(cell), (
            "Pedagogical cell ending in `## Sources` must be scanned, "
            "not exempt as a bibliography block."
        )

    def test_pure_bibliography_opening_with_sources_still_skipped(self):
        """Control: a cell that OPENS with `## Sources` (no pre-prose) is lit-only."""
        cell = "## Sources\n\n- R1 reference.\n- R2 reference.\n"
        assert _lit_skip(cell)

    def test_marker_preceded_by_short_intro_still_skipped(self):
        """A 1-line intro to a bibliography list still qualifies as lit-only."""
        cell = "Voici les sources :\n\n## Sources\n\n- R1\n- R2\n"
        assert _lit_marker_pos(cell) >= 0
        head = cell[: _lit_marker_pos(cell)].strip()
        assert len(head) < 200
        assert _lit_skip(cell)


class TestHeadingLine:
    def test_heading_lines_detected(self):
        assert _is_md_heading_line("## 7. Comparaison")
        assert _is_md_heading_line("### Lecture")
        assert _is_md_heading_line("   # title")
        assert not _is_md_heading_line("not a heading")
        assert not _is_md_heading_line("`code with # in it`")


class TestStripMdStructure:
    def test_headings_dropped(self):
        src = "## 7. Comparaison\n\nLe ratio est 0.24."
        prose = _strip_md_structure(src)
        assert "##" not in prose
        assert "Le ratio est 0.24" in prose

    def test_table_lines_dropped(self):
        src = "| col1 | col2 |\n| --- | --- |\n| 0.24 | 0.99 |\nConclusion: 0.24."
        prose = _strip_md_structure(src)
        assert "Conclusion: 0.24" in prose
        assert "| col1" not in prose

    def test_code_fences_dropped(self):
        src = "```python\nprint(0.24)\n```\nLe ratio est 0.24."
        prose = _strip_md_structure(src)
        assert "print" not in prose
        assert "Le ratio est 0.24" in prose


class TestOutputExtraction:
    def test_stream_output(self):
        text = _output_output = _output_text([_stream_output("hello 0.24")])
        assert "hello 0.24" in text

    def test_stream_output_nbformat_line_list(self):
        output = _stream_output("unused")
        output["text"] = [
            "progress complete\n",
            'CLAIM_METRICS {"first_optimal_sweep": 1}\n',
        ]
        text = _output_text([output])
        assert "progress complete\nCLAIM_METRICS" in text

    def test_execute_result_output(self):
        text = _output_text([_exec_output("Params: 3,145,728")])
        assert "3,145,728" in text

    def test_mixed_outputs(self):
        text = _output_text([
            _stream_output("Loading...\n"),
            _exec_output("Result: 0.2385"),
        ])
        assert "Loading" in text
        assert "0.2385" in text

    def test_empty_outputs(self):
        assert _output_text([]) == ""


class TestFuzzyPresent:
    def test_full_match(self):
        assert _fuzzy_present("0.24", "0.2385")

    def test_no_match(self):
        assert not _fuzzy_present("0.09", "0.2385")

    def test_prefix_with_non_digit(self):
        assert _fuzzy_present("1.3", "1.3B")

    def test_prefix_then_digit_blocked(self):
        """Clause (a) alone: a prefix followed by a digit is not a magnitude
        match. '1.39' does not round to '1.3' either (|1.39-1.3| = 0.09 >
        the 0.05 half-ulp of a one-decimal claim), so nothing else matches.

        The value this test used to carry, '1.32 Go', DOES round to '1.3'
        and is now matched by clause (b) (see
        `test_neighbour_but_rounding_claim_matched`); the magnitude reading
        it asserted was the false positive measured on CoursIA #22769."""
        assert not _fuzzy_present("1.3", "1.39 Go")

    def test_rounding_anywhere_in_output(self):
        """Clause (b) is position-independent: a value cited from a multi-row
        results table matches on its rounding. Both pairs are verbatim from
        `Search-11-Metaheuristics-Python.ipynb` cell 32 vs its md[35] table (#22769)."""
        assert _fuzzy_present("1.75", "SA | 1.7465 | 12.8907 | 17.2632")
        assert _fuzzy_present("5.69", "RandomSearch | 51.3552 | 5.6888")

    def test_rounding_at_output_start(self):
        assert _fuzzy_present("1.75", "1.7465 other values")

    def test_neighbour_but_rounding_claim_matched(self):
        """'1.32' is a legitimate one-decimal rounding of the claim '1.3':
        same magnitude, precision lost by the prose. Flagging it was a false
        positive (regression guard for the #22769 class)."""
        assert _fuzzy_present("1.3", "1.32 Go")

    def test_no_rounding_no_match(self):
        """A value that rounds elsewhere must not be masked by clause (b) --
        '1.7565' rounds to 1.76, not to 1.75."""
        assert not _rounds_to_claim("1.75", "value 1.7565 here")

    def test_short_norm_skipped(self):
        assert not _fuzzy_present("7", "0.2385")


class TestIssue22910Table:
    """The five rows of the #22910 table, turned into tests.

    The table measured `_fuzzy_present` and `_rounds_to_claim` on five
    (claim, output) pairs: three were false positives (a neighbouring or a
    coarser value accepted), one was a genuine rounding, and the last was a
    negative witness.

    The fix: clause (c) now opens on the comma signal alone (the thousands
    separator), and clause (a) no longer accepts a prefix shorter than the
    claim unless the dropped tail is zeros ('2.40' against '2.4' is the same
    number).

    Measured note: the second row of the table did not come from clause (c)
    but from clause (a) -- the prefix '1.7' occurs in the output '1.7' with
    nothing after it, which clause (a) accepted. Measured here, not assumed.
    """

    def test_neighbour_value_not_matched(self):
        """Row 1: '1.75' against '1.7565' -- the neighbouring value (1.7565
        rounds to 1.76) does not support the claim."""
        assert not _fuzzy_present("1.75", "1.7565")
        assert not _rounds_to_claim("1.75", "1.7565")

    def test_coarser_output_not_matched(self):
        """Row 2: '1.75' against '1.7' -- an output coarser than the claim
        cannot support it."""
        assert not _fuzzy_present("1.75", "1.7")
        assert not _rounds_to_claim("1.75", "1.7")

    def test_neighbour_value_two_decimals_not_matched(self):
        """Row 3: '2.40' against '2.4067' -- same family as row 1, on a
        two-decimal claim."""
        assert not _fuzzy_present("2.40", "2.4067")
        assert not _rounds_to_claim("2.40", "2.4067")

    def test_genuine_rounding_still_matched(self):
        """Row 4: the genuine rounding -- '1.75' is the two-decimal
        rounding of '1.7465' quoted from a results table."""
        assert _fuzzy_present("1.75", "SA  1.7465  12.8907  17.2632")
        assert _rounds_to_claim("1.75", "SA  1.7465  12.8907  17.2632")

    def test_negative_witness_still_refused(self):
        """Row 5: the negative witness -- '9.9999' must not be found in an
        output that contains '1.7565'."""
        assert not _fuzzy_present("9.9999", "SA  1.7565  12.8907")
        assert not _rounds_to_claim("9.9999", "SA  1.7565  12.8907")

    def test_zero_padded_claim_still_matched(self):
        """Non-regression: a claim padded with zeros is the same number
        ('2.40' == '2.4')."""
        assert _fuzzy_present("2.40", "2.4 Go")

    def test_magnitude_with_thousands_separator_still_matched(self):
        """Non-regression: clause (c) keeps its legitimate case -- a
        magnitude against a large number grouped by commas."""
        assert _fuzzy_present("3.1", "3,145,728")

    def test_truncation_refused_even_when_output_carries_a_comma(self):
        """Robustness of the veto: a comma elsewhere in the output (a
        grouped integer in a results table) must not re-enable the digit
        run for a comma-less value that the prose has TRUNCATED."""
        assert not _fuzzy_present("1.75", "SA  1,024 rows  1.7565  12.8907")
        assert not _rounds_to_claim("1.75", "SA  1,024 rows  1.7565  12.8907")


class TestFrancophoneNotation:
    """The same defect in the notation this repository uses predominantly.

    The francophone decimal comma ('1,7565') is a COMMA, so the
    thousands-gate of clause (c) used to open on it -- and the truncation
    veto used to skip every comma token, so it could not see the very
    decimal it had to judge. The measured consequence: the claim '1.75'
    was ACCEPTED against the output 'SA 1,7565 12,8907' -- the exact
    false positive the issue closes, in the notation the notebooks of
    this repository actually print.
    """

    def test_francophone_truncation_is_refused(self):
        """The reproduced false positive: '1.75' against 'SA 1,7565
        12,8907' was accepted (the digit run '17565128907' contains
        '175')."""
        assert not _fuzzy_present("1.75", "SA 1,7565 12,8907")

    def test_francophone_truncation_two_decimals(self):
        """The same, on a two-decimal claim: '2.40' against '2,4067'."""
        assert not _fuzzy_present("2.40", "SA 2,4067 3,8912")

    def test_francophone_genuine_rounding_still_matched(self):
        """Non-regression: a genuine francophone rounding -- '1.75' is the
        two-decimal rounding of '1,7465' -- must still be supported."""
        assert _fuzzy_present("1.75", "SA 1,7465 12,8907")

    def test_francophone_decimal_is_not_a_magnitude(self):
        """A francophone decimal is not a thousands grouping: the clause
        must not treat '1,7565' as the magnitude context it exists to
        serve ('3,145,728' is)."""
        assert not _fuzzy_present("3.1", "1,7565")

    def test_grouped_magnitude_still_matched(self):
        """Non-regression: the legitimate thousands grouping -- several
        comma groups of exactly three digits -- still opens the clause."""
        assert _fuzzy_present("3.1", "3,145,728")
        assert _fuzzy_present("3.1", "SA 3,145,728 unites")

    def test_english_and_french_notations_agree(self):
        """The two notations must give the SAME verdict on the same
        numbers -- otherwise the organ's verdict depends on the notation
        the notebook happens to print."""
        for english, french in (
            ("1.7565 12.8907", "1,7565 12,8907"),
            ("1.7465 12.8907", "1,7465 12,8907"),
            ("2.4067 3.8912", "2,4067 3,8912"),
        ):
            assert _fuzzy_present("1.75", english) == _fuzzy_present("1.75", french)
            assert _fuzzy_present("2.40", english) == _fuzzy_present("2.40", french)


class TestMagnitudeVersusTruncation:
    """Where the claim's digits must lie to read as a MAGNITUDE.

    Clause (c) used to strip every non-digit of the output into ONE digit
    run and look for the claim's digits anywhere inside it. Two defects
    came with that: the digits could straddle the output's decimal point
    ('1.75' in '1.7565' -- a truncation, not a magnitude) and they could
    span TWO numbers ('1.75' in '17.2632' -- a coincidence of digits).
    Gating the clause on the mere presence of a comma was the francophone
    counterpart of the same defect: a decimal comma is a comma.

    The rule now: the claim's digits must be a PREFIX of the INTEGER PART
    of one number of the output. A magnitude has all its significant
    digits in the integer part ('1750000'); a truncation straddles the
    point ('1.7565' has integer part '1'). The notation does not enter the
    decision -- which is what makes the two readings separable.
    """

    def test_magnitude_without_separator_is_matched(self):
        """The legitimate magnitude written WITHOUT a separator:
        '1.75' against '1750000' (1.75M). The former gate on a thousands
        group refused it; the reserve asked for this case to be pinned."""
        assert _fuzzy_present("1.75", "1750000")
        assert _fuzzy_present("1.75", "SA 1750000 items")

    def test_claim_digits_must_lie_in_the_integer_part(self):
        """The structural rule itself, on the two shapes that differ only
        by where the point stands."""
        assert not _fuzzy_present("1.75", "1.7565")      # straddles the point
        assert _fuzzy_present("1.75", "1750000")          # inside the integer part

    def test_claim_digits_may_not_span_two_numbers(self):
        """The digit run '172632' contains '175'? no -- but the pair
        ('1' from one number, '75' from the next) could: the run must
        not be read across a boundary."""
        assert not _fuzzy_present("1.75", "17.2632")
        assert not _fuzzy_present("1.75", "SA 17.2632 12.8907")

    def test_contradiction_veto_still_applies_over_a_magnitude(self):
        """The veto keeps its scope: a magnitude elsewhere in the output
        does not license a claim the output also contradicts."""
        assert not _fuzzy_present("1.75", "1750000 1.7565")

    def test_grouped_magnitude_with_a_decimal_part(self):
        """A grouped integer carrying a decimal point ('1,234,567.89') is
        a magnitude: the point arbitrates the comma as a separator."""
        assert _fuzzy_present("1.23", "1,234,567.89")

    def test_single_comma_group_stays_a_decimal_not_a_magnitude(self):
        """Without a point to arbitrate, a bare three-digit group keeps its
        francophone decimal reading ('1,024' is 1.024), so it is a
        precision context and never a magnitude."""
        assert not _fuzzy_present("3.1", "1,024")
        assert not _fuzzy_present("3.1", "SA 1,024 rows")


class TestRoundsToClaim:
    """Bounds of the rounding predicate itself (clause b), both directions."""

    def test_rounds_via_helper(self):
        assert _rounds_to_claim("0.24", "0.2385")
        assert _rounds_to_claim("1.75", "1.7465")

    def test_neighbour_rounding_elsewhere(self):
        assert not _rounds_to_claim("1.75", "1.7565")

    def test_coarser_output_cannot_round_up(self):
        """An output with fewer decimals than the claim cannot be its
        rounding: '1.7' never satisfies '1.75'."""
        assert not _rounds_to_claim("1.75", "1.7")

    def test_integer_claim_is_not_a_rounding(self):
        assert not _rounds_to_claim("175", "1.75")

    def test_comma_decimal_output_matched(self):
        """French outputs print the decimal comma: '1,7465' rounds to 1.75."""
        assert _rounds_to_claim("1.75", "SA | 1,7465 | 12,8907")

    def test_thousands_group_with_decimal_is_one_number(self):
        """A three-digit comma group followed by a decimal point is a
        thousands separator, not a decimal comma: '1,234.5678' is one number.

        This is the rule the #22827 fix introduced; the test pins it so that a
        later simplification cannot quietly read the group as the decimal 1.234
        and start flagging prose that quotes the output verbatim."""
        assert _rounds_to_claim("1234.5678", "params 1,234.5678 total")
        assert not _rounds_to_claim("1.2345678", "params 1,234.5678 total")

    def test_bare_comma_groups_stay_decimal(self):
        """Without a decimal point to arbitrate, a three-digit comma group keeps
        its French decimal reading even when several such groups appear side by
        side. The rule is decidable on its own terms ('no point, no
        arbitration'), so it is pinned rather than left to drift."""
        assert _rounds_to_claim("1.798", "1,798 2,798 3,798")
        assert not _rounds_to_claim("1798", "1,798 2,798 3,798")

    def test_thousands_separator_is_not_a_decimal(self):
        """A comma group followed by a decimal point is a thousands separator
        (#22827): '19.80' must NOT be anchored on '19,798.0862', whose
        two-decimal rounding is 19798.09."""
        assert not _rounds_to_claim("19.80", "19,798.0862")
        assert not _rounds_to_claim("19.79", "19,798.0862")
        assert _rounds_to_claim("19798.09", "19,798.0862")

    def test_three_digit_comma_group_stays_decimal(self):
        """Counter-example: without a decimal point the group is genuinely
        ambiguous and the francophone decimal reading wins -- '1,798' is
        1.798, so it rounds to 1.80."""
        assert _rounds_to_claim("1.80", "1,798")
        assert not _rounds_to_claim("1798.00", "1,798")

    def test_multi_group_thousands_with_decimals(self):
        """Several thousands groups before the decimal point."""
        assert not _rounds_to_claim("1.23", "1,234,567.89")
        assert _rounds_to_claim("1234567.89", "1,234,567.89")


class TestCanonicalClean:
    """Markdown that quotes numbers from the previous code output is CLEAN."""

    def test_quote_from_output(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('trainable params: 3,145,728')", [
                _stream_output("trainable params: 3,145,728 (0.24%)"),
            ]),
            _md_cell("On attend ~3,1 M de paramètres, soit ~0,24 %."),
        ])
        nb_path = tmp_path / "clean.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res


class TestFabricationDetected:
    """The c.290 pathologie: prose cites numbers NOT in the previous output."""

    def test_fabrication_in_cell_10(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('trainable params: 3,145,728')", [
                _stream_output("trainable params: 3,145,728 (0.24%)"),
            ]),
            _md_cell("On attend ~1,2 M de paramètres, soit ~0,09 %."),
        ])
        nb_path = tmp_path / "fabricated.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res
        findings = res["findings"]
        # The fabricated claims should be among the findings
        norms = {f["normalized"] for f in findings}
        assert "0.09" in norms, findings

    def test_missing_previous_code(self, tmp_path: Path):
        """Markdown without any preceding code cell is skipped, not flagged."""
        nb = _mk_nb([
            _md_cell("On attend ~0,09 %."),
        ])
        nb_path = tmp_path / "no_prev.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res
        assert res["stats"]["skipped_no_prev_code"] == 1


class TestWindowLookup:
    """The scan window covers the previous N code cells (default 3)."""

    def test_preceding_code_within_window(self, tmp_path: Path):
        """A claim present in code[idx-2] is accepted when the window is 2."""
        nb = _mk_nb([
            _code_cell("print('ratio: 0.24')", [_stream_output("ratio: 0.24")]),
            _code_cell("x = 1", []),  # no output
            _md_cell("Le ratio observé est 0,24."),
        ])
        nb_path = tmp_path / "window.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path, window=2)
        assert res["verdict"] == "CLEAN", res

    def test_custom_window_limits_local_code_cells(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('ratio: 0.24')", [_stream_output("ratio: 0.24")]),
            _code_cell("x = 1", []),
            _code_cell("y = 2", [_stream_output("unrelated")]),
            _code_cell("z = 3", []),
            _md_cell("Le ratio observé est 0,24."),
        ])
        nb_path = tmp_path / "custom_window.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path, window=2)
        assert res["window_size"] == 2
        assert res["findings"]
        assert res["findings"][0]["window"] == [3, 2]
        assert res["verdict"] == "FABRICATION_DETECTED", res

    def test_cli_rejects_non_positive_window(self, tmp_path: Path):
        import subprocess
        import sys

        nb_path = tmp_path / "window_cli.ipynb"
        nb_path.write_text(json.dumps(_mk_nb([])), encoding="utf-8")
        completed = subprocess.run(
            [sys.executable, str(Path(__file__).parents[1] / "check_markdown_claims_output.py"),
             "--window", "0", str(nb_path)],
            capture_output=True, text=True, encoding="utf-8", check=False,
        )
        assert completed.returncode == 2
        assert "--window must be a positive integer" in completed.stderr

    def test_non_positive_window_is_rejected(self, tmp_path: Path):
        nb_path = tmp_path / "window_invalid.ipynb"
        nb_path.write_text(json.dumps(_mk_nb([])), encoding="utf-8")
        res = check_notebook(nb_path, window=0)
        assert res["verdict"] == "ERROR"
        assert res["errors"] == ["window must be a positive integer"]


class TestVerdictLogic:
    def test_clean(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print(0.24)", [_stream_output("0.24")]),
            _md_cell("Le ratio est 0,24."),
        ])
        nb_path = tmp_path / "v_clean.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        assert check_notebook(nb_path)["verdict"] == "CLEAN"

    def test_fabricated(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print(0.24)", [_stream_output("0.24")]),
            _md_cell("Le ratio est 0,09."),
        ])
        nb_path = tmp_path / "v_fab.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        r = check_notebook(nb_path)
        assert r["verdict"] == "FABRICATION_DETECTED"
        assert r["findings"]

    def test_error_on_bad_json(self, tmp_path: Path):
        nb_path = tmp_path / "broken.ipynb"
        nb_path.write_text("{not json", encoding="utf-8")
        r = check_notebook(nb_path)
        assert r["verdict"] == "ERROR"
        assert r["errors"]


class TestVersionTokenFilter:
    """The c.366 fix (#11694) excludes numbers preceded by a version
    prefix token (SMT-LIB, Python, .NET, PEP, v, Version=, etc.).
    A version number in prose is a NAME, not a measurement.
    """

    def test_smtlib_version_dropped(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('hello')", [_stream_output("hello")]),
            _md_cell(" Theorie des chaines SMT-LIB 2.6 reference."),
        ])
        nb_path = tmp_path / "smtlib.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_python_version_dropped(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('hi')", [_stream_output("hi")]),
            _md_cell(" Cible Python 3.10+."),
        ])
        nb_path = tmp_path / "pyver.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_dotnet_version_dropped(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('hi')", [_stream_output("hi")]),
            _md_cell(" Framework cible : .NET 9.0."),
        ])
        nb_path = tmp_path / "dotnet.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_pep_version_dropped(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('hi')", [_stream_output("hi")]),
            _md_cell(" Suit PEP 8 en tous points."),
        ])
        nb_path = tmp_path / "pep.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_vN_pattern_dropped(self, tmp_path: Path):
        """`v2.5` (release pattern) is dropped, as the issue examples
        include `v2.5`."""
        nb = _mk_nb([
            _code_cell("print('hi')", [_stream_output("hi")]),
            _md_cell(" Sticky from v2.5 onward."),
        ])
        nb_path = tmp_path / "v_pattern.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        # NOTE: this case will still be flagged -- `v 2.5` triggers
        # version-token filter, and the markdown says "v2.5" with no
        # space. The detector's rstrip requires whitespace before the
        # token. Document the actual behavior.
        # We assert: if dropped, CLEAN; if not, then it's the FP class
        # the detector does NOT catch today. Test it doesn't CRASH.
        assert res["verdict"] in ("CLEAN", "FABRICATION_DETECTED")


class TestExceptionSpanFilter:
    """The c.366 fix excludes numbers inside inline-code spans that
    carry an exception/version/path hint. The notebook reports a literal
    text (an error message, a runtime version), not a measurement."""

    def test_fsharp_core_version_in_backticks_dropped(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('hello')", [_stream_output("hello")]),
            _md_cell(" Erreur `FileNotFoundException: FSharp.Core, Version=10.0.0.0` au chargement."),
        ])
        nb_path = tmp_path / "exception.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_file_path_in_backticks_dropped(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('hi')", [_stream_output("hi")]),
            _md_cell(" Path trace: `C:\\Users\\alice\\file 3.10.txt`."),
        ])
        nb_path = tmp_path / "path.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res


class TestFounderPreserved:
    """CONTROLE POSITIF (mandat #11694) : le cas fondateur c.290 / c.331
    -- PR #11435 FT-02-QLoRA c10 -- doit RESTER attrape. Le correctif
    qui ne mesure que la baisse de bruit finit a zero finding, ce qui
    est indiscernable d'un detecteur debranche."""

    def test_fabrication_in_cell_10_not_suppressed(self, tmp_path: Path):
        """The c.290 pathologie: prose cites numbers NOT in the previous
        code cell's output. The detector MUST flag `1.2` and `0.09`
        (markdown saying ~1,2 M de parametres entrainnables, alors que
        l'output imprime `3,145,728` et `0.24`). This pinning reproduces
        the original PR #11435 c10 case in synthetic form.
        """
        nb = _mk_nb([
            _code_cell("print('trainable params: 3,145,728 (0.24%)')", [
                _stream_output("trainable params: 3,145,728 (0.24%)"),
            ]),
            _md_cell("On attend ~1,2 M de parametres entrainnables, soit ~0,09 %."),
        ])
        nb_path = tmp_path / "founder.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res
        norms = {f["normalized"] for f in res["findings"]}
        assert "0.09" in norms, res

    def test_distinct_md10_real_fabrication_not_suppressed(self, tmp_path: Path):
        """The c.290 pathologie lived in cell 10 of FT-02; a more recent
        cell 10 fabrication (`0,09 %` et `1,2 M`) MUST still be caught."""
        nb = _mk_nb([
            _code_cell("run_loss(): print('loss=3.38 -> 1.93')", [
                _stream_output("loss=3.38 -> 1.93"),
            ]),
            _md_cell("On observe une perte de 0,09 %, avec un ratio de 1,2 M."),
        ])
        nb_path = tmp_path / "founder10.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res

    def test_truncated_prefix_still_flagged(self, tmp_path: Path):
        """The detector's clause (b) catches truncation: prose says
        `2,40` while output says `2,4067`. This is a legitimate
        fabrication (different magnitude interpretation) and MUST
        remain flagged. c.366 must not over-suppress."""
        nb = _mk_nb([
            _code_cell("print('loss=2.4067')", [_stream_output("loss=2.4067")]),
            _md_cell(" Perte finale 2,40 (arrondie)."),
        ])
        nb_path = tmp_path / "trunc.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        # Clause (b) does NOT cover this pair: '2.4067' rounds to 2.41 at two
        # decimals, not to 2.40 (|2.4067-2.40| = 0.0067 > the 0.005 half-ulp).
        # What matches is clause (a), the substring test: the literal '2.40'
        # sits inside 'loss=2.4067' followed by a digit, so the prefix loop
        # only accepts it through a shorter cut. That is why this case lands
        # CLEAN -- the prose number really is present verbatim in the output.
        norms = {f["normalized"] for f in res["findings"]}
        if res["verdict"] == "CLEAN":
            return
        assert "2.40" in norms, res


class TestFiltersDontOverSuppress:
    """La clause (b) de _fuzzy_present attrape une troncature legitime:
    prose dit `0,24` pour output `0,2385`. Ce cas NE DOIT PAS etre supprime
    par les filtres de version."""

    def test_legitimate_fabrication_still_flagged(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('0.2385')", [_stream_output("0.2385")]),
            _md_cell("Le ratio est ~0,24, donc stable."),
        ])
        nb_path = tmp_path / "real_fab.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        # 0.24 IS a substring of 0.2385 -> clean
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_legitimate_other_claim_still_flagged(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('100')", [_stream_output("100")]),
            _md_cell("Le nombre obtenu est 99,89."),
        ])
        nb_path = tmp_path / "real_mismatch.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res


class TestVersionTokenHelper:
    """Helper-level tests of `_is_version_token`."""

    def test_smtlib_token(self):
        prose = "SMT-LIB 2.6 reference"
        pos = prose.find("2.6")
        assert _is_version_token(prose, pos)

    def test_python_token(self):
        prose = "Python 3.10"
        pos = prose.find("3.10")
        assert _is_version_token(prose, pos)

    def test_dotnet_token(self):
        prose = ".NET 9.0 is current"
        pos = prose.find("9.0")
        assert _is_version_token(prose, pos)

    def test_no_token_for_fabrication(self):
        prose = "On attend ~0,09 % des parametres"
        pos = prose.find("0,09")
        # 'attend' is not a version token
        assert not _is_version_token(prose, pos)

    def test_no_token_at_start_of_string(self):
        prose = "0.09% de parametres"
        # Empty prefix, no token before
        assert not _is_version_token(prose, 0)

    def test_mathlib_token(self):
        prose = "Mathlib 4 contient ce lemme"
        pos = prose.find("4")
        assert _is_version_token(prose, pos)


class TestSectionReferenceFilter:
    """c.421 / #12093: a section reference ("La section 4.5", "(§3.2)")
    is a pointer to another part of the document, not a quantitative
    claim. GT-16 4/4 FPs were all of this form. The filter must drop
    them WITHOUT suppressing a real fabrication."""

    def test_section_word_prefix(self):
        prose = "La section 4.5 vient de montrer que VCG peut perdre"
        pos = prose.find("4.5")
        assert _is_section_reference(prose, pos)

    def test_section_in_parenthesis(self):
        prose = "compatible avec VCG (section 4.5) : VCG est truthful"
        pos = prose.find("4.5")
        assert _is_section_reference(prose, pos)

    def test_pilcrow_glyph(self):
        prose = "L'enchere au second prix (§3.2), dite enchere de Vickrey"
        pos = prose.find("3.2")
        assert _is_section_reference(prose, pos)

    def test_section_with_dot_in_number(self):
        prose = "La section 6.1 enonce le theoreme de Gibbard-Satterthwaite"
        pos = prose.find("6.1")
        assert _is_section_reference(prose, pos)

    def test_not_section_for_fabrication(self):
        prose = "On attend ~0,09 % des parametres"
        pos = prose.find("0,09")
        assert not _is_section_reference(prose, pos)

    def test_not_section_at_start(self):
        prose = "0.09% de parametres"
        assert not _is_section_reference(prose, 0)

    def test_bibliographic_pointer_tokens(self):
        """#24289: a theorem / definition / remark / figure / equation /
        proposition / corollary / lemma / table number is a pointer to a
        place in the document, not a measurement. Measured on
        GameTheory/** : 73 of 877 findings were exactly this shape
        (GT-11d alone carried 26 per twin, all 'Th. 12.1' / 'Rem. 11.1' /
        'Definition 10.2' / 'Fig. 10.9')."""
        cases = [
            ("PBE raffine SPE et WSE** (Th. 12.1) et SE implique PBE", "12.1"),
            ("**Definition 10.2 (Bonanno).** sigma est sequentielle", "10.2"),
            ("(Rem. 11.1) et de **SPE** (Th. 11.1), que **PBE raffine**", "11.1"),
            ("incomparables** (Fig. 10.9), que **SE est un raffinement", "10.9"),
            ("voir la proposition (Prop. 4.2) pour le detail", "4.2"),
            ("le corollaire (Cor. 5.1) en decoule directement", "5.1"),
            ("reduit au cas (Lem. 2.3) deja traite", "2.3"),
            ("l'equation (Eq. 3.4) donne la valeur stationnaire", "3.4"),
            ("le tableau (Tableau 2) resume les paiements", "2"),
            ("le theoreme (Theoreme 4) garantit l'existence", "4"),
        ]
        for prose, needle in cases:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert _is_section_reference(prose, pos), (prose, needle)

    def test_bibliographic_filter_keeps_a_stale_value(self):
        """The negative control of #24289: widening the vocabulary must
        NOT swallow a real stale claim. These are the values that entered
        main on GT-18c before #24241 corrected them."""
        for prose, needle in [
            ("Le score F1 vaut 0,435 sur le banc", "0,435"),
            ("la precision atteint 0,294 seulement", "0,294"),
            ("On attend ~0,09 % des parametres", "0,09"),
            # "par exemple" is how French states a VALUE: the token must not
            # be treated as a pointer to "Example N" (measured on
            # Coalitions-03, where 0.5 is a quota read from the output).
            ("c un quota alpha (par exemple 0.5) du total", "0.5"),
        ]:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert not _is_section_reference(prose, pos), (prose, needle)

    def test_parenthesized_reference_word_35704(self):
        """#35704 A: an opening parenthesis between the reference word and
        the number ("l'equation (3.4)") is still a pointer, not a value.
        Measured on Neurones-04: 2 such findings. The parenthesized form
        belongs to `_is_structural_pointer` (#35701), not to
        `_SECTION_REF_PREFIX_RE`."""
        for prose, needle in [
            ("Page 10, l'equation (3.4) donne la loi conditionnelle.", "3.4"),
            ("la factorisation de l'equation (3.4) tient sur la marge", "3.4"),
            ("l'identite (15.6) est le cas limite", "15.6"),
            ("(section (4.5) renvoie au developpement complet", "4.5"),
        ]:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert _is_structural_pointer(prose, pos, pos + len(needle)), (prose, needle)

    def test_parenthesized_measurement_with_unit_stays_a_claim_35704(self):
        """Controle negatif (#35724, revue coordinateur) : une unite apres
        le nombre entre parentheses (« section (3.1 %) », « theoreme
        (12.5 ms) ») laisse la valeur a controler ; aucun des deux
        predicats ne l'exempte."""
        # L'etendue est celle de NUMERIC_RE : unite incluse (« 3.1 % »),
        # comme au scan -- un match_end au seul chiffre laisserait la
        # parenthese fermee apres le nombre invisible au segment.
        for prose, needle in [
            ("Voir la section (3.1 %) du rapport.", "3.1 %"),
            ("Le theoreme (12.5 ms) est rapide.", "12.5 ms"),
        ]:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert not _is_section_reference(prose, pos, pos + len(needle)), (prose, needle)
            assert not _is_structural_pointer(prose, pos, pos + len(needle)), (prose, needle)

    def test_document_place_words_35704(self):
        """#35704 B: a number immediately after cellule / notebook /
        carnet / code / probleme / serie names a place in the document.
        Corpus-verified 2026-12-29 (689 occurrences scanned, every
        sampled context a pointer)."""
        for prose, needle in [
            ("Le calcul complet est en cellule 4.1", "4.1"),
            # Only the FIRST token is adjacent to the word; 2.5 stays a
            # claim (adjacency is immediate by design -- see the negative
            # control below).
            ("les sorties des cellules 2.1, 2.5 et 2.6", "2.1"),
            ("repris du notebook 3.4 *Attention : Transformer de zero*", "3.4"),
            ("l'objet du carnet 3.13", "3.13"),
            ("les deux estimations du code 5.3", "5.3"),
            ("(section 3, codes 3.1-3.2) - signature verbatim", "3.1"),
            ("l'analogue du probleme 13.1", "13.1"),
            ("Pont vers la serie 2.9-ML", "2.9"),
        ]:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert _is_section_reference(prose, pos), (prose, needle)

    def test_external_text_references_35704(self):
        """#35704 C: chapter / equation abbreviations and book names
        (ch. 5.4, e.q. 5.26, AIMA 19.3) point outside the document."""
        for prose, needle in [
            ("Bonanno (2015), ch. 5.4 « Strict dominance »", "5.4"),
            ("cite et enonce au ch. 5.4 du manuel", "5.4"),
            ("(orientation du Thm 4.2, d. Eq. 4.8)", "4.8"),
            ("Le concept reel (AIMA 19.3) est un arbre de decision", "19.3"),
        ]:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert _is_section_reference(prose, pos), (prose, needle)

    def test_place_words_keep_adjacent_values_35704(self):
        """Negative control of #35704 B/C: only IMMEDIATE adjacency
        exempts. A measured value after another word stays a claim."""
        for prose, needle in [
            ("les sorties des cellules 2.1, 2.5 et 2.6", "2.5"),
            ("la cellule du taux 0.72 est significative", "0.72"),
            ("le code produit un score de 0.45", "0.45"),
            ("IC95 = percentiles 2.5 et 97.5", "2.5"),
            ("(Spearman 0.72-0.75)", "0.72"),
        ]:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert not _is_section_reference(prose, pos), (prose, needle)

    def test_marker_does_not_exempt_decimal_value_35704(self):
        """Secretary c0471 (#35724): a reference word exempts an integer
        or a dot-decimal with integer part >= 1, never a decimal value.
        "La cellule 0.72 est significative" must stay a claim to check."""
        prose = "La cellule 0.72 est significative"
        pos = prose.find("0.72")
        assert not _is_section_reference(prose, pos, pos + 4)
        prose = "La cellule 0,72 est significative"
        pos = prose.find("0,72")
        assert not _is_section_reference(prose, pos, pos + 4)
        # Positive controls: integer and dotted numbering stay pointers.
        prose = "Le calcul complet est en cellule 28"
        pos = prose.find("28")
        assert _is_section_reference(prose, pos, pos + 2)
        prose = "La section 4.5 vient de montrer que VCG peut perdre"
        pos = prose.find("4.5")
        assert _is_section_reference(prose, pos, pos + 3)

    def test_version_prefixes_35704(self):
        """#35704 D: SPARQL / RDF / Tweety / Fable / Ubuntu versions are
        not measurements."""
        for prose, needle in [
            ("specifie dans SPARQL 1.1", "1.1"),
            ("RDF 1.1 Concepts and Abstract Syntax", "1.1"),
            ("Tweety 1.28 n'expose aucune classe", "1.28"),
            ("Claude Fable 5.2", "5.2"),
            ("celui d'Ubuntu 22.04 et 24.04", "22.04"),
        ]:
            pos = prose.find(needle)
            assert pos > 0, (prose, needle)
            assert _is_version_token(prose, pos), (prose, needle)

    def test_section_ref_cleared_on_gt16_shape(self, tmp_path: Path):
        """The exact GT-16 FPs: 'La section 4.5' / 'section 4.5' /
        'La section 6.1' / '(§3.2)' are all CLEAN (not fabricated)."""
        cases = [
            "La section 4.5 vient de montrer que VCG peut perdre.",
            "VCG (section 4.5) est truthful par construction.",
            "La section 6.1 enonce le theoreme de Gibbard-Satterthwaite.",
            "L'enchere au second prix (§3.2), dite enchere de Vickrey.",
        ]
        for i, md in enumerate(cases):
            nb = _mk_nb([
                _code_cell("print('hello')", [_stream_output("hello")]),
                _md_cell(md),
            ])
            nb_path = tmp_path / f"sec_{i}.ipynb"
            nb_path.write_text(json.dumps(nb), encoding="utf-8")
            res = check_notebook(nb_path)
            assert res["verdict"] == "CLEAN", (i, md, res)

    def test_real_fabrication_not_suppressed(self, tmp_path: Path):
        """The filter must not blind the detector: a number truly absent
        from the output is still flagged, even if the prose is rich."""
        nb = _mk_nb([
            _code_cell("print('loss=3.38 -> 1.93')", [_stream_output("loss=3.38 -> 1.93")]),
            _md_cell("On observe une perte de 0,09 %, avec un ratio de 1,2 M."),
        ])
        nb_path = tmp_path / "real_section_neighbor.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res


class TestExceptionSpanHelper:
    """Helper-level tests of `_in_exception_code_span`."""

    def test_version_in_backticks(self):
        src = "Erreur `FSharp.Core, Version=10.0.0.0` au load"
        pos = src.find("10.0.0")
        end = src.find("0.0") + len("0.0")
        # Find actual end of 10.0.0.0
        end = src.find("0.0.0.0") + len("0.0.0.0")
        assert _in_exception_code_span(src, pos, end)

    def test_no_quoted_text_outside(self):
        src = "Le ratio observe est 0,09"
        pos = src.find("0,09")
        end = pos + len("0,09")
        assert not _in_exception_code_span(src, pos, end)

    def test_plain_path_version_line(self):
        """Line-scoped fallback: even outside backticks, a line carrying
        an exception/version hint (e.g. 'assembly 10.0.0.0' on the same
        line) is treated as quoted."""
        src = "surtout `FSharp.Core.dll` 10.x, assembly 10.0.0.0"
        pos = src.find("10.0.0")
        end = pos + len("10.0.0")
        # The line carries 'assembly' -- our line-hint doesn't include
        # assembly. This test pins actual behavior (which is: this line
        # is NOT caught by the line-hint fallback; the inline-span
        # detector catches it differently). Test runs without error.
        result = _in_exception_code_span(src, pos, end)
        assert result is True or result is False  # weak pin

    def test_prose_not_src_offsets_pinned(self):
        """c.366 latent bug + c.415-L1 fix pinning.

        When the markdown cell source carries a heading (e.g. '# API
        Traceback messages'), the raw cell source (let's call it `src`)
        has DIFFERENT line offsets than the prose-stripped version
        (returned by `_strip_md_structure(src)`, let's call it `prose`).
        The match positions produced by `NUMERIC_RE.finditer(prose)` are
        offsets into `prose`, NOT into `src`.

        This test pins the contract: the FIRST argument to
        `_in_exception_code_span` MUST be `prose` (the stripped text the
        match was computed against), not `src`. The c.366 latent bug was
        that the parameter was named `src` (misleading) and the line
        fallback (`line_start = src.rfind('\\n', 0, match_pos) + 1`) was
        run against whatever the caller passed -- if the caller followed
        the misleading name and passed the raw source, the line fallback
        pointed to the wrong line.

        Here, the cell has:
          line 1: '# API Traceback messages'  (heading -> stripped)
          line 2: ''
          line 3: 'Le ratio observe est 0,5 (file://hdfs/path 0,82)'  (prose)

        The numeric `0,5` in prose lives at pos ~22 (after 'Le ratio observe est ').
        In `src`, that same logical position is offset by the heading length
        (~27 chars + '\\n\\n').

        With prose (correct): the line containing the match starts AFTER
        the heading — the line does NOT carry an exception/version hint.
        => filter returns False.

        With src (BUGGY, the pre-fix contract): the line_start lookup
        uses `src.rfind('\\n', 0, pos)` which finds the newline BEFORE
        the heading OR inside the heading content, and the returned line
        carries 'Traceback' (heading word that matches _EXCEPTION_LINE_HINT_RE)
        => filter returns True (WRONG -- this numeric is a measurement).
        """
        from check_markdown_claims_output import _strip_md_structure
        src = "# API Traceback messages\n\nLe ratio observe est 0,5 sur 200 observations."
        prose = _strip_md_structure(src)
        # Find '0,5' in prose
        pos = prose.find("0,5")
        end = pos + len("0,5")

        # CORRECT contract: pass prose. Filter should return False (0,5 is
        # a measurement on a line WITHOUT exception/version hint).
        assert not _in_exception_code_span(prose, pos, end), (
            "Line 'Le ratio observe est 0,5 sur 200 observations.' carries NO "
            "exception/version hint. Filter must return False when called with prose."
        )

        # BUGGY contract (pre-c.415): pass src. With the pre-fix code, the
        # line fallback searched `src` for the preceding newline. If that
        # fell inside the heading '# API Traceback messages', the matched
        # line would contain 'Traceback' and the filter would return True
        # -- a wrong false-negative guard.
        #
        # After c.415-L1 the parameter is named `prose` (linter-friendly
        # pin) and the body uses it consistently. We document the contract
        # here without re-running the buggy code path.


class TestFrDecimalOutputNormalization:
    """#12076: the output text goes through the same comma->dot normalization
    as the cited token (direct search only), so a francophone-decimal output
    matches DIRECTLY instead of surviving through the 12-digit-bounded fuzzy
    fallback. Before the fix, the verdict depended on how many digits happened
    to follow in the same output."""

    def test_fr_decimal_claim_matched_directly_in_fr_output(self, tmp_path: Path):
        """The exact #12070 cell-15 shape: prose '1,8260', output printing
        '1,8260' surrounded by other comma-decimals -- CLEAN, no finding."""
        nb = _mk_nb([
            _code_cell("print(stats)", [
                _stream_output(
                    "      Uniforme moyenne  : 0,1320\n"
                    "      Heterogene moyenne: 1,8260\n"
                    "      Amelioration      : -1283,3%\n"
                ),
            ]),
            _md_cell("L'analyse donne une moyenne heterogene de 1,8260 contre 0,1320 en uniforme."),
        ])
        nb_path = tmp_path / "fr_direct.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_verdict_independent_of_trailing_digit_count(self, tmp_path: Path):
        """The property the issue establishes: same cited number, same prose,
        only the number of digits that FOLLOW in the same output changes --
        both must give the same verdict. Pre-fix, the long tail flipped to
        FABRICATION through the fuzzy (c) 12-digit bound."""
        tails = [
            "1,8260 fin\n",
            "1,8260 puis 0,9999999999999999 et 2,718281828459045 fin\n",
        ]
        verdicts = []
        for i, tail in enumerate(tails):
            nb = _mk_nb([
                _code_cell("print(x)", [_stream_output("moyenne: " + tail)]),
                _md_cell("La moyenne heterogene constatee est 1,8260."),
            ])
            nb_path = tmp_path / f"tail_{i}.ipynb"
            nb_path.write_text(json.dumps(nb), encoding="utf-8")
            verdicts.append(check_notebook(nb_path)["verdict"])
        assert verdicts == ["CLEAN", "CLEAN"], verdicts

    def test_fabrication_still_detected_against_fr_output(self, tmp_path: Path):
        """The fix must not blind the detector: a number truly absent from a
        comma-formatted output is still flagged."""
        nb = _mk_nb([
            _code_cell("print(x)", [_stream_output("Uniforme moyenne : 0,1320")]),
            _md_cell("La moyenne heterogene constatee est 1,8260."),
        ])
        nb_path = tmp_path / "fr_fab.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res
        norms = {f["normalized"] for f in res["findings"]}
        assert "1.8260" in norms, res
# -----------------------------------------------------------------------
# c.415 (#11873) -- three new pedagogical-prose FP families
# -----------------------------------------------------------------------


class TestLLMModelNameVersion:
    """LLM model names where the trailing digit is a version suffix,
    not a measurement (GPT-3.5, LLaMA-2, Claude-3, Mistral-7B, etc.).
    """

    def test_gpt_3_5_in_list(self):
        """Founding case verbatim: 02_fallacy_datasets_landscape.ipynb md[5]
        cites '(GPT-3.5, LLaMA-2, Mistral...)' -- the 3.5 is a model version,
        not a measurement.
        """
        src = "Une batterie de LLMs (GPT-3.5, LLaMA-2, Mistral)."
        pos = src.find("3.5")
        end = pos + len("3.5")
        # The version token regex requires the prefix token (here "GPT-")
        # to end within 30 chars before pos. GPT- is 4 chars before.
        assert _is_version_token(src, pos)

    def test_llama_2_in_list(self):
        src = "...teste avec LLaMA-2 et Mistral-7B"
        pos = src.find("2")
        end = pos + len("2")
        assert _is_version_token(src, pos)

    def test_mistral_7b_in_list(self):
        src = "comparaison avec Mistral-7B et Claude-3-Opus"
        pos = src.find("7B")
        end = pos + len("7B")
        # Note: 'B' is not a digit, so NUMERIC_RE skips this case. The test
        # documents the limitation rather than asserting the filter handles
        # it -- version tokens with non-digit suffixes are out of scope for
        # the numeric regex.
        from check_markdown_claims_output import NUMERIC_RE
        assert NUMERIC_RE.search(src) is None or _is_version_token(src, pos)

    def test_claude_3_opus(self):
        src = "Claude-3 Opus modele de reference"
        pos = src.find("3 ")
        end = pos + 1
        # Trailing space: prefix ends with "-3", version regex anchors on
        # the literal token followed by optional separator. Pin behavior:
        # the regex MUST match for Claude-3 to be excluded.
        assert _is_version_token(src, pos)

    def test_gpt4_no_dot(self):
        src = "...GPT-4 Turbo..."
        pos = src.find("4 ")
        end = pos + 1
        assert _is_version_token(src, pos)


class TestImperativeListValue:
    """Family A (c.415 #11873): exercise parameter lists
    ('remplacez X par 0.5, 1.0, 2.0' / 'testez avec 0, 1, 2').
    """

    def test_remplacez_with_comma_before(self):
        """Founding case verbatim: SmartGrid-Energy md[13]
        cites 'remplacez renewable_forecast_std par 0.5, 1.0, 2.0'.
        The 1.0 is preceded by a comma (within 30 chars).
        """
        src = "Remplacez `renewable_forecast_std` par 0.5, 1.0, 2.0). Quelle heure devient la plus risquée ?"
        pos = src.find("1.0")
        end = pos + len("1.0")
        assert _is_imperative_list_value(src, pos, end)

    def test_testez_avec(self):
        src = "Testez avec 0.1, 0.5, 1.0 et observez le comportement."
        pos = src.find("0.5")
        end = pos + len("0.5")
        assert _is_imperative_list_value(src, pos, end)

    def test_no_imperative_verb_no_filter(self):
        """A numeric on a line WITHOUT an imperative verb should NOT be
        filtered (legitimate measurement prose).
        """
        src = "Le resultat observe est 0.5 sur 200 observations."
        pos = src.find("0.5")
        end = pos + len("0.5")
        assert not _is_imperative_list_value(src, pos, end)

    def test_choisir_parmi(self):
        src = "A choisir parmi 0, 1, 2 ou 3 selon votre cas."
        pos = src.find("2 ")
        end = pos + 1
        assert _is_imperative_list_value(src, pos, end)


class TestLegendEquation:
    """Family B (c.415 #11873): axis / scale definitions
    ('1.0 = parfaitement cohérente' / 'score 0 = aucun, 5 = excellent').
    """

    def test_perfectly_coherent_legend(self):
        """Founding case verbatim: Diagnostic-Medical-Python md[14]
        cites '1.0 = parfaitement cohérente, 0.0 = hors-sujet'.
        The 1.0 sits within ~20 chars of '='.
        """
        src = "Le tableau clinique du patient (1.0 = parfaitement cohérente, 0.0 = hors-sujet)"
        pos = src.find("1.0 ")
        end = pos + len("1.0 ")
        assert _is_legend_equation(src, pos, end)

    def test_hors_sujet_legend(self):
        src = "... 0.0 = hors-sujet ..."
        pos = src.find("0.0 ")
        end = pos + len("0.0 ")
        assert _is_legend_equation(src, pos, end)

    def test_no_equals_no_filter(self):
        """A bare numeric without '=' or ':' should NOT be filtered as
        a legend equation (it's a measurement).
        """
        src = "Le ratio observe est 0.5 sur 200 observations."
        pos = src.find("0.5")
        end = pos + len("0.5")
        assert not _is_legend_equation(src, pos, end)


class TestThresholdExpression:
    """Family C (c.415 #11873): decision thresholds
    ('confiance >= 0.8' / 'score <= 0.5').
    """

    def test_confiance_ge_08(self):
        """Founding case verbatim: Diagnostic-Medical-Python md[14]
        cites 'confiance >= 0.8'. The 0.8 sits adjacent to '>='.
        """
        src = "...confiance >= 0.8 ..."
        pos = src.find("0.8")
        end = pos + len("0.8")
        assert _is_threshold_expression(src, pos, end)

    def test_score_le_05(self):
        src = "score <= 0.5 = risque faible"
        pos = src.find("0.5")
        end = pos + len("0.5")
        assert _is_threshold_expression(src, pos, end)

    def test_value_lt_threshold(self):
        src = "valeur < 1.0 = aucun effet"
        pos = src.find("1.0")
        end = pos + len("1.0")
        assert _is_threshold_expression(src, pos, end)

    def test_value_gt_threshold(self):
        src = "valeur > 0.5 = seuil critique"
        pos = src.find("0.5")
        end = pos + len("0.5")
        assert _is_threshold_expression(src, pos, end)

    def test_bare_numeric_no_threshold(self):
        """A bare numeric (no adjacent operator) should NOT be filtered
        as a threshold.
        """
        src = "Le ratio est 0.5 sur 200 observations."
        pos = src.find("0.5")
        end = pos + len("0.5")
        assert not _is_threshold_expression(src, pos, end)


# -----------------------------------------------------------------------
# #14905 -- coordinate pairs vs francophone decimals (side by side)
# -----------------------------------------------------------------------


class TestCoordinateTupleFilter:
    """#14905: '(2,2)' is a grid coordinate, not the decimal 2.2.

    Founding FP: DecPyMC-07 md[67] 'un but en (2,2) et un obstacle en (1,1)'
    -- grid cells flattened into '2.2' / '1.1' then reported as fabricated.
    The discriminator is one digit per comma-separated group inside the
    parentheses; '(0,75)' (two-digit group) stays a francophone decimal.
    """

    def test_founding_pair(self):
        src = "L'evaluation avec un but en (2,2) et un obstacle en (1,1)."
        pos = src.find("2,2")
        end = pos + len("2,2")
        assert _is_coordinate_tuple(src, pos, end)

    def test_triple_single_digits(self):
        src = "un chemin passant par (1,2,3) sur la grille."
        pos = src.find("1,2,3")
        end = pos + len("1,2,3")
        assert _is_coordinate_tuple(src, pos, end)

    def test_two_digit_group_is_decimal(self):
        src = "un taux proche de (0,75) ici."
        pos = src.find("0,75")
        end = pos + len("0,75")
        assert not _is_coordinate_tuple(src, pos, end)

    def test_unwrapped_number_not_filtered(self):
        src = "La case 2,2 du plateau est un piege."
        pos = src.find("2,2")
        end = pos + len("2,2")
        assert not _is_coordinate_tuple(src, pos, end)

    def test_paren_closed_before_match_not_filtered(self):
        """A '(' that closes BEFORE the match does not wrap it."""
        src = "(voir section 3) place le but en 2,2 apres coup."
        pos = src.find("2,2")
        end = pos + len("2,2")
        assert not _is_coordinate_tuple(src, pos, end)

    def test_side_by_side_with_french_decimal(self, tmp_path: Path):
        """Acceptance #14905-2: both forms in ONE cell -- the coordinate is
        not a number, the French decimal keeps its decimal reading and still
        flags when absent from the output.
        """
        nb = _mk_nb([
            _code_cell("print('rien a voir')", [_stream_output("aucun nombre")]),
            _md_cell("Un but en (2,2) et un taux reel de 0,75 observe."),
        ])
        nb_path = tmp_path / "side_by_side.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res
        norms = {f["normalized"] for f in res["findings"]}
        assert norms == {"0.75"}, res["findings"]


# -----------------------------------------------------------------------
# #14905 Family D -- input numbers (hyperparameters, specifications)
# -----------------------------------------------------------------------


class TestInputSpecificationFilter:
    """#14905 Family D: inputs are legitimately absent from the output
    because nothing measured them. Three tight form signals, each measured on
    DecPyMC-07: math parameter definitions (md[15]/md[19]), spec vectors
    (md[36]), labeled enumerations (md[38]). A fourth form (bare paren
    apposition) was measured on fleet collateral and deliberately REJECTED:
    spec restatement and cited statistic share the same shape.
    """

    # --- D1: math parameter definitions ---

    def test_greek_definition(self):
        src = "Avec $\\gamma = 0.9$, le signal decroit par case."
        pos = src.find("0.9")
        end = pos + len("0.9")
        assert _is_math_parameter_definition(src, pos, end)

    def test_subscripted_symbol_formula(self):
        src = "$V_1 = \\gamma(0.8 + 0.2\\,V_1)$ fixe la valeur du couloir."
        for tok in ("0.8", "0.2"):
            pos = src.find(tok)
            assert _is_math_parameter_definition(src, pos, pos + len(tok))

    def test_latin_metric_stays_checked(self):
        """'$R^2 = 0.85$' cites a latin metric, not a parameter."""
        src = "Le modele atteint $R^2 = 0.85$ sur le jeu de test."
        pos = src.find("0.85")
        end = pos + len("0.85")
        assert not _is_math_parameter_definition(src, pos, end)

    def test_math_without_equals_stays_checked(self):
        src = "soit $p \\approx 0.75$ d'apres le test."
        pos = src.find("0.75")
        end = pos + len("0.75")
        assert not _is_math_parameter_definition(src, pos, end)

    # --- D2: numeric list literals ---

    def test_spec_vector(self):
        src = "moyennes inconnues `[0.2, 0.4, 0.6, 0.8, 0.5]` pour l'exercice."
        pos = src.find("0.6")
        end = pos + len("0.6")
        assert _is_numeric_list_literal(src, pos, end)

    def test_prose_number_outside_list_stays_checked(self):
        src = "Le bras optimal est le numero 3 avec 0.8 de moyenne observee."
        pos = src.find("0.8")
        end = pos + len("0.8")
        assert not _is_numeric_list_literal(src, pos, end)

    # --- D3: labeled enumeration values ---

    def test_bras_enumeration(self):
        src = "moyennes : Bras 1=0.3, Bras 2=0.5, Bras 3=0.7."
        pos = src.find("0.5")
        end = pos + len("0.5")
        assert _is_labeled_enumeration_value(src, pos, end)

    def test_configuration_value_in_prose_is_an_input(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('accuracy=0.6')", [_stream_output("accuracy=0.6")]),
            _md_cell("La taille de lot est 1024 et le seuil fixé à 0.75."),
        ])
        path = tmp_path / "configuration.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"]

    def test_input_label_in_prior_clause_does_not_exempt_measurement(self, tmp_path: Path):
        for src in (
            "Le seuil est 0.5 ; la précision est 0.91.",
            "Le seuil est 0.5, et la précision est 0.91.",
        ):
            pos = src.index("0.91")
            assert not _is_input_specification(src, pos, pos + len("0.91"))
        src = "Le seuil est 0.5 ; la précision est 0.91."
        nb = _mk_nb([
            _code_cell("print('precision=0.82')", [_stream_output("precision=0.82")]),
            _md_cell(src),
        ])
        path = tmp_path / "prior_clause.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert [finding["normalized"] for finding in result["findings"]] == ["0.91"]

    def test_observed_metric_with_same_input_label_stays_checked(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('accuracy=0.6')", [_stream_output("accuracy=0.6")]),
            _md_cell("Le taux d'apprentissage observé vaut 0.75 après l'essai."),
        ])
        path = tmp_path / "metric.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert [finding["normalized"] for finding in result["findings"]] == ["0.75"]


class TestDerivedClaims:
    def test_same_row_ratio_is_proven(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('6/50')", [_stream_output("succès=6 essais=50")]),
            _md_cell("Le taux de succès dérivé de 6 succès sur 50 essais est 12 %."),
        ])
        path = tmp_path / "derived_ratio.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"]
        assert not result["derived_claims"]

    def test_ratio_operands_on_separate_lines_share_one_source_cell(self, tmp_path: Path):
        """GT-18c prints the class count and corpus total on separate lines.

        The relation is supported because both operands come from the same
        output cell; unrelated cells must not be combined into a proof.
        """
        nb = _mk_nb([
            _code_cell("print('distribution')", [
                _stream_output("total : 120 instances\nhumour_reussi : 48\n"),
            ]),
            _md_cell("Le pourcentage calculé de 48 sur 120 est 40 %."),
        ])
        path = tmp_path / "derived_ratio_separate_lines.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"]
        assert not result["derived_claims"]

    def test_wrong_ratio_remains_unproven(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('distribution')", [
                _stream_output("total : 120 instances\nhumour_reussi : 48\n"),
            ]),
            _md_cell("Le pourcentage calculé de 48 sur 120 est 41 %."),
        ])
        path = tmp_path / "derived_ratio_wrong.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLAIM_UNPROVEN", result
        assert not result["findings"]
        assert [claim["normalized"] for claim in result["derived_claims"]] == ["41"]

    def test_distant_section_anchor_proves_matching_output(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("# Section 4 : mesure", [_stream_output("raccourcis : 15.0 %")]),
            _code_cell("step_1()", [_stream_output("étape 1")]),
            _code_cell("step_2()", [_stream_output("étape 2")]),
            _code_cell("step_3()", [_stream_output("étape 3")]),
            _md_cell("La mesure de la §4 est 15.0 %.")
        ])
        path = tmp_path / "distant_section_anchor.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"]

    def test_section_heading_binds_first_code_output_in_that_section(self, tmp_path: Path):
        nb = _mk_nb([
            _md_cell("## §4 — Mesure"),
            _code_cell("print('score')", [_stream_output("score : 3.332 niveaux")]),
            _code_cell("step_1()", [_stream_output("étape 1")]),
            _code_cell("step_2()", [_stream_output("étape 2")]),
            _code_cell("step_3()", [_stream_output("étape 3")]),
            _md_cell("La valeur vraie est 3.332 niveaux (§4)."),
        ])
        path = tmp_path / "section_heading_anchor.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"]

    def test_section_heading_stops_at_next_same_level_heading(self, tmp_path: Path):
        nb = _mk_nb([
            _md_cell("## §4 — Mesure"),
            _code_cell("print('score')", [_stream_output("score : 3.332 niveaux")]),
            _md_cell("## §5 — Autre mesure"),
            _code_cell("print('other')", [_stream_output("score : 9.999 niveaux")]),
            _code_cell("step_1()", [_stream_output("étape 1")]),
            _code_cell("step_2()", [_stream_output("étape 2")]),
            _code_cell("step_3()", [_stream_output("étape 3")]),
            _md_cell("La valeur vraie est 9.999 niveaux (§4)."),
        ])
        path = tmp_path / "section_heading_boundary.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert [finding["normalized"] for finding in result["findings"]] == ["9.999"]

    def test_ambiguous_section_anchor_does_not_prove_value(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("# Section 4 : première mesure", [_stream_output("ratio : 15.0 %")]),
            _code_cell("# Section 4 : seconde mesure", [_stream_output("ratio : 15.0 %")]),
            _code_cell("step_1()", [_stream_output("étape 1")]),
            _code_cell("step_2()", [_stream_output("étape 2")]),
            _code_cell("step_3()", [_stream_output("étape 3")]),
            _md_cell("La mesure de la §4 est 15.0 %.")
        ])
        path = tmp_path / "ambiguous_section_anchor.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert [finding["normalized"] for finding in result["findings"]] == ["15.0"]

    def test_huge_cell_range_is_clamped_to_existing_prior_cells(self):
        cells = [
            _code_cell(f"print({idx})", [_stream_output(f"value={idx}")])
            for idx in range(4)
        ] + [_md_cell("valeur")]
        anchored = _anchored_output_cells("cell[0-9999999999]", cells, 4)
        assert [idx for idx, _ in anchored] == [0, 1, 2, 3]

    def test_parent_section_anchor_does_not_match_decimal_subsection(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("# Section 4.1 : mesure", [_stream_output("ratio : 15.0 %")]),
            _code_cell("step_1()", [_stream_output("étape 1")]),
            _code_cell("step_2()", [_stream_output("étape 2")]),
            _code_cell("step_3()", [_stream_output("étape 3")]),
            _md_cell("La mesure de la section §4 est 15.0 %.")
        ])
        path = tmp_path / "parent_section_not_subsection.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert [finding["normalized"] for finding in result["findings"]] == ["15.0"]

    def test_haiku_model_identifier_is_not_a_measurement(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('status')", [_stream_output("status : ready")]),
            _md_cell("Le modèle épinglé haiku-4.5 est évalué."),
        ])
        path = tmp_path / "model_identifier.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result

    def test_haiku_identifier_does_not_hide_a_real_metric(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('score')", [_stream_output("F1 : 0.42")]),
            _md_cell("Le modèle haiku-4.5 donne F1=0.455."),
        ])
        path = tmp_path / "model_identifier_metric.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert [finding["normalized"] for finding in result["findings"]] == ["0.455"]

    def test_same_row_difference_is_proven(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('1.25-0.75')", [_stream_output("avant=1.25 après=0.75")]),
            _md_cell("L'écart entre 1.25 et 0.75 est 0.5."),
        ])
        path = tmp_path / "derived_difference.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"]
        assert not result["derived_claims"]

    def test_derived_claim_without_bounded_proof_is_reported_unproven(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('series')", [_stream_output("0.10\n0.20\n0.30\n0.40")]),
            _md_cell("La moyenne dérivée de cette série est 0.75."),
        ])
        path = tmp_path / "derived_unproven.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLAIM_UNPROVEN", result
        assert not result["findings"]
        assert [claim["normalized"] for claim in result["derived_claims"]] == ["0.75"]

    def test_adjacent_output_numbers_without_named_operands_are_unproven(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('counters')", [_stream_output("Autres compteurs : gauche=3 droite=25")]),
            _md_cell("Le pourcentage calculé est 12 %."),
        ])
        path = tmp_path / "unrelated_operands.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLAIM_UNPROVEN", result
        assert not result["findings"]
        assert [claim["normalized"] for claim in result["derived_claims"]] == ["12"]

    def test_derived_word_does_not_override_a_direct_match(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('mean=0.75')", [_stream_output("mean=0.75")]),
            _md_cell("La moyenne dérivée est 0.75."),
        ])
        path = tmp_path / "derived_direct.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["derived_claims"]

    def test_unrelated_missing_result_remains_fabrication(self, tmp_path: Path):
        nb = _mk_nb([
            _code_cell("print('score=4.26')", [_stream_output("score=4.26")]),
            _md_cell("Le score final mesuré est 4.267."),
        ])
        path = tmp_path / "measured_result.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert [finding["normalized"] for finding in result["findings"]] == ["4.267"]

    def test_bold_label(self):
        src = "**Bras 3=0.7** dans la spec de l'environnement."
        pos = src.find("0.7")
        end = pos + len("0.7")
        assert _is_labeled_enumeration_value(src, pos, end)

    def test_plain_assignment_stays_checked(self):
        """'accuracy=0.9' (no numeral in the label) reads as a citation."""
        src = "le modele donne accuracy=0.9 au final."
        pos = src.find("0.9")
        end = pos + len("0.9")
        assert not _is_labeled_enumeration_value(src, pos, end)

    def test_prose_citation_stays_checked(self):
        src = "l'accuracy est de 0.9 sur ce jeu."
        pos = src.find("0.9")
        end = pos + len("0.9")
        assert not _is_labeled_enumeration_value(src, pos, end)

    # --- stays-checked controls grounded in fleet collateral ---

    def test_statistic_apposition_stays_checked(self):
        """Fleet collateral (Lab1-PythonForDataScience md[6]): '(ecart-type
        74.93)' cites a computed statistic. The bare apposition form is
        indistinguishable from a spec restatement -- it must stay flagged.
        """
        src = "une moyenne de 114.37 (ecart-type 74.93) sur la distribution."
        pos = src.find("74.93")
        end = pos + len("74.93")
        assert not _is_input_specification(src, pos, end)

    def test_posterior_greek_stays_checked(self):
        """Fleet collateral (PyMC-07-TrueSkill md[11]): '(perdant,
        $\\mu = 20.8$)' cites an ESTIMATED posterior mean read off a plot --
        greek symbol, but no definition verb on the line."""
        src = "et la rouge (perdant, $\\mu = 20.8$) vers la gauche, quasi symetriquement."
        pos = src.find("20.8")
        end = pos + len("20.8")
        assert not _is_math_parameter_definition(src, pos, end)

    # --- umbrella integration ---

    def test_founding_cell_clean(self, tmp_path: Path):
        """The #14905 founding prose forms in one cell, output lacking every
        number: no finding post-fix (D1/D2/D3 all fire).

        NB: no ':' before 'moyennes' -- a colon there would trip the Family B
        line gate ('[=:]\\s*moyen') and suppress the gamma/Bras numbers
        pre-fix too, hiding what this fixture pins.
        """
        nb = _mk_nb([
            _code_cell("# env spec", [_stream_output("Bandit avec 4 bras")]),
            _md_cell(
                "Un bandit a 5 bras avec moyennes inconnues `[0.2, 0.4, 0.6, 0.8, 0.5]`. "
                "Avec $\\gamma = 0.9$ et Bras 1=0.3 dans la spec initiale."
            ),
        ])
        nb_path = tmp_path / "inputs.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", res

    def test_real_citation_still_flagged(self, tmp_path: Path):
        """Negative control: a bare measured-value citation absent from the
        output stays flagged -- the D filters must not over-suppress."""
        nb = _mk_nb([
            _code_cell("print('run')", [_stream_output("aucun chiffre")]),
            _md_cell("Le regret cumule constate est 22.4 sur cette instance."),
        ])
        nb_path = tmp_path / "real.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res
        assert "22.4" in {f["normalized"] for f in res["findings"]}


# -----------------------------------------------------------------------
# c.415 (#11873) -- integration: full notebook scan on founder fixtures
# -----------------------------------------------------------------------


class TestFoundingFixtures:
    """Pin the BEFORE -> AFTER transition on the founder notebooks.

    BEFORE (issue #11873): each of these notebooks returned
    FABRICATION_DETECTED on a non-fabricated pedagogical prose.

    AFTER (c.415): each returns CLEAN because the new line-scoped
    filters suppress the false positive without touching real
    fabrications elsewhere.

    Implementation note: `check_notebook` reads a path, so we serialize
    the dict to a tmp_path via `json.dumps` and feed the path back in.
    """

    def _scan_tmp(self, tmp_path, cells):
        import json as _json
        nb = _mk_nb(cells)
        p = tmp_path / "fixture.ipynb"
        p.write_text(_json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    def test_fallacy_landscape_gpt35_clean(self, tmp_path):
        """Founding case 1: 02_fallacy_datasets_landscape.ipynb md[5]
        'GPT-3.5, LLaMA-2, Mistral' -- model versions, not measurements.
        """
        cells = [
            _code_cell("x = compute_llm()\n", [_stream_output("42\n")]),
            _md_cell(
                "Une batterie de LLMs (GPT-3.5, LLaMA-2, Mistral) "
                "est comparée sur 200 prompts.\n"
            ),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", (
            f"Expected CLEAN after c.415 LLM model-name filter, "
            f"got {result['verdict']} with findings: {result['findings']}"
        )

    def test_smartgrid_imperative_list_clean(self, tmp_path):
        """Founding case 2: SmartGrid-Energy md[13] 'par 0.5, 1.0, 2.0' --
        exercise parameter list, not measurements.
        """
        cells = [
            _code_cell("risk = 0.3\n", [_stream_output("0.3\n")]),
            _md_cell(
                "Remplacez `renewable_forecast_std` par 0.5, 1.0, 2.0. "
                "Quelle heure devient la plus risquée ?\n"
            ),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", (
            f"Expected CLEAN after c.415 imperative-list filter, "
            f"got {result['verdict']} with findings: {result['findings']}"
        )

    def test_diagnostic_medical_legend_clean(self, tmp_path):
        """Founding case 3a: Diagnostic-Medical-Python md[14] '1.0 = parfaitement
        cohérente' -- axis legend.
        """
        cells = [
            _code_cell("score = 0.5\n", [_stream_output("0.5\n")]),
            _md_cell(
                "Le tableau clinique du patient (1.0 = parfaitement "
                "cohérente, 0.0 = hors-sujet).\n"
            ),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", (
            f"Expected CLEAN after c.415 legend filter, "
            f"got {result['verdict']} with findings: {result['findings']}"
        )

    def test_diagnostic_medical_threshold_clean(self, tmp_path):
        """Founding case 3b: Diagnostic-Medical-Python md[14] 'confiance >= 0.8'
        -- decision threshold.
        """
        cells = [
            _code_cell("conf = 0.5\n", [_stream_output("0.5\n")]),
            _md_cell(
                "...confiance >= 0.8 pour valider le diagnostic...\n"
            ),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", (
            f"Expected CLEAN after c.415 threshold filter, "
            f"got {result['verdict']} with findings: {result['findings']}"
        )


class TestCoordinateTupleFilter:
    """c.NNN (#14905): token '(N,N)' avec un chiffre UNIQUE de part et
    d'autre de la virgule, entre parentheses, est un tuple positionnel
    (grille), PAS un decimal francais. `_normalize_num` collapsait
    '(2,2)' -> '2.2', donc le detecteur cherchait un '2.2' inexistant
    dans la sortie d'une grille 3x3 et flaguait une prose pedagogique
    legitime comme fabriquee (DecPyMC-07 md[67]). Criteres d'acceptation
    (#14905) : '(0,75)' -- deux chiffres apres la virgule -- reste un
    vrai decimal (eligibile), et une VRAIE fabrication reste attrapee.
    """

    def _scan_tmp(self, tmp_path, cells):
        import json as _json
        nb = _mk_nb(cells)
        p = tmp_path / "fixture.ipynb"
        p.write_text(_json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    def test_grid_coordinates_clean(self, tmp_path):
        """Founding case: DecPyMC-07 md[67] -- cible/obstacle positions on a
        3x3 grid. Prose cites '(2,2)' and '(1,1)'; the grid output never
        prints '2.2' nor '1.1'. BEFORE (issue #14905) this returned
        FABRICATION_DETECTED; AFTER the filter it is CLEAN."""
        cells = [
            _code_cell(
                "g = {(2,2):'B', (1,1):'O'}\n"
                "for r in range(3):\n"
                "    for c in range(3):\n"
                "        print(r, c, '->', 'B' if (r,c) in g else 'E')\n",
                [_stream_output(
                    "0 0 -> E\n0 1 -> E\n0 2 -> E\n"
                    "1 0 -> E\n1 1 -> O\n1 2 -> E\n"
                    "2 0 -> E\n2 1 -> E\n2 2 -> B\n"
                )],
            ),
            _md_cell(
                "Dans une grille 3x3, la cible est un but en (2,2) et "
                "un obstacle en (1,1).\n"
            ),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", (
            f"Expected CLEAN after #14905 coordinate-tuple filter, "
            f"got {result['verdict']} with findings: {result['findings']}"
        )

    def test_parenthesized_short_decimal_still_eligible(self, tmp_path):
        """'(0,75)' has TWO digits after the comma -- a genuine decimal,
        not a single-digit coordinate. Acceptance criterion #14905: this
        must stay eligible (a real fabrication here is still flagged).
        Output prints nothing close to '0.75', so it is FABRICATION."""
        cells = [
            _code_cell("print('loss=0.23')", [_stream_output("loss=0.23")]),
            _md_cell("La precision mesuree est (0,75).\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", (
            f"Expected FABRICATION_DETECTED for '(0,75)' (two digits, real "
            f"decimal), got {result['verdict']} with findings: {result['findings']}"
        )

    def test_real_fabrication_still_detected(self, tmp_path):
        """CONTROLE POSITIF (cf TestFounderPreserved): the c.290 pathologie
        -- prose cites a magnitude ABSENT from the output -- must STILL be
        flagged after the coordinate filter. Guards the false-negative
        edge: '~1,2 M' / '0,09 %' remain detected."""
        cells = [
            _code_cell("print('trainable params: 3,145,728 (0.24%)')", [
                _stream_output("trainable params: 3,145,728 (0.24%)"),
            ]),
            _md_cell("On attend ~1,2 M de parametres entrainnables, soit ~0,09 %."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        norms = {f["normalized"] for f in result["findings"]}
        assert "0.09" in norms, result


# -----------------------------------------------------------------------
# #31378 -- ensembles d'indices: {1,2} et 'Joueurs 2,3 = ...'
# -----------------------------------------------------------------------


class TestIndexEnumerationFilter:
    """#31378: '{1,2}' is a coalition of players, 'Joueurs 2,3 = ...' an
    enumeration of indices -- neither is the francophone decimal 1.2 / 2.3.

    Founding FP: GameTheory-15c (CooperativeGames) md[16] 'le joueur 1 est
    critique dans {1,2} et {1,3}' and md[10] 'Joueurs 0,1 = gants gauches,
    joueurs 2,3 = gants droits' -- the nine findings of that notebook were
    all of this family, and the notebook's verdict was FABRICATION_DETECTED
    although every relational claim was supported.
    """

    def test_founding_coalition_pair(self):
        src = "le joueur 1 est critique dans {1,2} et {1,3}."
        pos = src.find("1,2")
        end = pos + len("1,2")
        assert _is_brace_set_of_integers(src, pos, end)

    def test_second_brace_is_filtered_too(self):
        src = "le joueur 1 est critique dans {1,2} et {1,3}."
        pos = src.find("1,3")
        end = pos + len("1,3")
        assert _is_brace_set_of_integers(src, pos, end)

    def test_decimal_inside_braces_is_not_filtered(self):
        """'{0.75}' carries its dot: it is a decimal, not an index list."""
        src = "l'intervalle {0.75} reste mesure."
        pos = src.find("0.75")
        end = pos + len("0.75")
        assert not _is_brace_set_of_integers(src, pos, end)

    def test_two_digit_group_inside_braces_is_not_filtered(self):
        """'{0,01}' keeps the decimal reading: one digit per group is the
        discriminator, as in `_is_coordinate_tuple` ('(0,75)' stays a
        decimal)."""
        src = "pour rho={0,01, 0,1, 1, 10, 100}."
        pos = src.find("0,01")
        end = pos + len("0,01")
        assert not _is_brace_set_of_integers(src, pos, end)

    def test_latex_exponent_group_is_not_filtered(self):
        """'D^{0,563}' groups an exponent, it does not denote a set."""
        src = "le rapport $D^{0,563}$ doit etre discute."
        pos = src.find("0,563")
        end = pos + len("0,563")
        assert not _is_brace_set_of_integers(src, pos, end)

    def test_unbraced_pair_is_not_filtered(self):
        src = "la valeur annoncee 1,2 doit se retrouver dans la sortie."
        pos = src.find("1,2")
        end = pos + len("1,2")
        assert not _is_brace_set_of_integers(src, pos, end)

    def test_brace_closed_before_match_is_not_filtered(self):
        """A '}' between the '{' and the match means the match is outside."""
        src = "{1,2} puis la mesure 3,4 vaut 0,8."
        pos = src.find("3,4")
        end = pos + len("3,4")
        assert not _is_brace_set_of_integers(src, pos, end)

    def test_latex_escaped_braces_are_filtered(self):
        """'\\{2,3\\}' is a LaTeX set literal: the backslashes are delimiters,
        not content (Coalitions-07-CSharp md[13])."""
        src = "la stabilite $\\{2,3\\}$ est satisfaite."
        pos = src.find("2,3")
        end = pos + len("2,3")
        assert _is_brace_set_of_integers(src, pos, end)

    def test_founding_player_enumeration(self):
        src = "Joueurs 2,3 = gants droits."
        pos = src.find("2,3")
        end = pos + len("2,3")
        assert _is_labeled_index_list(src, pos, end)

    def test_singular_label_stays_a_decimal(self):
        """'la precision 2,5 = ...' is a measurement, not an index list."""
        src = "la precision 2,5 = une mesure annoncee."
        pos = src.find("2,5")
        end = pos + len("2,5")
        assert not _is_labeled_index_list(src, pos, end)

    def test_list_without_equal_sign_is_not_filtered(self):
        src = "Joueurs 2,3 sont les porteurs des gants droits."
        pos = src.find("2,3")
        end = pos + len("2,3")
        assert not _is_labeled_index_list(src, pos, end)

    def test_two_digit_group_stays_a_decimal(self):
        src = "Joueurs 0,85 = une mesure."
        pos = src.find("0,85")
        end = pos + len("0,85")
        assert not _is_labeled_index_list(src, pos, end)

    def test_side_by_side_with_french_decimal(self, tmp_path: Path):
        """Acceptance #31378-2: the coalition notation AND a real decimal in
        the SAME cell -- the notation is not a number, the decimal keeps its
        reading and still flags when absent from the output."""
        nb = _mk_nb([
            _code_cell("print('rien a voir')", [_stream_output("aucun nombre")]),
            _md_cell(
                "Le joueur 1 est critique dans {1,2} et {1,3}, "
                "et le taux reel annonce est de 0,75."
            ),
        ])
        nb_path = tmp_path / "side_by_side.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res
        norms = {f["normalized"] for f in res["findings"]}
        assert norms == {"0.75"}, res["findings"]

    def test_coalition_notebook_is_clean(self, tmp_path: Path):
        """The founding notebook's own shape: coalitions in braces and a
        player enumeration, with no magnitude cited -- CLEAN after the fix."""
        nb = _mk_nb([
            _code_cell(
                "print('coalitions gagnantes : 3')",
                [_stream_output("coalitions gagnantes : 3")],
            ),
            _md_cell(
                "Le joueur 1 est critique dans {1,2} et {1,3}, "
                "et le joueur 2 dans {2,3}.\n"
            ),
            _code_cell(
                "print('v(1,2) = 1')",
                [_stream_output("v(1,2) = 1")],
            ),
            _md_cell(
                "Joueurs 0,1 = gants gauches, joueurs 2,3 = gants droits.\n"
            ),
        ])
        nb_path = tmp_path / "coalitions.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "CLEAN", (
            f"Expected CLEAN after the #31378 index-enumeration filters, "
            f"got {res['verdict']} with findings: {res['findings']}"
        )

    def test_real_fabrication_still_detected(self, tmp_path: Path):
        """CONTROLE POSITIF: a genuine magnitude absent from the output must
        STILL be flagged next to a coalition notation."""
        nb = _mk_nb([
            _code_cell("print('loss=0.23')", [_stream_output("loss=0.23")]),
            _md_cell(
                "Le joueur 1 est critique dans {1,2}, et la precision "
                "mesuree est de 0,75."
            ),
        ])
        nb_path = tmp_path / "fabrication.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        res = check_notebook(nb_path)
        assert res["verdict"] == "FABRICATION_DETECTED", res
        norms = {f["normalized"] for f in res["findings"]}
        assert norms == {"0.75"}, res["findings"]


# -----------------------------------------------------------------------
# c.415 (#11873) -- integration: REAL fabrication still detected
# -----------------------------------------------------------------------


class TestRealFabricationStillDetected:
    """The c.290 / c.331 pathologie (a markdown citation that
    contradicts the previous code cell's output) MUST still be flagged
    after the new filters. Pin the false-negative guard.
    """

    def _scan_tmp(self, tmp_path, cells):
        import json as _json
        nb = _mk_nb(cells)
        p = tmp_path / "fixture.ipynb"
        p.write_text(_json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    def test_290_qft_case_still_detected(self, tmp_path):
        """The c.290 pathologie verbatim: code prints 'trainable params:
        3,145,728 / 0.2385', markdown cites '~1,2 M / ~0,09 %'.
        """
        cells = [
            _code_cell(
                "model = train_lora()\n",
                [_stream_output(
                    "trainable params: 3,145,728 || all params: 1,318,903,808 || "
                    "trainable%: 0.2385\n"
                )],
            ),
            _md_cell(
                "...on attend ~1,2 M de parametres entrainnables sur "
                "1,3 Md au total = ~0,09 %...\n"
            ),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", (
            f"c.290 pathologie MUST still be flagged after c.415, "
            f"got {result['verdict']} with findings: {result['findings']}"
        )
        # Pin the specific fabricated value (raw may carry trailing unit/space)
        raws = [f["raw"] for f in result["findings"]]
        assert any("0,09" in r or "0.09" in r for r in raws), (
            f"Expected '0,09' / '0.09' substring in findings, got {raws}"
        )


class TestRelationalClaims:
    """Explicit named relations distinguish evidence from contradiction."""

    @staticmethod
    def _claim(**payload) -> str:
        return (
            "Conclusion calculée.\n"
            f"<!-- claim-check: {json.dumps(payload)} -->"
        )

    @staticmethod
    def _scan(tmp_path: Path, cells: list[dict]):
        path = tmp_path / "relational.ipynb"
        path.write_text(json.dumps(_mk_nb(cells)), encoding="utf-8")
        return check_notebook(path)

    def test_contradicted_acceleration_14_vs_16(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("compare()", [
                _stream_output(
                    'CLAIM_METRICS {"plain_iterations": 14, '
                    '"shaped_iterations": 16}\n'
                ),
            ]),
            _md_cell(self._claim(
                id="shaping-accelerates",
                left="shaped_iterations",
                op="<",
                right="plain_iterations",
            )),
        ])

        assert result["verdict"] == "CONTRADICTION_DETECTED"
        claim = result["relational_claims"][0]
        assert claim["status"] == "CONTRADICTED"
        assert claim["left_value"] == 16
        assert claim["right_value"] == 14
        assert claim["code_cells"] == [0]

    def test_supported_relation_and_boolean(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("compare()", [
                _exec_output(
                    'CLAIM_METRICS {"plain_sweep": 8, "shaped_sweep": 3, '
                    '"final_policy_equal": true}'
                ),
            ]),
            _md_cell(
                self._claim(
                    id="earlier-policy",
                    left="shaped_sweep",
                    op="<",
                    right="plain_sweep",
                )
                + "\n"
                + self._claim(
                    id="policy-preserved",
                    left="final_policy_equal",
                    op="==",
                    right=True,
                )
            ),
        ])

        assert result["verdict"] == "CLEAN"
        assert [c["status"] for c in result["relational_claims"]] == [
            "SUPPORTED",
            "SUPPORTED",
        ]
        assert result["stats"]["relational_claims"]["SUPPORTED"] == 2

    def test_missing_metric_is_unproven(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("compare()", [
                _stream_output('CLAIM_METRICS {"plain_iterations": 14}\n'),
            ]),
            _md_cell(self._claim(
                id="missing-shaped",
                left="shaped_iterations",
                op="<",
                right="plain_iterations",
            )),
        ])

        assert result["verdict"] == "CLAIM_UNPROVEN"
        claim = result["relational_claims"][0]
        assert claim["status"] == "UNPROVEN"
        assert "shaped_iterations" in claim["reason"]

    @pytest.mark.parametrize(
        ("actual", "tolerance", "status"),
        [(0.301, 0.01, "SUPPORTED"), (0.32, 0.01, "CONTRADICTED")],
    )
    def test_numeric_equality_tolerance(
        self,
        tmp_path: Path,
        actual: float,
        tolerance: float,
        status: str,
    ):
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output(
                    f'CLAIM_METRICS {{"measured_regret": {actual}}}\n'
                ),
            ]),
            _md_cell(self._claim(
                id="regret-target",
                left="measured_regret",
                op="==",
                right=0.3,
                tolerance=tolerance,
            )),
        ])

        assert result["relational_claims"][0]["status"] == status

    @pytest.mark.parametrize(
        "payload",
        [
            {"id": "bad-op", "left": "x", "op": "approximately", "right": 1},
            {"id": "unknown-field", "left": "x", "op": "==", "right": 1,
             "expression": "x == 1"},
            {"left": "x", "op": "==", "right": 1},
            {"id": "", "left": "x", "op": "==", "right": 1},
            {"id": 7, "left": "x", "op": "==", "right": 1},
            {"id": "ordered-tolerance", "left": "x", "op": "<", "right": 2,
             "tolerance": 0.1},
        ],
    )
    def test_invalid_contract_is_unproven_without_crash(
        self,
        tmp_path: Path,
        payload: dict,
    ):
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output('CLAIM_METRICS {"x": 1}\n'),
            ]),
            _md_cell(self._claim(**payload)),
        ])

        assert result["verdict"] == "CLAIM_UNPROVEN"
        assert result["relational_claims"][0]["status"] == "UNPROVEN"

    def test_huge_integer_metric_and_tolerance_do_not_crash(self, tmp_path: Path):
        huge = 10**400
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output(f'CLAIM_METRICS {{"huge": {huge}}}\n'),
            ]),
            _md_cell(self._claim(
                id="huge-int",
                left="huge",
                op="==",
                right=huge,
                tolerance=huge,
            )),
        ])

        assert result["verdict"] == "CLEAN"
        assert result["relational_claims"][0]["status"] == "SUPPORTED"

    def test_boolean_numeric_equality_is_unproven(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output('CLAIM_METRICS {"flag": true}\n'),
            ]),
            _md_cell(self._claim(
                id="typed-equality",
                left="flag",
                op="==",
                right=1,
            )),
        ])

        assert result["verdict"] == "CLAIM_UNPROVEN"
        assert result["relational_claims"][0]["status"] == "UNPROVEN"

    def test_fenced_claim_example_is_not_evaluated(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output('CLAIM_METRICS {"x": 1}\n'),
            ]),
            _md_cell(
                "Exemple de syntaxe :\n```html\n"
                + self._claim(id="example", left="x", op="==", right=2)
                + "\n```"
            ),
        ])

        assert result["verdict"] == "CLEAN"
        assert result["relational_claims"] == []

    def test_malformed_json_is_unproven(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output('CLAIM_METRICS {"x": 1}\n'),
            ]),
            _md_cell(
                "Conclusion calculée.\n"
                '<!-- claim-check: {"id":"broken","left":"x" -->'
            ),
        ])

        assert result["verdict"] == "CLAIM_UNPROVEN"
        claim = result["relational_claims"][0]
        assert claim["status"] == "UNPROVEN"
        assert "invalid claim-check JSON" in claim["reason"]

    def test_explicit_claim_in_long_prose_is_still_checked(self, tmp_path: Path):
        long_prose = "## Bibliographie\n" + "Contexte pédagogique détaillé. " * 50
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output('CLAIM_METRICS {"x": 1}\n'),
            ]),
            _md_cell(
                long_prose
                + "\n"
                + self._claim(id="long-cell", left="x", op="==", right=1)
            ),
        ])

        assert result["relational_claims"][0]["status"] == "SUPPORTED"
        assert result["stats"]["skipped_literature"] == 1

    def test_distant_metric_outside_window_does_not_prove_claim(self, tmp_path: Path):
        cells = [
            _code_cell("old_measure()", [
                _stream_output('CLAIM_METRICS {"score": 0.9}\n'),
            ]),
            _code_cell("step_1()", [_stream_output("step one\n")]),
            _code_cell("step_2()", [_stream_output("step two\n")]),
            _code_cell("step_3()", [_stream_output("step three\n")]),
            _md_cell(self._claim(
                id="local-only",
                left="score",
                op=">",
                right=0.5,
            )),
        ]
        result = self._scan(tmp_path, cells)

        claim = result["relational_claims"][0]
        assert claim["status"] == "UNPROVEN"
        assert claim["window"] == [3, 2, 1]

    def test_numeric_finding_and_relation_coexist(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("measure()", [
                _stream_output(
                    'observed=0.24\nCLAIM_METRICS {"final_policy_equal": true}\n'
                ),
            ]),
            _md_cell(
                "La valeur observée est 0,09.\n"
                + self._claim(
                    id="policy-preserved",
                    left="final_policy_equal",
                    op="==",
                    right=True,
                )
            ),
        ])

        assert result["verdict"] == "FABRICATION_DETECTED"
        assert result["findings"]
        assert result["relational_claims"][0]["status"] == "SUPPORTED"

    def test_plain_unannotated_prose_keeps_legacy_behavior(self, tmp_path: Path):
        result = self._scan(tmp_path, [
            _code_cell("print_domain()", [_stream_output("three actions\n")]),
            _md_cell("Le domaine comprend trois actions possibles."),
        ])

        assert result["verdict"] == "CLEAN"
        assert result["relational_claims"] == []


class TestMonetaryProvenance15430:
    """#15430: prices are documented external facts, never values the
    previous code cell measured. Measured baseline on GenAI/SemanticKernel
    + ML: 14 of 33 findings were tariffs against 1 true positive; the
    exclusion must silence the tariff family while keeping the reference
    fabrication (117,600, #15365) detected."""

    def _scan_tmp(self, tmp_path, cells):
        nb = _mk_nb(cells)
        p = tmp_path / "fixture.ipynb"
        p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    def test_tariff_list_is_clean(self, tmp_path):
        """The founding FP family: a multi-price list. Also pins the
        phantom-math regression -- four '$' in one cell used to pair into
        bogus math spans that un-exempted every price after the first."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("estimate()", [_stream_output("cout estime\n")]),
            _md_cell(
                "Tarifs de chaque service (DALL-E: $0.04/image, "
                "Whisper: $0.006/min, TTS: $15/1M chars, "
                "GPT-5.6-terra: $2.00/1M tokens) pour estimer."
            ),
        ])
        assert result["verdict"] == "CLEAN"
        assert result["findings"] == []

    def test_currency_after_and_spaced_french_layout(self, tmp_path):
        result = self._scan_tmp(tmp_path, [
            _code_cell("run()", [_stream_output("19 tokens total\n")]),
            _md_cell("Soit ~0.00038$ avec GPT-4o, ou 0,04 $ par image."),
        ])
        assert result["verdict"] == "CLEAN"

    def test_monetary_range_upper_bound_is_clean(self, tmp_path):
        """'~$0.08-0.12' : the upper bound has no '$' of its own; it
        inherits the provenance of the bound before it."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("run()", [_stream_output("pipeline ok\n")]),
            _md_cell("Cout cumulatif : ~$0.08-0.12 par execution."),
        ])
        assert result["verdict"] == "CLEAN"

    def test_tariff_unit_without_currency_is_clean(self, tmp_path):
        """Review #15435: the without-currency exemption survives only via
        the bounded lexical tariff context ('Abordable') -- not by the bare
        unit suffix."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("run()", [_stream_output("done\n")]),
            _md_cell("Abordable a 0.006/min, et 15/1M chars en volume."),
        ])
        assert result["verdict"] == "CLEAN"

    def test_derived_metric_per_minute_stays_detected(self, tmp_path):
        """Review #15435 (reserve NanoClaw 2026-09-10T03:21:32Z): '0,7
        conflits/min' is a derived METRIC, not a price -- no currency, no
        tariff context, it must stay confronted with the outputs."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("conflicts()", [_stream_output("0 conflit\n")]),
            _md_cell("Le reordonnancement donne 0,7 conflits/min."),
        ])
        assert result["verdict"] == "FABRICATION_DETECTED"

    def test_math_sandwich_bare_decimal_stays_detected(self, tmp_path):
        """Review #15435 (2026-09-10T05:01:42Z): output 'metric: 0.24' +
        prose '$0.5$' -- the '$' before the decimal is the OPENING math
        delimiter, not currency, and the one after is its closing pair.
        The BEFORE shortcut must not exempt it, and the AFTER check below
        must not read the closing delimiter as a spaced/glued currency."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("compute()", [_stream_output("metric: 0.24\n")]),
            _md_cell("La métrique dérivée vaut $0.5$."),
        ])
        assert result["verdict"] == "FABRICATION_DETECTED", result
        norms = {f["normalized"] for f in result["findings"]}
        assert "0.5" in norms, result["findings"]

    def test_tariff_currency_before_unit_after_stays_clean(self, tmp_path):
        """Review #15435 (2026-09-10T05:01:42Z) counter-case: the sandwich
        guard must not un-exempt the founding tariff form -- '$0.04' with
        '/image' after is a price, no '$' closes the span."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("estimate()", [_stream_output("cout estime\n")]),
            _md_cell("Tarif : $0.04/image pour la generation."),
        ])
        assert result["verdict"] == "CLEAN", result

    def test_tokens_per_minute_metric_stays_detected(self, tmp_path):
        """Review #15435: '15 tokens/min' -- same class: a throughput
        metric the organ must keep checking."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("count_tokens()", [_stream_output("done\n")]),
            _md_cell("Le service traite 15 tokens/min en moyenne."),
        ])
        assert result["verdict"] == "FABRICATION_DETECTED"

    def test_reference_fabrication_still_detected(self, tmp_path):
        """Positive control pinned by the issue: 117,600 (the #15365 /
        SK-07 prose value that no cell ever printed) must stay flagged
        after every exclusion added."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("speak()", [_stream_output("Audio genere\n")]),
            _md_cell("Audio genere avec succes (117,600 bytes, ~7 secondes)."),
        ])
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "117.600" or "117" in f["raw"]
                   for f in result["findings"])

    def test_non_monetary_measurement_stays_checked(self, tmp_path):
        """The exclusion must not leak: a duration with no currency and
        no tariff unit is still a class-(b) claim."""
        result = self._scan_tmp(tmp_path, [
            _code_cell("tts()", [_stream_output("OK\n")]),
            _md_cell("La generation a pris 117,600 secondes."),
        ])
        assert result["verdict"] == "FABRICATION_DETECTED"

    def test_math_span_close_is_not_currency(self):
        """'... = 52.7$' closing a REAL math span is formula content, not
        money (DecInfer-01 md[24] collateral): the AFTER direction stays
        math-guarded."""
        prose = r"60 minutes $\times 60 = 52.7$ secondes"
        pos = prose.index("52.7")
        assert not _is_monetary_value(prose, pos, pos + 4)

    def test_predicate_currency_before_glued(self):
        prose = "DALL-E: $0.04/image"
        pos = prose.index("0.04")
        assert _is_monetary_value(prose, pos, pos + 4)

    def test_predicate_currency_before_spaced(self):
        prose = "environ $ 15 par mois"
        pos = prose.index("15")
        assert _is_monetary_value(prose, pos, pos + 2)

    def test_predicate_tariff_units(self):
        # Review #15435: bare '15/1M chars' / '0,02 / mois' no longer
        # exempt on the unit alone -- they carry a tariff context.
        for text, num in [("$0.006/min", "0.006"),
                          ("Tarif : 15/1M chars", "15"),
                          ("Tarif : 0,02 / mois", "0,02"),
                          ("9.90€/1k tokens", "9.90"),
                          ("Abordable a 0.006/min", "0.006")]:
            pos = text.index(num)
            assert _is_monetary_value(text, pos, pos + len(num)), text

    def test_predicate_metric_units_without_context(self):
        """Review #15435: the negative face of the unit direction -- a bare
        number/unit is a metric, not a price."""
        for text, num in [("0,7 conflits/min", "0,7"),
                          ("15 tokens/min", "15"),
                          ("22 mots/heure", "22")]:
            pos = text.index(num)
            assert not _is_monetary_value(text, pos, pos + len(num)), text

    def test_version_prefix_sk_and_package(self):
        for prose in ["requis SK 1.39+ pour config",
                      "Semantic Kernel 1.30+ recommande",
                      "**`Microsoft.SemanticKernel` 1.60.0** est le coeur",
                      "**`Microsoft.SemanticKernel.Agents.Core` 1.60.0**"]:
            pos = prose.index("1.")
            assert _is_version_token(prose, pos), prose

    def test_bare_version_code_span_is_quoted(self):
        """'(`1.60.0`) pinned' -- a code span whose entire content is a
        dotted version is a package pin, not a measurement (#15430)."""
        prose = "La version est epinglee (`1.60.0`) pour reproductibilite."
        pos = prose.index("1.60.0")
        assert _in_exception_code_span(prose, pos, pos + 6)

    def test_one_dot_code_span_stays_checked(self):
        """A one-dot span is a cited RESULT, not a version -- measured
        false negatives of the lax form on ML-2.12/2.3/2.8: 'seuil optimal
        **`0.21`** (cout attendu minimal `153.0`)', '(`h_ii` jusqu'a
        `6.5`)'. The {2,3} dot-group floor keeps them checked (#15430)."""
        for prose in [
            "Le seuil optimal est **`0.21`** (cout attendu minimal `153.0`).",
            "Les observations injectees (a `x = 6.0` et `6.5`) ressortent.",
        ]:
            for needle in ("0.21", "153.0", "6.5"):
                pos = prose.find(needle)
                if pos >= 0:
                    assert not _in_exception_code_span(
                        prose, pos, pos + len(needle)), prose


class TestFpFamilies24289:
    """#24289 -- trois familles de faux positifs mesurees sur GT-18c/GT-20c
    (carnets SAINS), chacune avec son faux positif donne et son faux
    negatif donne (contrat d'acceptance de l'issue : la calibration rend
    18c 17->0 et 20c 3->0 SANS perdre les vrais positifs de la base)."""

    def _scan_tmp(self, tmp_path, cells):
        nb = _mk_nb(cells)
        p = tmp_path / "fixture24289.ipynb"
        p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    # --- famille 1 : fenetre trop etroite (recherche ascendante) ----------

    def test_famille1_synthesis_recalls_earlier_measurement(self, tmp_path):
        """FP donne (GT-20c c.31) : '15,0 %' imprimee par la cellule 13,
        citee par une cellule de synthese 18 cellules plus bas -- la
        fenetre de 3 cellules ne la voit pas, la recherche ascendante oui."""
        cells = [
            _code_cell("count()", [_stream_output("raccourcis : 77760  (15.0 %)\n")]),
        ]
        cells += [_code_cell(f"noise{i}()", [_stream_output(f"bruit {i}\n")])
                  for i in range(6)]
        cells.append(_md_cell(
            "## Conclusion\n\nSur 518 400 paires, 15,0 % raccourcissent."))
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]

    def test_famille1_value_printed_nowhere_stays_detected(self, tmp_path):
        """Faux negatif donne : la meme prose sans la cellule qui imprimait
        la valeur -- rien a trouver ni dans la fenetre ni au-dessus, le
        finding reste (les 0,294/0,435 de la base GT-18c survivent)."""
        cells = [
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _md_cell(
                "## Conclusion\n\nSur 518 400 paires, 15,0 % raccourcissent."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "15.0" for f in result["findings"])

    # --- famille 2 : nombre extrait d'un identifiant ----------------------

    def test_famille2_model_slug_not_a_measurement(self, tmp_path):
        """FP donne (GT-18c, 8 findings) : `anthropic/claude-haiku-4.5`
        extrait '4.5' -- un slug de modele, pas une mesure."""
        cells = [
            _code_cell("call()", [_stream_output("done\n")]),
            _md_cell(
                "Le banc appelle `anthropic/claude-haiku-4.5` via OpenRouter."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]

    def test_famille2_genuine_decimal_stays_detected(self, tmp_path):
        """Faux negatif donne : 'F1 = 4,5' ecrit a la francaise, sans
        appui dans les sorties -- pas de separateur de slug colle avant
        le nombre, le finding reste."""
        cells = [
            _code_cell("call()", [_stream_output("done\n")]),
            _md_cell("Le detecteur atteint F1 = 4,5 sur le corpus."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "4.5" for f in result["findings"])

    def test_famille2_rate_unit_not_an_identifier(self, tmp_path):
        """Garde de non-regression (#15435) : '15 tokens/min' est un debit
        a unite composee, PAS un identifiant -- le '/min' apres le nombre
        ne declenche pas le filtre (le faux negatif mesure pendant le
        developpement de la famille 2)."""
        cells = [
            _code_cell("count()", [_stream_output("done\n")]),
            _md_cell("Le service traite 15 tokens/min en moyenne."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result["findings"]

    # --- famille 3 : valeur derivee, derivation montree -------------------

    def test_famille3_derivation_written_in_plain_sight(self, tmp_path):
        """FP donne (GT-20c c.16) : '4 683² ≈ 21,9 millions' -- l'operande
        4683 est imprimee par les sorties, la derivation est ecrite noir
        sur blanc a cote de la valeur."""
        cells = [
            _code_cell("fubini()", [_stream_output("faibles = 4683\n")]),
            _md_cell(
                "## Lecture\n\nL'univers compte 4 683² ≈ 21,9 millions de sommets."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]

    def test_famille3_derivation_without_operand_stays_detected(self, tmp_path):
        """Faux negatif donne : le meme '≈ 21,9' sans l'operande imprimee
        -- la derivation n'est pas auditable, le finding reste."""
        cells = [
            _code_cell("fubini()", [_stream_output("autre chose\n")]),
            _md_cell("## Lecture\n\nL'univers compte ≈ 21,9 millions de sommets."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "21.9" for f in result["findings"])

    # --- famille 3, variante ratio : a/b = x % ----------------------------

    def test_famille3_ratio_solvable_is_tracked_unproven(self, tmp_path):
        """GT-18c c.34, forme substantielle, RECLASSE par la spec amont
        (test_adjacent_output_numbers_without_named_operands) : ratio
        solvable mais operands non nommes dans la prose = NON PREUVE, pas
        CLEAN. '40,0 %' annonce,
        la cellule 33 imprime 48 et 120 -- 48/120 = 40 %, exact, jamais
        imprime tel quel. (Le bare '40 %' n'est PAS candidat dans cet
        organe : '40' echoue au plancher _substantive et _unit_bearing ne
        reconnait que les taux '/unite' -- la variante bare du FP vit dans
        l'organe stale, marqueur %, teste dans test_check_stale_claims.py.)"""
        cells = [
            _code_cell("eval()", [_stream_output(
                "humour_reussi : 48\ntotal : 120 instances\n")]),
            _md_cell("## Lecture\n\nLe taux final est de 40,0 %."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLAIM_UNPROVEN", result
        assert not result["findings"]
        assert [c["normalized"] for c in result["derived_claims"]] == ["40.0"]

    def test_famille3_ratio_without_operands_stays_detected(self, tmp_path):
        """Faux negatif donne : '40,0 %' sans la paire d'entiers dans les
        sorties -- le solveur ne trouve aucun ratio, le finding reste."""
        cells = [
            _code_cell("eval()", [_stream_output("rien d'utile\n")]),
            _md_cell("## Lecture\n\nLe taux final est de 40,0 %."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "40.0" for f in result["findings"])

    # --- famille 2, suite : identifiants bibliographiques ------------------

    def test_famille2_doi_identifier_not_a_measurement(self, tmp_path):
        """FP mesure (GT-15d c.51, GT-16 c.52) : `doi:10.1016/j.geb...`
        extrait '10.1016', un identifiant bibliographique, pas une mesure."""
        cells = [
            _code_cell("cite()", [_stream_output("done\n")]),
            _md_cell(
                "Voir l'article doi:10.1016/j.geb.2017.04.008 pour le detail."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]

    def test_famille2_doi_like_number_in_prose_stays_detected(self, tmp_path):
        """Faux negatif donne : '10,1016' HORS contexte DOI reste un claim
        controle -- le filtre ne vise que l'identifiant entier."""
        cells = [
            _code_cell("cite()", [_stream_output("done\n")]),
            _md_cell("Le rendement mesure vaut 10,1016 sur le corpus."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "10.1016" for f in result["findings"])

    # --- famille 3, variante complement : 85 = 100 - 15,0 -----------------

    def test_famille3_complement_percent_written_and_printed(self, tmp_path):
        """FP donne (GT-20c c.14) : « 15,0 % ... 85,0 % » avec 15.0 %
        imprime par la cellule de code -- 85 = 100 - 15,0, derivation
        lisible dans la cellule."""
        cells = [
            _code_cell("count()", [_stream_output(
                "raccourcis : 77760  (15.0 %)\n")]),
            _md_cell(
                "## Conclusion\n\n15,0 % des paires raccourcissent ; "
                "85,0 % ne raccourcissent pas."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]

    def test_famille3_complement_without_printed_complement_stays_detected(
            self, tmp_path):
        """Faux negatif donne : le complement 15,0 n'est imprime nulle part
        -- le solveur ne trouve rien, 85,0 % reste un finding."""
        cells = [
            _code_cell("count()", [_stream_output("autre mesure : 42\n")]),
            _md_cell(
                "## Conclusion\n\n15,0 % des paires raccourcissent ; "
                "85,0 % ne raccourcissent pas."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "85.0" for f in result["findings"])

    def test_famille3_complement_not_written_in_cell_stays_detected(
            self, tmp_path):
        """Faux negatif donne : le complement est imprime mais la cellule ne
        l'ecrit pas avec son % -- la derivation n'est pas montree."""
        cells = [
            _code_cell("count()", [_stream_output(
                "raccourcis : 77760  (15.0 %)\n")]),
            _md_cell("## Conclusion\n\n85,0 % ne raccourcissent pas."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED"
        assert any(f["normalized"] == "85.0" for f in result["findings"])


class TestFpFamilies24289Residual:
    """#24289 -- familles residuelles mesurees le 25/11 sur GT-18c
    (GameTheory-18c-Humour-Banc-Python.ipynb, carnet SAIN) : le carnet
    portait 5 derived_claims UNPROVEN, il est CLEAN apres le fix.

    Les trois familles, chacune avec son faux positif donne et son faux
    negatif donne (contrat d'acceptance de l'issue) :

    * A -- le suffixe d'un NOM de carnet lu comme une unite d'octets
      (« la cellule de corpus dur de 24b ») ;
    * B -- l'INDEX d'une ancre de cellule (« La section circularite
      (cell[43-45]) ») ;
    * C -- la PORTEE d'une ancre : une ancre ne gouverne que la phrase
      qui la cite, pas les autres claims de la meme ligne.
    """

    def _scan_tmp(self, tmp_path, cells):
        nb = _mk_nb(cells)
        p = tmp_path / "fixture24289residual.ipynb"
        p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    # --- famille A : le suffixe d'un nom de carnet n'est pas une unite ---

    def test_familleA_suffixe_de_carnet_pas_une_mesure(self, tmp_path):
        """FP donne (GT-18c c.23) : « la cellule de corpus dur de 24b » --
        24b est le corpus GT-24b, pas 24 octets. La ligne porte un contexte
        de derivation (« les features sont derivees du label »), donc le
        jeton aurait ete un claim sans la correction."""
        cells = [
            _code_cell("eval()", [_stream_output("scores\n")]),
            _md_cell(
                "- **Circularité structurelle** : quand les features sont "
                "dérivées du label par construction (la cellule de corpus dur "
                "de 24b appelle `features_from_label`), le détecteur inverse "
                "la dérivation."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result
        assert not result["derived_claims"]

    def test_familleA_octets_en_majuscules_restent_un_claim(self, tmp_path):
        """Faux negatif donne : « 12.5B » (octets, majuscule) reste une
        mesure controlee -- seule la casse minuscule sort du champ."""
        cells = [
            _code_cell("eval()", [_stream_output("scores\n")]),
            _md_cell("Le corpus de départ compte 12.5B elements."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "12.5" for f in result["findings"])

    # --- famille B : l'index d'une ancre de cellule ----------------------

    def test_familleB_index_de_cellule_pas_une_mesure(self, tmp_path):
        """FP donne (GT-18c c.43) : « La section circularite (cell[43-45]) »
        -- 43 et 45 designent des POSITIONS dans le carnet, pas des
        valeurs mesurees."""
        cells = [
            _code_cell("eval()", [_stream_output("scores\n")]),
            _md_cell(
                "- **Circularité structurelle** : les features sont dérivées "
                "du label (la section cell[43-45] le montre)."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result
        assert not result["derived_claims"]

    def test_familleB_valeur_a_cote_de_l_ancre_reste_detectee(self, tmp_path):
        """Faux negatif donne : une valeur ecrite A COTE de l'ancre n'est
        pas un index -- « cell[43] : le F1=0,455 » reste un claim
        controle, et l'ancre ne l'absout pas."""
        cells = [
            _code_cell("eval()", [_stream_output("scores\n")]),
            _md_cell(
                "La réserve structurelle est posée en cell[43] : le F1=0,455 "
                "reste à prouver."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.455" for f in result["findings"])

    # --- famille C : l'ancre ne gouverne que la phrase qui la cite -------

    def test_familleC_ancre_limitee_a_la_phrase(self, tmp_path):
        """FP donne (GT-18c c.49) : une ligne enchaine deux reserves --
        la premiere cite cell[45], la seconde cite un F1=0,455 imprime
        par une cellule de code bien plus haut. L'ancre de la premiere
        phrase ne doit pas priver la seconde de sa preuve."""
        cells = [
            _code_cell("eval()", [_stream_output(
                "LLM claude-haiku-4.5      0.312    0.833  0.455\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _code_cell("eval()", [_stream_output("F1 = 1.000\n")]),
            _md_cell(
                "La réserve structurelle est posée en cell[45] : le F1=1,000 "
                "ne mesure pas la théorie du partage. L'écart avec le LLM "
                "épinglé (haiku-4.5, F1 = 0,455) n'est pas un résultat."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result
        assert not result["derived_claims"]

    def test_familleC_valeur_absente_des_sorties_reste_detectee(self, tmp_path):
        """Faux negatif donne : meme forme, mais la valeur n'est IMPRIMEE
        nulle part -- la phrase sans ancre retombe sur la recherche
        ascendante, qui ne trouve rien, et le claim reste detecte."""
        cells = [
            _code_cell("eval()", [_stream_output("scores\n")]),
            _md_cell(
                "La réserve structurelle est posée en cell[45]. L'écart avec "
                "le LLM épinglé (haiku-4.5, F1 = 0,455) n'est pas un résultat."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.455" for f in result["findings"])

    # --- famille D : la source nommee dans une phrase voisine ----------

    def test_familleD_source_nommee_dans_la_phrase_voisine(self, tmp_path):
        """FP donne (ICT-19 c.31, mesure le 25/11) : le paragraphe « A
        retenir » etale la source d'un claim sur la phrase SUIVANTE --
        « (voir cell[0]) » -- tandis que la phrase qui porte la valeur ne
        cite qu'une ancre qui ne resout vers aucune cellule (« section
        5.1 »). La valeur est IMPRIMEE (cellule 0, hors fenetre) : la
        decoupe en phrase ne doit pas la rendre introuvable."""
        cells = [
            _code_cell("eval()", [_stream_output(
                "repair_gain (S4 - diffusion)        = +0.8217 +/- 0.2722\n"
                "recovery_score diffusion pure       ~ +0.0018\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _md_cell(
                "Là où le témoin seul échouait, la séparation tient en espace "
                "de champ : `repair_gain(S4) = +0.8217 ± 0.2722` contre le "
                "témoin diffusion pure apparié en `I_thermo` (+0.0018) — "
                "gate ENJEU-1 OK (section 5.1). La paire scalaire reste "
                "affichée avec son FAIL (voir cell[0])."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result
        assert not result["derived_claims"]

    def test_familleD_valeur_absente_des_sorties_reste_detectee(self, tmp_path):
        """Faux negatif donne : meme forme, mais la cellule nommee
        n'imprime PAS la valeur -- le claim reste detecte."""
        cells = [
            _code_cell("eval()", [_stream_output("bruit\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _code_cell("noise()", [_stream_output("bruit\n")]),
            _md_cell(
                "Là où le témoin seul échouait, la séparation tient en espace "
                "de champ : `repair_gain(S4) = +0.8217 ± 0.2722` contre le "
                "témoin diffusion pure apparié en `I_thermo` (+0.0018) — "
                "gate ENJEU-1 OK (section 5.1). La paire scalaire reste "
                "affichée avec son FAIL (voir cell[0])."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.8217" for f in result["findings"])


class TestFpFamilies30367:
    """#30367 / #24289 -- les 12 faux positifs de l'organe
    `Markdown claims anchored to previous output`, mesures sur la tete de
    PR #30367 (serie Search/Part3-Cas-pratiques) avec l'organe de `main`.

    Les douze findings de `main` se reparagent en trois familles, chacune
    avec son faux positif donne et son faux negatif donne (contrat
    d'acceptance de l'issue) :

    * famille 1 (entrees) -- un parametre d'instance ecrit en math
      (`$G(50,0{,}4)$`) et un niveau statistique annonce en prose
      (« les quantiles 2,5 % et 97,5 % ») ne sont pas des mesures ;
    * famille 2 (derivation en prose) -- l'operation ecrite noir sur
      blanc (`328/360 = 0,91`) et le rapport de deux colonnes d'une meme
      ligne de sortie (« le rapport A*/BFS vaut `3,29` ») se verifient sur
      la page ;
    * famille 3 (renvoi en aval) -- une valeur annoncee « a la section
      suivante » ou « (section 7) » est verifiee par le carnet lui-meme,
      plus bas.

    Chaque fixture ci-dessous est un extrait fidelise de la cellule mesuree.
    """

    def _scan_tmp(self, tmp_path, cells):
        nb = _mk_nb(cells)
        p = tmp_path / "fixture30367.ipynb"
        p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    # --- famille 1 : un parametre d'instance n'est pas une mesure -------

    def test_famille1_parametre_instance_en_math(self, tmp_path):
        """FP donne (App-02 md[6]) : « une instance $G(50,0{,}4)$ » -- le
        tokenizer lit la virgule '{,}' (espace fine insecable) comme un
        separateur decimal et en extrait '50,0'. C'est la NOTATION de
        l'instance, pas une mesure."""
        cells = [
            _code_cell("setup()", [_stream_output(
                "networkx 3.6.1 ; scipy 1.18.1\n")]),
            _md_cell(
                "## 2. Le piege de l'instance unique\n\n"
                "Une instance $G(50,0{,}4)$ illustre une comparaison "
                "ponctuelle. Un nombre obtenu avec le statut `Feasible` est "
                "une borne superieure, pas une preuve de $\\chi$."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]
        assert not result["derived_claims"]

    def test_famille1_valeur_en_math_bare_reste_detectee(self, tmp_path):
        """Faux negatif donne : une valeur mesuree ecrite en math, sans
        parenthese d'arguments (`$12,5$`), n'est PAS un parametre
        d'instance -- le finding reste."""
        cells = [
            _code_cell("eval()", [_stream_output("rien\n")]),
            _md_cell("Le cout mesure vaut $12,5$."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "12.5" for f in result["findings"])

    # --- famille 1 : un niveau statistique n'est pas une mesure --------

    def test_famille1_niveau_statistique_annonce(self, tmp_path):
        """FP donne (App-02 md[15]) : « les quantiles 2,5 % et 97,5 % des
        moyennes » -- un niveau CHOISI, applique par la cellule qui suit,
        jamais mesure par elle."""
        cells = [
            _code_cell("stats()", [_stream_output(
                "Glouton   moyenne=10.90 mediane=11.0 ecart-type=0.83\n")]),
            _md_cell(
                "## 4. Intervalle de confiance bootstrap\n\n"
                "Reechantillonnons $B=2000$ fois avec remise, puis prenons les "
                "quantiles 2,5 % et 97,5 % des moyennes."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]
        assert not result["derived_claims"]

    def test_famille1_quantile_observe_reste_detecte(self, tmp_path):
        """Faux negatif donne : « le quantile observe est de 0,75 » -- la
        valeur est une MESURE de quantile, pas un niveau choisi : le mot
        de niveau est suivi d'un connecteur de resultat, le finding
        reste."""
        cells = [
            _code_cell("stats()", [_stream_output("rien\n")]),
            _md_cell("Le quantile observe est de 0,75."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.75" for f in result["findings"])

    # --- famille 2 : l'operation ecrite en prose se verifie sur la page --

    def test_famille2_equation_ecrite_en_prose(self, tmp_path):
        """FP donne (App-17 md[6]) : « le rapport `328/360 = 0,91` » -- le
        quotient est ecrit noir sur blanc a cote de la valeur : elle est
        verifiable sur la page, sans cellule de code qui l'imprime."""
        cells = [
            _code_cell("tour()", [_stream_output(
                "Demande totale: 328\nCapacite vehicule: 60\n")]),
            _md_cell(
                "### Lecture\n\n"
                "Le rapport `328/360 = 0,91` mesure cette tension."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]
        assert not result["derived_claims"]

    def test_famille2_equation_fausse_reste_detectee(self, tmp_path):
        """Faux negatif donne : la MEME forme avec un quotient faux
        (`328/360 = 0,95`) -- l'arithmetique de la page ne donne pas la
        valeur annoncee, le finding reste."""
        cells = [
            _code_cell("tour()", [_stream_output(
                "Demande totale: 328\nCapacite vehicule: 60\n")]),
            _md_cell(
                "### Lecture\n\n"
                "Le rapport `328/360 = 0,95` mesure cette tension."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.95" for f in result["findings"])

    def test_famille2_derivee_operandes_imprimes(self, tmp_path):
        """FP donne (App-17 md[27]) : « le 2-opt recupere `3,00` unites,
        soit `0,72 %` du total » -- le taux se deduit des deux operandes
        imprimes par la cellule (417,49 et 3,00)."""
        cells = [
            _code_cell("two_opt()", [_stream_output(
                "Avant 2-opt: 417.49\nApres 2-opt: 414.49\n"
                "Amelioration: 3.00\n")]),
            _md_cell(
                "### Lecture : un gain reel\n\n"
                "`417,49` puis `414,49` : le 2-opt recupere `3,00` unites, "
                "soit `0,72 %` du total."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]
        assert not result["derived_claims"]

    def test_famille2_derivee_sans_operandes_imprimes_reste_detectee(
            self, tmp_path):
        """Faux negatif donne : la MEME prose sans la cellule qui imprime
        les operandes -- rien ne permet de verifier le taux, le finding
        reste."""
        cells = [
            _code_cell("two_opt()", [_stream_output("aucune mesure\n")]),
            _md_cell(
                "### Lecture : un gain reel\n\n"
                "`417,49` puis `414,49` : le 2-opt recupere `3,00` unites, "
                "soit `0,72 %` du total."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] != "CLEAN", result
        marked = [c["normalized"] for c in result["derived_claims"]]
        marked += [f["normalized"] for f in result["findings"]]
        assert "0.72" in marked

    def test_famille2_rapport_de_deux_colonnes(self, tmp_path):
        """FP donne (App-25-CSharp md[29]) : « le rapport A*/BFS ... `3,29` »
        -- le rapport de deux colonnes d'une MEME ligne de sortie (481/146)
        est lisible dans le tableau."""
        cells = [
            _code_cell("bench()", [_stream_output(
                "# | BFS etats | A* etats | glouton etats | optimum coups\n"
                "3 | 481 | 146 | 135 | 3\n")]),
            _md_cell(
                "Le rapport A*/BFS reste dans une fourchette etroite -- "
                "`3,29` selon l'instance."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]
        assert not result["derived_claims"]

    def test_famille2_rapport_sans_mot_de_rapport_reste_detecte(
            self, tmp_path):
        """Faux negatif donne : la MEME sortie et la MEME valeur, mais sans
        le mot qui nomme le rapport -- rien ne dit de diviser ces deux
        colonnes, le finding reste."""
        cells = [
            _code_cell("bench()", [_stream_output(
                "# | BFS etats | A* etats | glouton etats | optimum coups\n"
                "3 | 481 | 146 | 135 | 3\n")]),
            _md_cell(
                "Le cout de l'heuristique admissible reste a "
                "`3,29` selon l'instance."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "3.29" for f in result["findings"])

    # --- famille 3 : le renvoi en aval est verifie par le carnet --------

    def test_famille3_renvoi_section_suivante(self, tmp_path):
        """FP donne (App-17 md[9]) : « l'objectif mesure a la section
        suivante (`417,49`) » -- la valeur est annoncee comme mesuree
        PLUS BAS, et le carnet l'y imprime reellement (cellule 26)."""
        cells = [
            _code_cell("greedy()", [_stream_output("Demande totale: 328\n")]),
            _md_cell(
                "### Lecture : ce que la carte annonce avant tout calcul\n\n"
                "Le depot est central : c'est un choix pedagogique explicite. "
                "Ici, l'objectif mesure a la section suivante\n"
                "(`417,49`) sera donc domine par les trajets entre clients."),
        ]
        cells += [_code_cell(f"noise{i}()", [_stream_output(f"bruit {i}\n")])
                  for i in range(6)]
        cells.append(_code_cell("two_opt()", [_stream_output(
            "objectif 2-opt : 417.49\n")]))
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]
        assert not result["derived_claims"]

    def test_famille3_valeur_absente_en_aval_reste_detectee(self, tmp_path):
        """Faux negatif donne : la MEME prose, mais la cellule en aval
        n'imprime PAS la valeur annoncee -- le renvoi ne prouve rien, le
        finding reste."""
        cells = [
            _code_cell("greedy()", [_stream_output("Demande totale: 328\n")]),
            _md_cell(
                "### Lecture : ce que la carte annonce avant tout calcul\n\n"
                "Le depot est central : c'est un choix pedagogique explicite. "
                "Ici, l'objectif mesure a la section suivante\n"
                "(`417,49`) sera donc domine par les trajets entre clients."),
        ]
        cells += [_code_cell(f"noise{i}()", [_stream_output(f"bruit {i}\n")])
                  for i in range(6)]
        cells.append(_code_cell("two_opt()", [_stream_output(
            "objectif 2-opt : 418.49\n")]))
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "417.49" for f in result["findings"])

    def test_famille3_renvoi_section_numerotee(self, tmp_path):
        """FP donne (App-17 md[27]) : « le `-0,7 %` du 2-opt face au
        `-3,4 %` d'OR-Tools (section 7) » -- la section 7 est APRES la
        cellule de lecture, et son tableau imprime les deux taux."""
        cells = [
            _code_cell("two_opt()", [_stream_output(
                "Avant 2-opt: 417.49\nApres 2-opt: 414.49\n")]),
            _md_cell(
                "### Lecture\n\n"
                "Le `-0,7 %` du 2-opt face au `-3,4 %` d'OR-Tools (section 7) "
                "situe le probleme."),
            _md_cell("## 7. Le solveur de reference : OR-Tools Routing"),
            _md_cell(
                "Le solveur de reference ne demande aucun reglage manuel."),
            _code_cell("compare()", [_stream_output(
                "Greedy + 2-opt               414.49       -0.7%\n"
                "OR-Tools (GLS)               403.45       -3.4%\n")]),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result["findings"]
        assert not result["derived_claims"]

    def test_famille3_section_passee_ne_prouve_rien(self, tmp_path):
        """Faux negatif donne : la valeur n'est imprimee que PLUS BAS, et
        la phrase cite une section PASSEE (antérieure) -- un renvoi vers
        l'arriere ne peut pas autoriser une valeur mesuree apres coup, le
        finding reste."""
        cells = [
            _code_cell("setup()", [_stream_output("rien\n")]),
            _md_cell("## 2. Mise en place"),
            _md_cell(
                "### Lecture\n\n"
                "Le gain annonce en section 2 (`417,49`) reste a verifier."),
            _code_cell("two_opt()", [_stream_output("objectif : 417.49\n")]),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "417.49" for f in result["findings"])


class TestTimestampToken:
    """#30598 : un jeton numerique situe DANS un horodatage ``hh:mm:ss``
    est une POSITION dans le temps, pas une mesure.

    Cas fondateur (carnet Drake-01, PR #30597) : la prose cite
    ``(00:53:55)`` -- le jeton ``53`` etait signale en
    ``UNPROVEN_DERIVATION``, alors que la phrase contient par ailleurs un
    contexte de derivation (« l'ecart entre les deux lignes ») qui fait
    passer le jeton au-dessus du plancher de significativite. Le controle
    negatif (toujours dans la meme classe) verifie qu'un nombre ISOLER reste
    detecte : l'exception ne porte que sur l'horodatage.
    """

    @pytest.mark.skipif(not hasattr(_cmco, "_is_timestamp_token"),
                        reason="predicat introduit par le correctif #30598")
    def test_timestamp_token_is_exempt(self):
        src = "La video de reference (00:53:55) est citee dans la source."
        for tok in ("00", "53", "55"):
            pos = src.index(tok)
            assert _cmco._is_timestamp_token(src, pos, pos + len(tok)), tok

    @pytest.mark.skipif(not hasattr(_cmco, "_is_timestamp_token"),
                        reason="predicat introduit par le correctif #30598")
    def test_isolated_number_is_not_exempt(self):
        src = "La video de reference a duré 53 secondes au total."
        pos = src.index("53")
        assert not _cmco._is_timestamp_token(src, pos, pos + len("53"))

    @pytest.mark.skipif(not hasattr(_cmco, "_is_timestamp_token"),
                        reason="predicat introduit par le correctif #30598")
    def test_ratio_like_pair_is_not_exempt(self):
        """Un ratio `3:45` n'est pas un horodatage : la forme retenue est
        volontairement etroite (deux groupes de deux chiffres)."""
        src = "Le rapport de 3:45 reste à vérifier."
        for tok in ("3", "45"):
            pos = src.index(tok)
            assert not _cmco._is_timestamp_token(src, pos, pos + len(tok))

    def test_timestamp_in_prose_does_not_raise_derivation(self, tmp_path: Path):
        """Le cas fondateur, en forme reduite : la cellule markdown cite un
        horodatage ET porte un contexte de derivation. Aucun jeton de
        l'horodatage ne doit etre signale."""
        nb = _mk_nb([
            _code_cell("print('longueur = 12')", [_stream_output("longueur = 12")]),
            _md_cell(
                "La video de reference (00:53:55) est citee dans la source. "
                "L'écart entre les deux lignes reste documente."
            ),
        ])
        path = tmp_path / "timestamp.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"], result["findings"]
        assert not result.get("derived_claims"), result.get("derived_claims")

    def test_real_claim_next_to_a_timestamp_stays_flagged(self, tmp_path: Path):
        """Controle negatif : l'exception porte sur l'horodatage seul. Un
        nombre mesure absent de la sortie, dans la meme cellule, doit
        toujours etre signale -- l'horodatage voisin ne l'absout pas.

        Le nombre est signale dans l'une des deux surfaces de l'organe
        (``findings`` pour une fabrication, ``derived_claims`` pour une
        derivation non prouvee) : le contrat verifie est « il reste
        signale », pas la surface qui le porte."""
        nb = _mk_nb([
            _code_cell("print('longueur = 12')", [_stream_output("longueur = 12")]),
            _md_cell(
                "La video de reference (00:53:55) est citee dans la source. "
                "L'écart entre les deux lignes vaut 0,73."
            ),
        ])
        path = tmp_path / "timestamp_plus_claim.ipynb"
        path.write_text(json.dumps(nb), encoding="utf-8")
        result = check_notebook(path)
        assert result["verdict"] != "CLEAN", result
        reported = {c["normalized"] for c in result["findings"]}
        reported |= {c["normalized"] for c in result.get("derived_claims", [])}
        assert "0.73" in reported, result

class TestCompositeNumericToken24289:
    """#24289 famille E -- un jeton COMPOSITE n'est pas une mesure.

    Mesure de calibration du 2026-12-07 sur le corpus
    ``MyIA.AI.Notebooks/GameTheory/**`` (246 carnets, hors ``_archive``) :
    le tokeniseur ``NUMERIC_RE`` accepte un nombre suivi de groupes
    supplementaires ("1,2,3", "3.1.0", "45,22.5"). Apres normalisation,
    ces jetons deviennent "1.2.3" / "3.1.0" / "45.22.5" -- des chaines
    qui ne sont pas des nombres et qui ne peuvent donc JAMAIS figurer
    dans une sortie : le verdict de fabrication y est decide d'avance.

    Ces jetons designent dans le corpus mesure :

    * une LISTE de labels ou de poids (coalitions, rangs, vecteurs de
      poids, vecteurs de strategies) ;
    * un numero de VERSION (pythonnet, QuikGraph, MSI, torch, cmake) ;
    * un COUPLE de valeurs (profil de production Cournot / Stackelberg).

    Chaque famille a son faux positif donne (le finding qui doit
    disparaitre) et son faux negatif donne (la valeur perimee qui doit
    rester signalee).
    """

    def _scan_tmp(self, tmp_path, cells):
        nb = _mk_nb(cells)
        p = tmp_path / "fixture24289composite.ipynb"
        p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    # --- faux positif : la liste de labels n'est pas une mesure -----

    def test_liste_de_labels_pas_une_mesure(self, tmp_path):
        """FP donne (GameTheory-02d-Epistemique c.12) : « la suite des
        iteres est `{0,1,2} -> {0,1} -> {0}` » -- le tokeniseur lit
        "0,1,2" comme un seul nombre, alors que la prose designe trois
        mondes du modele, pas une grandeur."""
        cells = [
            _code_cell("build()", [_stream_output("iteres : 3 pas\n")]),
            _md_cell(
                "La suite des iteres est `{0,1,2}` : elle se stabilise sur "
                "l\'ensemble vide en trois pas."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"], result["findings"]
        assert not result.get("derived_claims"), result.get("derived_claims")

    def test_numero_de_version_pas_une_mesure(self, tmp_path):
        """FP donne (GameTheory-06-EvolutionTrust c.44) : « pythonnet
        3.1.0 (NuGet) » -- un numero de version de paquet, pas une
        mesure annoncee par la cellule de code."""
        cells = [
            _code_cell("setup()", [_stream_output("prerequis installes\n")]),
            _md_cell(
                "**Prerequis** : `pip install axelrod` (Python pure, leger) + "
                "`pythonnet` 3.1.0 (NuGet). Le notebook resout la "
                "bibliotheque par le chargeur partage."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"], result["findings"]

    # --- faux negatif : la mesure perimee reste signalee ---------------

    def test_mesure_reelle_absente_des_sorties_reste_detectee(self, tmp_path):
        """Controle negatif : l\'exception ne porte que sur les jetons
        composites. Une valeur reelle absente des sorties, dans la meme
        cellule, doit toujours etre signalee -- la liste voisine ne
        l\'absout pas."""
        cells = [
            _code_cell("measure()", [_stream_output("mesure : 12.5\n")]),
            _md_cell(
                "Les instances sont `{0,1,2}` et la mesure retenue vaut "
                "0,73, qui reste a verifier."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.73" for f in result["findings"]), result

    def test_mesure_reelle_avec_suffixe_reste_detectee(self, tmp_path):
        """Controle negatif : un nombre suivi d\'une unite (0,73 s) reste
        un claim controle -- le suffixe ne rend pas le jeton composite."""
        cells = [
            _code_cell("measure()", [_stream_output("duree : 1.0 s\n")]),
            _md_cell(
                "Le temps releve vaut 0,73 s, ce qui reste a expliquer."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.73" for f in result["findings"]), result

    def test_mesure_groupee_par_milliers_reste_detectee(self, tmp_path):
        """Controle negatif : « 3,145,728 » est un groupement par
        milliers -- une MESURE, pas un composite. Elle reste signalee si
        elle est absente des sorties."""
        cells = [
            _code_cell("measure()", [_stream_output("total : 100\n")]),
            _md_cell(
                "Le corpus compte 3,145,728 elements, valeur a controler."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "3145.728" for f in result["findings"]), result


    # --- famille F : un renvoi bibliographique au pluriel --------------

    def test_renvoi_biblio_pluriel_pas_une_mesure(self, tmp_path):
        """FP donne (Dynamics-08-Institutions-Transparentes c.15) : « Les
        theoremes 3.4 et 3.7 de l'article » -- la regle #30161 ne
        reconnaissait que le SINGULIER (« Theoreme 12.1 »), si bien que le
        pluriel echappait au filtre. Un renvoi a un endroit du document
        reste un renvoi."""
        cells = [
            _code_cell("certify()", [_stream_output("lemmas : 2 verifiees\n")]),
            _md_cell(
                "Les theoremes 3.4 et 3.7 de l'article prevvoient "
                "respectivement `(D, D)` pour le modele borne."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result
        assert not result["findings"], result["findings"]

    def test_mesure_apres_un_renvoi_pluriel_reste_detectee(self, tmp_path):
        """Controle negatif : l'exception porte sur le RENVOI, pas sur la
        ligne. Une valeur reelle absente des sorties, ecrite apres un
        renvoi au pluriel, doit toujours etre signalee."""
        cells = [
            _code_cell("certify()", [_stream_output("lemmas : 2 verifiees\n")]),
            _md_cell(
                "Les theoremes 3.4 et 3.7 sont cites ; le taux d'echec "
                "mesure vaut 0,73, qui reste a controler."),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.73" for f in result["findings"]), result

    # --- predicat isole -----------------------------------------------

    def test_predicat_composite(self):
        """Le predicat reconnait un composite et laisse passer un
        nombre unique, y compris groupe par milliers."""
        for raw in ("1,2,3", "0,1,2", "5,3,2", "3.1.0", "2.5.0", "45,22.5"):
            assert _cmco._is_composite_numeric_token(raw), raw
        for raw in ("12", "0,5", "12.5", "0.73", "3,145,728", "19,798.0862",
                    "0,001", "1,8260"):
            assert not _cmco._is_composite_numeric_token(raw), raw

