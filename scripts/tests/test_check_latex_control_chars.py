#!/usr/bin/env python3
"""Tests for scripts/notebook_tools/check_latex_control_chars.py (#14859).

The issue demands a positive control AND a negative control: during the
original measurement a wrong pattern set twice produced a clean zero (once
by over-accusing, once by staying completely mute). A detector is validated
by its false negatives, so every positive below is a REAL defect shape from
the measured corpus, and every negative is a shape the first probe version
got wrong.
"""
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path


def _load_check_latex_control_chars():
    """Direct path-based load (same rationale as test_check_cell_source_parses:
    namespace-package ambiguity of scripts/notebook_tools/ between local
    pytest and CI's combined collect)."""
    TOOL_PATH = (
        Path(__file__).resolve().parent.parent
        / "notebook_tools" / "check_latex_control_chars.py"
    )
    spec = importlib.util.spec_from_file_location(
        "check_latex_control_chars", str(TOOL_PATH)
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


clc = _load_check_latex_control_chars()


def md(source: str) -> dict:
    return {"cell_type": "markdown", "id": "md-test", "source": source}


# --- Positive controls: measured defect shapes, MUST be detected ----------
#
# NOTE ON THE LITERALS BELOW: a SINGLE backslash in these Python strings is
# the defect's ghost -- `\t` is a real TAB (what Python left of `\theta`),
# `\r` a real CR, `\f` a real FF, `\v` a real VT, `\b` a real BS, `\n` a
# real LF, `\a` a real BEL. The cell therefore carries exactly the bytes
# found in the measured corpus. Double backslashes (`\\text`) are real
# LaTeX, kept to prove the detector is not just matching any backslash.


class TestTableCoversAllSevenPythonEscapes(unittest.TestCase):
    """#14900 acceptance 1: the CTRL table is checked against THE SEVEN
    Python escape sequences (`\\a \\b \\f \\n \\r \\t \\v`), not against a
    hand-copied enumeration of itself. The original table was written by
    hand and omitted BEL -- a table re-copied from it would re-omit it the
    same way."""

    def test_ctrl_is_exactly_the_seven_escapes(self):
        seven = {"\a", "\b", "\f", "\n", "\r", "\t", "\v"}
        self.assertEqual(set(clc.CTRL), seven,
                         "CTRL must cover exactly the seven Python escapes")

    def test_every_ctrl_entry_has_a_queue_row(self):
        for _, (_, first) in clc.CTRL.items():
            self.assertIn(first, clc.QUEUES,
                          f"CTRL entry '{first}' has no QUEUES row")


class TestPositiveControls(unittest.TestCase):

    def hit(self, text):
        hits = clc.find_defects(text)
        self.assertEqual(len(hits), 1, f"expected 1 hit, got {hits}")
        return hits[0]

    def test_tab_heta_inline(self):
        # GameTheory-15 d6a75983: `$<TAB>heta = 0.8$`
        h = self.hit("Pour $\theta = 0.8$, la probabilite")
        self.assertEqual(h["command"], "\\theta")

    def test_cr_ightarrow_inline(self):
        # GameTheory-15 e109ee46: `$v : 2^N <CR>ightarrow \mathbb{R}$`
        # (`\m` doubled: invalid Python escape, and \mathbb is real LaTeX)
        h = self.hit("$v : 2^N \rightarrow \\mathbb{R}$")
        self.assertEqual(h["command"], "\\rightarrow")

    def test_ff_rac_display(self):
        h = self.hit("$$\frac{|S|!(n-|S|-1)!}{n!}$$")
        self.assertEqual(h["command"], "\\frac")

    def test_lf_eg_glued_display(self):
        # LF glued to the previous token (no space) inside $$...$$
        h = self.hit("$$x \neg y$$")
        self.assertEqual(h["command"], "\\neg")

    def test_lf_eq_neq(self):
        # GameTheory-15c tranche2-glop: `S<LF>eq<VT>arnothing` = \neq\varnothing
        hits = clc.find_defects("$$S\neq\varnothing$$")
        self.assertEqual([h["command"] for h in hits], ["\\neq", "\\varnothing"])

    def test_vt_arnothing_queue_missing_from_issue_table(self):
        # \varnothing's queue was absent from the issue's own queue table
        h = self.hit("pour tout $S \varnothing$")
        self.assertEqual(h["command"], "\\varnothing")

    def test_bs_eta_binom(self):
        hits = clc.find_defects("donne $\binom{n-1}{k-1}$ et $\beta_i(v)$")
        self.assertEqual([h["command"] for h in hits], ["\\binom", "\\beta"])

    def test_bel_pprox_inline(self):
        # #14900: GameTheory-15 cell 13 -- `$20 \cdot 2^{19} <BEL>pprox 10^7$`
        # (`\a` is the seventh Python escape; the CTRL table omitted it and
        # this exact measured defect went undetected -- the false negative
        # the original table's hand-enumeration was guaranteed to repeat)
        h = self.hit("ca fait $20 \\cdot 2^{19} \x07pprox 10^7$ -- long mais")
        self.assertEqual(h["command"], "\\approx")

    def test_bel_pprox_second_measured_line(self):
        h = self.hit("ca fait $20 \\cdot 2^{29} \x07pprox 10^{10}$ -- impraticable")
        self.assertEqual(h["command"], "\\approx")

    def test_bel_queue_word_boundary(self):
        # BEL + "pproximation" is NOT \approx (queue must end the word)
        hits = clc.find_defects("$n \x07pproximation directe$")
        self.assertEqual(hits, [])

    def test_tab_o_to_with_word_boundary(self):
        # Planners-4 tranche2-fd-intro: `$<TAB>o$ SAS+` = \to
        h = self.hit("translation domaine $\to$ SAS+")
        self.assertEqual(h["command"], "\\to")

    def test_vt_lf_arepsilon_measured_shape(self):
        # #20145, ANALYSE-05 cell 20 (`6def4bbf`, head 7bd84bd568) -- THE
        # dominant shape of the corpus: `\v` became VT, and a LF sits
        # BETWEEN the control character and its queue. `math_scopes` closed
        # the inline scope on that LF, so 12 of the 16 measured sites were
        # invisible; the queue `arepsilon` (\varepsilon) was also absent
        # from QUEUES["v"], a second, independent blind spot.
        h = self.hit("**epaississement** $A^\v\narepsilon$ -- la borne")
        self.assertEqual(h["command"], "\\varepsilon")

    def test_ff_lf_rac_measured_shape(self):
        # ANALYSE-05 cell 20: same `<ctrl> + LF + queue` form on `\frac`
        h = self.hit("accroissement relatif $\f\nrac{\\mu(A)}{2}$")
        self.assertEqual(h["command"], "\\frac")

    def test_vt_lf_arepsilon_then_tab_in_same_scope(self):
        # ANALYSE-05 cell 20: a TAB defect in the SAME `$...$` scope as a VT
        # was collateral damage -- the VT's LF closed the scope before the
        # TAB was ever reached. Both must now surface.
        hits = clc.find_defects("$\\le \v\narepsilon \to 0$")
        self.assertEqual([h["command"] for h in hits],
                         ["\\varepsilon", "\\to"])


# --- #30299: two measured defects of the organ itself -----------------------
#
# Same convention as above: a SINGLE backslash is the defect's ghost
# (`\t` a real TAB, `\n` a real LF). The two classes below are the blind
# spot (a queue missing from the table) and the false positive (a layout
# line break read as an eaten `\n`) measured on the 2026-12-04 sweep:
# 13 real TABs in 4 notebooks, of which the organ saw 7, plus 4 false
# positives that sent a correction request to a lane whose notebook was
# correct.


class TestIssue30299MissingQueues(unittest.TestCase):
    """The `t` row of QUEUES derived from a 2026-09 measurement, not from an
    enumeration of LaTeX: `frac` (506 `\\tfrac` in the corpus) was absent, so
    six eaten `\\tfrac` in GameTheory-11e cell 30d92c4f were invisible. The
    census of the corpus (75 355 command occurrences, 2 379 notebooks) names
    the five t-commands with at least 10 occurrences whose queue was
    missing."""

    def hit(self, text):
        hits = clc.find_defects(text)
        self.assertEqual(len(hits), 1, f"expected 1 hit, got {hits}")
        return hits[0]

    def test_tab_frac_tfrac_measured_blind_spot(self):
        # GameTheory-11e 30d92c4f: `$m = <TAB>frac{v\,s}{\sigma^2}$`
        h = self.hit("$$m = \tfrac{v\\,s}{\\sigma^2}$$")
        self.assertEqual(h["command"], "\\tfrac")

    def test_other_measured_t_queues(self):
        cases = [
            ("$y = \tanh(x)$", "\\tanh"),
            ("un $\texttt{id}$ lisible", "\\texttt"),
            ("$$\tag{3.1}$$", "\\tag"),
            ("$\\alpha = \tan\\beta$", "\\tan"),
        ]
        for text, cmd in cases:
            with self.subTest(text=text):
                self.assertEqual([h["command"] for h in clc.find_defects(text)],
                                 [cmd])

    def test_longest_queue_wins(self):
        # `\texttt` is reported as itself: `ext` followed by `t` continues
        # the word and is not `\text`
        h = self.hit("un $\texttt{id}$ lisible")
        self.assertEqual(h["command"], "\\texttt")

    def test_new_t_queues_obey_word_boundary(self):
        # each added queue is a new false-positive surface: a TAB before a
        # word that merely starts with the queue is not a command
        self.assertEqual(
            clc.find_defects("$x \tfraction$ et $\textension$"), [])
        # and the TAB-as-spacing controls above must stay clean
        hits = clc.find_defects("le sommet $\top$ mais $\toptionnel$")
        self.assertEqual([h["command"] for h in hits], ["\\top"])


# --- #30308: frequent queues outside the t row ----------------------------

class TestIssue30308MissingQueues(unittest.TestCase):
    """The corpus census found ten frequent omissions on the b, a, and r
    rows. Exercise each through find_defects with the actual Python control
    character left by the eaten escape, and assert the exact command."""

    def assert_command(self, text, command):
        hits = clc.find_defects(text)
        self.assertEqual([h["command"] for h in hits], [command])

    def test_big(self):
        self.assert_command("$x \x08ig(x)$", "\\big")

    def test_bmod(self):
        self.assert_command("$x \x08mod 5$", "\\bmod")

    def test_bigr(self):
        self.assert_command("$x \x08igr(x)$", "\\bigr")

    def test_bigl(self):
        self.assert_command("$x \x08igl(x)$", "\\bigl")

    def test_boxed(self):
        self.assert_command("$x \x08oxed{x}$", "\\boxed")

    def test_bigcap(self):
        self.assert_command("$x \x08igcap A$", "\\bigcap")

    def test_arg(self):
        self.assert_command("$x \x07rg(x)$", "\\arg")

    def test_rceil(self):
        self.assert_command("$x \rceil x$", "\\rceil")

    def test_rvert(self):
        self.assert_command("$x \rvert y$", "\\rvert")

    def test_rVert(self):
        self.assert_command("$x \rVert y$", "\\rVert")

    def test_correct_commands_with_literal_backslashes_are_clean(self):
        text = r"$\big \bmod \bigr \bigl \boxed \bigcap \arg \rceil \rvert \rVert$"
        self.assertEqual(clc.find_defects(text), [])

    def test_longest_queue_after_lf_preserves_word_boundary(self):
        # The LF between the control and queue is skipped, but the character
        # after the longest queue must remain available for the word-boundary
        # check. Otherwise a queue prefix would falsely match inside a word.
        self.assertEqual(clc.find_defects("$x^\v\narepsilonXYZ$"), [])

    def test_big_commands_require_their_full_word_boundary(self):
        # The related names are separate TeX commands. A letter immediately
        # after each complete spelling makes it a longer command, not a hit.
        for suffix in ("ig", "igl", "igr"):
            with self.subTest(suffix=suffix):
                self.assertEqual(clc.find_defects("$x \x08" + suffix + "x$"), [])

    def test_all_declared_queues_fit_the_candidate_limit(self):
        # A queue longer than the search limit is unreachable and silently
        # creates a blind spot. Keep this as a table contract while behavior
        # tests above cover the new frequent entries.
        for first, queues in clc.QUEUES.items():
            for queue in queues:
                with self.subTest(first=first, queue=queue):
                    self.assertLessEqual(len(queue), clc.MAXQ)


class TestIssue30299LeadingLineBreakOfDisplayBlock(unittest.TestCase):
    """A display block written `$$` alone on its first and last lines is the
    ordinary layout. The organ read its first line break as an eaten `\\n`
    whenever the formula started with `u...` / `e...` (queues of `\\nu`,
    `\\ne`). Measured: 87 blocks of the corpus start with a line break, the
    4 false positives (GameTheory-02c 98a7c129 / gt02c-payrule, 11f
    gt11e-01 / 1b1f6d84) are all of this shape, and their code cells define
    `def u1` / call `u_i(`."""

    def test_block_layout_first_lf_is_not_an_eaten_nu(self):
        # bytes of GameTheory-02c: `$$` alone, then `u_1(x, y) = ...`
        for closer in ("\n$$", "\n  $$"):  # an indented closer is still layout
            with self.subTest(closer=closer):
                self.assertEqual(
                    clc.find_defects("$$\nu_1(x, y) = x + y" + closer), [])

    def test_block_layout_first_lf_is_not_an_eaten_ne(self):
        self.assertEqual(clc.find_defects("$$\ne^{i\\pi} + 1 = 0\n$$"), [])

    def test_glued_closer_keeps_the_leading_lf_a_defect(self):
        # the layout test needs BOTH sides: with the closer glued to the
        # formula, the leading line break is not the ordinary layout and an
        # eaten `\nu` there stays a hit (`\nu(S)` is the customary
        # characteristic function of a cooperative game)
        hits = clc.find_defects("$$\nu(S) = 1$$")
        self.assertEqual([h["command"] for h in hits], ["\\nu"])

    def test_block_layout_with_an_eaten_escape_on_its_first_formula_line(self):
        # `$$` alone, then a formula line that starts with an eaten `\nu`:
        # the escape sits on the SECOND line break, one position after the
        # layout one -- it is still caught
        hits = clc.find_defects("$$\n\nu(S) = 1\n$$")
        self.assertEqual([h["command"] for h in hits], ["\\nu"])

    def test_block_layout_opener_with_trailing_blanks_is_still_layout(self):
        # R1 of the review: the two sides were tested asymmetrically -- the
        # closer tolerated trailing blanks, the opener required a newline at
        # position 0. Markdown renders `$$  ` and `$$` identically, so an
        # editor can leave those blanks behind and the false positive came
        # back through that door. Both sides now use the same blank test.
        for opener in ("$$  \n", "$$\t\n", "$$ \t \n"):
            with self.subTest(opener=opener):
                self.assertEqual(
                    clc.find_defects(opener + "u_1(x, y) = x + y\n$$"), [])

    def test_glued_opener_keeps_its_line_breaks_examined(self):
        # negative control of the same fix: `$$x = 1` is NOT a layout
        # opener, so the line break that follows stays a defect candidate
        hits = clc.find_defects("$$x = 1 \nu_2(a, b) = a + b\n$$")
        self.assertEqual([h["command"] for h in hits], ["\\nu"])

    def test_block_layout_later_line_breaks_are_still_examined(self):
        # the rule covers the FIRST line break only
        hits = clc.find_defects("$$\nx = 1, \neg y\n$$")
        self.assertEqual([h["command"] for h in hits], ["\\neg"])

    def test_scan_notebook_stays_silent_on_the_measured_shape(self):
        nb = {"cells": [md("Regre de l'utilite :\n\n$$\nu_1(x, y) = x + y\n$$\n")]}
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "n.ipynb"
            p.write_text(json.dumps(nb), encoding="utf-8")
            self.assertEqual(clc.scan_notebook(p), [])


# --- Negative controls: shapes a looser detector gets wrong ----------------

class TestNegativeControls(unittest.TestCase):
    def test_code_cell_newline_else_never_scanned(self):
        # discriminant 1: code cells are out of scope (`\nelse:` was the
        # first version's false-positive flood)
        nb = {"cells": [{"cell_type": "code", "id": "c1",
                         "source": "x = 1\nelse:\n    pass"}]}
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "n.ipynb"
            p.write_text(json.dumps(nb), encoding="utf-8")
            self.assertEqual(clc.scan_notebook(p), [])

    def test_latex_rowbreak_then_newline_is_legitimate(self):
        # `\\` + real newline inside $$...$$ (measured exclusion)
        text = "$$1 & \\text{si } x \\leq 0 \\\\\ne^{-x} & \\text{sinon}$$"
        self.assertEqual(clc.find_defects(text), [])

    def test_single_backslash_newline_excluded(self):
        text = "$$f(x) =\\\n\\max(x, 0)$$"
        self.assertEqual(clc.find_defects(text), [])

    def test_dollar_in_backticks_is_code(self):
        # v1 FP class: `$FILE` in backticks paired with a later `$`
        text = "run `cat $FILE` then\necho \"$REVIEW\" > out.rev"
        self.assertEqual(clc.find_defects(text), [])

    def test_prose_newline_between_currency_dollars(self):
        # v1 FP class: two unrelated dollars on two lines, LF between,
        # next word starts with "un"/"est" (single-letter queue collision)
        text = "Le montant est $100k\nun risque de $1k par trade suffit"
        self.assertEqual(clc.find_defects(text), [])

    def test_single_letter_queue_requires_word_boundary(self):
        # TAB + "op" as a whole word is \top; TAB + "option" is not a command
        text = "le sommet $\top$ mais pas $	optionnel$"
        hits = clc.find_defects(text)
        self.assertEqual([h["command"] for h in hits], ["\\top"])

    def test_plain_tab_whitespace_inside_math(self):
        # a TAB that is just spacing, followed by a non-queue word
        text = "$ x + y $\t et $\tz + t$ mais $\tzero$"
        hits = clc.find_defects(text)
        # \tzero: "z" is not a queue for t; only... none match
        self.assertEqual(hits, [])

    def test_escaped_dollar_not_a_delimiter(self):
        text = "prix \\$5 et \\$10 : pas de portee math du tout\nestimation"
        self.assertEqual(clc.find_defects(text), [])

    def test_plain_newline_still_ends_inline_scope(self):
        # #20145 widened the inline scope past a LF, but ONLY when the LF is
        # preceded by a control character. A plain prose newline (preceded
        # by any other character) must still close the scope -- otherwise
        # two unrelated dollars pair up again, the v1 false-positive class.
        text = "le montant est $100k\net le gain est $1k par trade"
        self.assertEqual(clc.find_defects(text), [])

    def test_lf_after_ctrl_still_obeys_word_boundary(self):
        # the LF is skipped before matching, the word-boundary rule is not:
        # `arepsilonXYZ` continues a word, so it is not \varepsilon
        self.assertEqual(clc.find_defects("$x^\v\narepsilonXYZ$"), [])

    def test_lf_after_ctrl_outside_any_queue_is_clean(self):
        # a control char + LF whose continuation matches no command queue
        # stays silent -- the widening must not turn every control char
        # into a hit
        self.assertEqual(clc.find_defects("$x^\v\nzzz y$"), [])

    def test_display_scope_unchanged_by_the_widening(self):
        # display scopes already spanned lines; the #20145 change must not
        # alter their verdict on the measured legitimate row-break shape
        text = "$$1 & \\text{si } x \\leq 0 \\\\\ne^{-x} & \\text{sinon}$$"
        self.assertEqual(clc.find_defects(text), [])


# --- PR-diff scope: renamed/deleted files are ghosts, not targets -----------

class TestPrDiffSkipsRenamedAwayFiles(unittest.TestCase):
    """#14901: a notebook renamed on main AFTER the branch point shows up in
    the three-dot diff as deleted-at-base; the scanner tried to open it and
    the run died UNREADABLE. A file absent from the PR's tree has nothing
    to scan."""

    def test_pr_diff_skips_files_absent_from_the_working_tree(self):
        import subprocess as sp
        with tempfile.TemporaryDirectory() as d:
            old_root = clc.REPO_ROOT
            clc.REPO_ROOT = Path(d)
            try:
                def git(*a):
                    sp.run(["git", *a], cwd=d, check=True, capture_output=True)
                git("init", "-q", "-b", "main")
                git("config", "user.email", "t@t")
                git("config", "user.name", "t")
                (Path(d) / "ghost.ipynb").write_text("{}", encoding="utf-8")
                git("add", "-A")
                git("commit", "-qm", "base has ghost")
                git("rm", "-q", "ghost.ipynb")
                git("commit", "-qm", "pr removes ghost")
                # diff HEAD~1..HEAD names ghost.ipynb; the working tree
                # (HEAD) does not have it
                files = clc.pr_diff_files("HEAD~1", "HEAD")
                self.assertEqual(files, [])
            finally:
                clc.REPO_ROOT = old_root


# --- Exit codes -------------------------------------------------------------

class TestMainExitCodes(unittest.TestCase):

    def _run(self, nb: dict) -> int:
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "n.ipynb"
            p.write_text(json.dumps(nb), encoding="utf-8")
            return clc.main(["--path", str(p)])

    def test_exit_1_on_defect(self):
        nb = {"cells": [md("Pour $\theta = 0.8$")]}
        self.assertEqual(self._run(nb), 1)

    def test_exit_0_on_clean(self):
        nb = {"cells": [md(r"Pour $\theta = 0.8$ rendu correctement")]}
        self.assertEqual(self._run(nb), 0)

    def test_exit_2_on_unreadable(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "broken.ipynb"
            p.write_text("{not json", encoding="utf-8")
            self.assertEqual(clc.main(["--path", str(p)]), 2)


if __name__ == "__main__":
    unittest.main()
