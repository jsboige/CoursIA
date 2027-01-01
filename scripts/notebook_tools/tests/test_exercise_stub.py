"""Tests for scripts/notebook_tools/exercise_stub.py.

The counter-tests of issue #34815: the strip of the literals and the
comments used to read the LITERALS first and the comments afterwards, so a
quote character that opened no real literal -- an elision in a French
comment, a quote inside a comment, the prime of a Lean identifier -- opened
a phantom literal, closed on the next quote and erased a real `sorry` with
it. The scan then missed the leak it exists to catch.

Each test below is the witness of one case of the table of the issue: it
fails on the head of #34747 (`d5bf7d9f`) and passes on the head of this
branch.
"""

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from exercise_stub import code_only, is_exercise_stub  # noqa: E402
from scan_enrich_quality import scan_solution_leak  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _code(source: str) -> dict:
    return {"cell_type": "code", "source": [source], "execution_count": 1,
            "outputs": []}


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source]}


THEOREM = "theorem add_comm (a b : Nat) : a + b = b + a := by"

# The worked proof in front of the exercise: it shares `add_comm` and
# `theorem` with the code cell, so the leak is detected.
PROOF_MD = _md("### Exercice\n```lean\n" + THEOREM + "\n"
               "  exact Nat.add_comm a b\n```")


def _cats(findings: list[dict]) -> set[str]:
    return {f["category"] for f in findings}


# ---------------------------------------------------------------------------
# The scan: the leak is seen again
# ---------------------------------------------------------------------------

class TestApostropheInComment:
    """The seven cells of the table of #34815: each one must raise the
    SOLUTION_LEAK it raised before #34747."""

    @pytest.mark.parametrize("label,src", [
        ("elision", "-- l'algorithme ci-dessous\n" + THEOREM + "\n  sorry\n-- c'est correct"),
        ("english", "-- it's symmetric\n" + THEOREM + "\n  sorry\n-- it's done"),
        ("two elisions", "-- l'énoncé, l'hypothèse : prouver l'égalité\n"
                         + THEOREM + "\n  sorry\n-- c'est fini"),
        ("quote in comment", '-- voir "Nat.add_comm\n' + THEOREM + "\n  sorry\n-- fin\""),
        ("no comment", THEOREM + "\n  sorry"),
        ("plain comment", "-- demonstration\n" + THEOREM + "\n  sorry\n-- fin"),
        ("two elisions, no trailing", "-- l'algorithme ci-dessous, l'hypothèse\n"
                                       + THEOREM + "\n  sorry"),
    ])
    def test_leak_is_detected(self, label, src):
        f = scan_solution_leak([PROOF_MD, _code(src)])
        assert _cats(f) == {"SOLUTION_LEAK"}, label
        assert f[0]["severity"] == "HIGH", label


# ---------------------------------------------------------------------------
# The stub detection: the forms that are NOT placeholders
# ---------------------------------------------------------------------------

class TestLiteralsAreNotPlaceholders:
    """The nine forms that must keep their `sorry` masked: the literal is
    a mention, not a placeholder."""

    @pytest.mark.parametrize("label,src", [
        ("triple double", 's = """\ntheorem t : True := by sorry\n"""'),
        ("triple single", "s = '''\ntheorem t : True := by sorry\n'''"),
        ("csharp verbatim", 's = @"theorem t : True := by sorry";'),
        ("rust raw", 's = r#"theorem t : True := by sorry"#;'),
        ("python raw", 's = r"theorem t : True := by sorry"'),
        ("simple line", 's = "theorem t : True := by sorry";'),
        ("backtick raw", "s = `theorem t : True := by sorry`;"),
        ("counting cell", 'if (src.Contains("sorry")) { }\n'
                          'return (0, CountOccurrences(src, "sorry"));'),
        ("python template",
         'theorem = "theorem add_comm_example (a b : Nat) : a + b = b + a := by sorry"'),
    ])
    def test_literal_is_not_a_placeholder(self, label, src):
        assert is_exercise_stub(src) is False, label


class TestPlaceholdersAreSeen:
    """The three positions of a Lean placeholder, and the three prime
    identifiers that #34747 missed."""

    def test_python_raw_string_with_escaped_quote_keeps_following_placeholder(self):
        src = r'''pat = r"\""
s = "x"
sorry
'''
        compile(src, "<raw-string-counterexample>", "exec")
        assert "sorry" in code_only(src)
        assert is_exercise_stub(src) is True

    @pytest.mark.parametrize("label,src", [
        ("standalone", "theorem t : True := by\n  sorry"),
        ("term", "theorem t : True := by sorry"),
        ("definition", "theorem t : True := sorry"),
        ("prime n'", "theorem t (n' : Nat) : n' + 0 = n' := by sorry -- c'est trivial"),
        ("prime k'", "theorem t (k' : Nat) : k' = k' := by\n  sorry"),
        ("prime and comment", "theorem t (m' : Nat) : m' = m' := by\n  sorry -- l'hypothèse"),
    ])
    def test_placeholder_is_seen(self, label, src):
        assert is_exercise_stub(src) is True, label


# ---------------------------------------------------------------------------
# The strip itself
# ---------------------------------------------------------------------------

class TestCodeOnly:
    def test_comment_is_removed_and_the_placeholder_kept(self):
        out = code_only("-- l'algorithme ci-dessous\ntheorem t : True := by\n"
                        "  sorry\n-- c'est correct")
        assert "sorry" in out
        assert "algorithme" not in out
        assert "correct" not in out

    def test_quote_inside_a_comment_does_not_open_a_literal(self):
        # The witness of the bug: the quote of the comment closed on the
        # quote of the next line and erased the theorem between them.
        out = code_only('-- voir "Nat.add_comm\ntheorem t : True := by\n  sorry\n-- fin"')
        assert "Nat.add_comm" not in out
        assert "sorry" in out

    def test_prime_is_not_a_quote(self):
        out = code_only("theorem t (n' : Nat) : n' + 0 = n' := by sorry")
        assert out.count("n'") == 3
        assert "sorry" in out

    def test_python_prefix_still_opens_a_literal(self):
        out = code_only("f'{x}' + 'abc'")
        assert "x" not in out
        assert "abc" not in out

    @pytest.mark.parametrize("src", [
        'value = "unclosed string\nsorry\n',
        "value = 'unclosed string\nsorry\n",
        'value = """unclosed string\nsorry\n',
        "value = '''unclosed string\nsorry\n",
        'value = @"unclosed string\nsorry\n',
        'value = r#"unclosed string\nsorry\n',
        "value = `unclosed string\nsorry\n",
        "/* unclosed comment\nsorry\n",
        "/- unclosed comment\nsorry\n",
    ])
    def test_unclosed_literal_or_block_comment_keeps_remainder_visible(self, src):
        assert "sorry" in code_only(src)
        assert is_exercise_stub(src) is True


# ---------------------------------------------------------------------------
# Nested Lean block comments (#34815, remontee de revue sur #34870)
# ---------------------------------------------------------------------------

class TestNestedLeanBlockComments:
    """A Lean block comment nests: `/-` opens, `-/` closes the INNERMOST one.
    Reading the block with `src.find("-/", i + 2)` stopped at the first
    closing, so `/- a /- b -/ sorry -/` reopened the `sorry` as code and a
    cell quoting a skeleton became an exercise stub -- a false positive of
    the class (h) HIGH finding of `scan_solution_leak()`.
    """

    @pytest.mark.parametrize("label,src", [
        ("depth 2", "/- a /- b -/ sorry -/\nint x = 1;"),
        ("depth 3", "/- a /- b /- c -/ sorry -/ -/\nint x = 1;"),
        ("doc comment", "/-! notice\n  /- interne : sorry -/\n  suite -/\nint x = 1;"),
        ("nested with apostrophe", "/- l'énoncé /- c'est fini -/ sorry -/\nint x = 1;"),
    ])
    def test_nested_comment_hides_its_placeholder(self, label, src):
        assert "sorry" not in code_only(src), label
        assert is_exercise_stub(src) is False, label

    def test_placeholder_after_the_outer_closing_is_still_seen(self):
        src = ("/- a /- b -/ sorry -/\n"
               "theorem t : True := by\n  sorry\n")
        out = code_only(src)
        assert "sorry" in out
        assert "-/" not in out
        assert is_exercise_stub(src) is True

    def test_unclosed_nested_comment_keeps_the_remainder_visible(self):
        # The outer block is still open at the end of the source: malformed
        # source must not hide a `sorry`, as for a non-nested unclosed block.
        src = "/- a /- b -/\nsorry\n"
        assert "sorry" in code_only(src)
        assert is_exercise_stub(src) is True

    @pytest.mark.parametrize("label,src", [
        ("plain", "/- une mention : sorry dans un commentaire -/\nint x = 1;"),
        ("multiline", "/-\n  /- sorry -/\n  suite\n-/\nint x = 1;"),
    ])
    def test_non_nested_block_comment_is_unchanged(self, label, src):
        assert "sorry" not in code_only(src), label
        assert is_exercise_stub(src) is False, label

    def test_csharp_block_comment_does_not_nest(self):
        # `/* ... */` closes on the FIRST `*/` in C#: a `/` inside it is not
        # an opener, and the code after the closing stays visible.
        src = "/* mention /- sorry */\nsorry\n"
        out = code_only(src)
        assert "mention" not in out
        assert "sorry" in out
        assert is_exercise_stub(src) is True
