#!/usr/bin/env python
"""Tests for scripts/ci/quarto_css_delta.py -- the comment-only stylesheet rule.

Split out of test_quarto_render_scope.py (#34510) together with the module
they exercise: both files had crossed the 800-line ceiling for scripts.
"""
from __future__ import annotations

import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import quarto_render_scope as qrs  # noqa: E402  (puts scripts/ci on sys.path)
import quarto_css_delta as qcd  # noqa: E402

ENTRIES = ["index.qmd", "README.md", "*.qmd",
           "MyIA.AI.Notebooks/Search/Search-02c.ipynb"]


def test_the_css_module_is_ci_machinery_not_a_full_render_trigger():
    """Its ``scripts/ci/quarto_`` prefix would otherwise force a full render
    of the site for a change that never alters how a document renders."""
    assert "scripts/ci/quarto_css_delta.py" in qrs.CI_MACHINERY
    mode, files, _ = qrs.decide([("M", "scripts/ci/quarto_css_delta.py")], ENTRIES)
    assert mode == "scoped"
    assert files == ["index.qmd", "README.md"]


# ---------------------------------------------------------------------------
# decide -- a comment-only stylesheet delta is not a content change (#34103)
# ---------------------------------------------------------------------------

_CSS_BASE = (".coursia-launch-buttons {\n"
             "  display: flex;\n"
             "}\n")
_CSS_COMMENT_ONLY = ("/* Boutons de lancement. La passe : "
                     "scripts/notebook_tools/curriculum/launch_buttons.py */\n"
                     ".coursia-launch-buttons {\n"
                     "  display: flex;\n"
                     "}\n")
_CSS_RULE_CHANGED = (".coursia-launch-buttons {\n"
                      "  display: block;\n"
                      "}\n")


def test_strip_css_comments_removes_block_and_multiline_comments():
    text = ("/* one line */ .a { color: red; }\n"
            "/* multi\n   line */ .b { color: blue; } /* trailing */\n")
    assert qcd.strip_css_comments(text) == " .a { color: red; }\n .b { color: blue; } \n"


def test_strip_css_comments_returns_none_when_unbalanced():
    assert qcd.strip_css_comments("/* unterminated .a {}") is None
    assert qcd.strip_css_comments(".a {} */") is None


def test_css_texts_differ_only_in_comments():
    assert qcd.css_texts_differ_only_in_comments(_CSS_BASE, _CSS_COMMENT_ONLY)
    assert qcd.css_texts_differ_only_in_comments(_CSS_BASE, _CSS_BASE)
    assert not qcd.css_texts_differ_only_in_comments(_CSS_BASE, _CSS_RULE_CHANGED)
    assert not qcd.css_texts_differ_only_in_comments("/* open", _CSS_BASE)


def test_css_canonical_preserves_quoted_string_content():
    assert not qcd.css_texts_differ_only_in_comments(
        '.a::after { content: "hello  world"; }',
        '.a::after { content: "hello world"; }')
    assert qcd.css_texts_differ_only_in_comments(
        '.a::after { content: "hello world"; }',
        '/* note */ .a::after { content: "hello world"; }')


def test_comment_only_root_theme_does_not_force_full():
    """The measured case (#34103): one comment line in styles.css paid the
    full render of 3 896 documents and the control died at 137."""
    rows = [("M", "styles.css")]
    mode, files, _ = qrs.decide(rows, ENTRIES,
                                 css_comment_only_paths=frozenset({"styles.css"}))
    assert mode == "empty"
    assert files == []


def test_stylesheet_change_without_comment_only_proof_still_forces_full():
    rows = [("M", "styles.css")]
    assert qrs.decide(rows, ENTRIES)[0] == "full"
    assert qrs.decide(rows, ENTRIES, css_comment_only_paths=frozenset())[0] == "full"


def test_rule_change_in_stylesheet_is_not_exempted():
    """A negative witness: the exemption is keyed on the measured comparison,
    so a rule change keeps the full render even when the path is listed."""
    assert not qcd.css_texts_differ_only_in_comments(_CSS_BASE, _CSS_RULE_CHANGED)


def test_comment_markers_inside_strings_are_not_comments():
    """Review of #34510: the `/*` and `*/` live inside strings, so the colour
    change between them is a real rule change, not a comment edit."""
    base = 'a::before{content:"/*"} b{color:red} c::after{content:"*/"}'
    head = 'a::before{content:"/*"} b{color:blue} c::after{content:"*/"}'
    assert not qcd.css_texts_differ_only_in_comments(base, head)
    assert qcd.css_texts_differ_only_in_comments(base, base)


def test_escaped_quote_keeps_string_boundaries():
    """Review of #34510: an escaped quote inside a string must not end the
    string early, or the spaces inside it would be collapsed."""
    base = r'a{content:"x\"  y"}'
    head = r'a{content:"x\" y"}'
    assert not qcd.css_texts_differ_only_in_comments(base, head)
    assert qcd.css_texts_differ_only_in_comments(
        base, r'/* note */ a{content:"x\"  y"}')


def test_comment_separating_two_tokens_is_a_real_change():
    """Review of #34510: removing the comment would join `.a` and `b` into
    the new selector `.ab`."""
    assert not qcd.css_texts_differ_only_in_comments(
        '.a/* n */b{color:red}', '.ab{color:red}')


def test_comment_edited_in_place_stays_comment_only():
    assert qcd.css_texts_differ_only_in_comments(
        '.a{color:red} /* old note */ .b{color:blue}',
        '.a{color:red} /* new note */ .b{color:blue}')


def test_comment_only_scss_does_not_force_full():
    rows = [("M", "assets/theme.scss")]
    mode, _, _ = qrs.decide(rows, ENTRIES,
                             css_comment_only_paths=frozenset({"assets/theme.scss"}))
    assert mode == "empty"


def test_comment_only_css_alongside_a_document_scopes_to_the_document():
    rows = [("M", "styles.css"),
            ("M", "MyIA.AI.Notebooks/Search/Search-02c.ipynb")]
    mode, files, _ = qrs.decide(rows, ENTRIES,
                                 css_comment_only_paths=frozenset({"styles.css"}))
    assert mode == "scoped"
    assert files == ["MyIA.AI.Notebooks/Search/Search-02c.ipynb"]
