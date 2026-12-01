#!/usr/bin/env python
"""Tests for scripts/ci/quarto_navigation.py -- the navigation-only delta rule.

Split out of test_quarto_render_scope.py (#29522): the navigation helpers
live in their own module, so their witnesses live in their own file -- the
test module had crossed the 800-line ceiling for new scripts.

The rule stays narrow, and the failure it must not swallow is explicit: the
delta has to stay INSIDE a navigation block, and a navigation link to a page
that does not exist stays a FAILURE. Narrowing the scope around a broken
link would hide the very defect the check exists for.
"""
from __future__ import annotations

import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import quarto_render_scope as qrs  # noqa: E402


# ---------------------------------------------------------------------------
# The navigation blocks -- #29497
#
# A navigation entry is not a project-config change: the navigation is
# rendered on EVERY page, so a handful of pages exercises it exactly as well
# as the whole site does. The measured cost of not knowing that: PR #28912
# (two navbar lines) paid the full render, and its Quarto PR check ran
# 56 min 58 s (05:51:28Z -> 06:48:26Z) against the 60-min ceiling -- three
# minutes of margin for one page.
#
# The rule stays narrow, and the failure it must not swallow is explicit: the
# delta has to stay INSIDE a navigation block, and a navigation link to a
# page that does not exist stays a FAILURE. Narrowing the scope around a
# broken link would hide the very defect the check exists for.
# ---------------------------------------------------------------------------

YML_NAV = """project:
  type: site
  render:
    - "index.qmd"
    - "README.md"
    - "*.qmd"
    - "docs/parcours.qmd"

site:
  title: "CoursIA"
  navbar:
    title: "CoursIA"
    left:
      - href: index.qmd
        text: "Accueil"
      - href: docs/parcours.qmd
        text: "Parcours"
    right:
      - icon: github
        href: https://github.com/jsboige/CoursIA

format:
  html:
    theme: cosmo
"""

ENTRIES_NAV = ["index.qmd", "README.md", "*.qmd", "docs/parcours.qmd"]

_NAV_ENTRY = '      - href: docs/parcours.qmd\n        text: "Parcours"\n'
_NAV_NEW_ENTRY = ('      - href: sciences-et-calcul.qmd\n'
                   '        text: "Sciences et calcul"\n')

YML_NAV_ADDED = YML_NAV.replace(_NAV_ENTRY, _NAV_ENTRY + _NAV_NEW_ENTRY)


def test_nav_hrefs_reads_every_link_the_navigation_declares():
    assert qrs.nav_hrefs(YML_NAV) == ["index.qmd", "docs/parcours.qmd",
                                      "https://github.com/jsboige/CoursIA"]


def test_outside_nav_blocks_drops_the_whole_navigation():
    out = qrs.outside_nav_blocks(YML_NAV)
    assert "navbar:" not in out
    assert "Accueil" not in out
    assert "theme: cosmo" in out        # the project config survives


def test_nav_delta_detects_a_navigation_only_change():
    confined, added = qrs.yml_nav_delta(YML_NAV, YML_NAV_ADDED)
    assert confined is True
    assert added == ["sciences-et-calcul.qmd"]


def test_nav_delta_sees_a_project_config_change():
    """Negative control: the rule must not swallow a real config change."""
    changed = YML_NAV.replace("theme: cosmo", "theme: flatly")
    confined, added = qrs.yml_nav_delta(YML_NAV, changed)
    assert confined is False
    assert added == []


def test_nav_delta_tolerates_the_generated_render_list_churn():
    """The job regenerates the list one step BEFORE this script runs, and
    `--apply` rewrites it one step after: its churn says nothing about how a
    document renders."""
    head = YML_NAV_ADDED.replace('    - "*.qmd"',
                                  '    - "*.qmd"\n    - "sciences-et-calcul.qmd"')
    confined, added = qrs.yml_nav_delta(YML_NAV, head)
    assert confined is True
    assert added == ["sciences-et-calcul.qmd"]


def test_nav_delta_tolerates_a_render_list_only_change():
    """A delta confined to the generated list is a navigation-confined delta
    with no added href -- the smoke set, and nothing more."""
    head = YML_NAV.replace('    - "*.qmd"', '    - "*.qmd"\n    - "parcours.qmd"')
    confined, added = qrs.yml_nav_delta(YML_NAV, head)
    assert confined is True
    assert added == []


def test_the_sidebar_is_a_navigation_block_too():
    yml = YML_NAV.replace("  navbar:", "  sidebar:")
    added = yml.replace(_NAV_ENTRY, _NAV_ENTRY + _NAV_NEW_ENTRY)
    confined, hrefs = qrs.yml_nav_delta(yml, added)
    assert confined is True
    assert hrefs == ["sciences-et-calcul.qmd"]


def test_a_nested_navigation_is_not_the_site_navigation():
    """Only the direct children of the site root are navigations: a `navbar:`
    nested elsewhere is a config key, and scoping it down would be unsound."""
    yml = YML_NAV.replace("  navbar:", "  format:\n    navbar:")
    confined, _ = qrs.yml_nav_delta(yml, yml)
    assert confined is True
    assert qrs.nav_hrefs(yml) == []


def test_nav_scope_resolves_an_added_href_to_its_document(tmp_path):
    (tmp_path / "sciences-et-calcul.qmd").write_text("---\ntitle: x\n---\n",
                                                      encoding="utf-8")
    status, targets, reason = qrs.nav_scope(YML_NAV, YML_NAV_ADDED,
                                             repo_root=tmp_path)
    assert status == "confined"
    assert targets == ["sciences-et-calcul.qmd"]
    assert "1 navigation target" in reason


def test_nav_scope_fails_on_an_href_to_a_missing_page(tmp_path):
    """The positive control the issue asks for: a navigation link to a page
    that is not there stays a failure, checked BEFORE the scope is narrowed.
    Without it, the narrowed render would simply not build the missing page
    and the check would report success on a broken navigation."""
    status, missing, reason = qrs.nav_scope(YML_NAV, YML_NAV_ADDED,
                                             repo_root=tmp_path)
    assert status == "missing"
    assert missing == ["sciences-et-calcul.qmd"]
    assert "no existing page" in reason


def test_an_external_navigation_link_is_not_a_missing_page(tmp_path):
    kind, path = qrs.classify_nav_href("https://github.com/jsboige/CoursIA",
                                        tmp_path)
    assert kind == "external"
    assert path is None


def test_a_directory_navigation_link_resolves_to_its_index(tmp_path):
    (tmp_path / "docs").mkdir()
    (tmp_path / "docs" / "index.qmd").write_text("x", encoding="utf-8")
    kind, path = qrs.classify_nav_href("docs", tmp_path)
    assert kind == "file"
    assert path == "docs/index.qmd"


def test_navigation_only_delta_scopes_to_smoke_plus_target():
    mode, files, reason = qrs.decide([("M", "_quarto.yml")], ENTRIES_NAV,
                                      nav_confined=True,
                                      nav_targets=["sciences-et-calcul.qmd"])
    assert mode == "scoped"
    assert files == ["index.qmd", "README.md", "sciences-et-calcul.qmd"]
    assert "navigation delta" in reason


def test_navigation_delta_keeps_the_changed_documents_it_touches():
    rows = [("M", "_quarto.yml"), ("M", "docs/parcours.qmd")]
    mode, files, _ = qrs.decide(rows, ENTRIES_NAV, nav_confined=True,
                                 nav_targets=["sciences-et-calcul.qmd"])
    assert mode == "scoped"
    assert "docs/parcours.qmd" in files
    assert "sciences-et-calcul.qmd" in files


def test_a_config_change_still_forces_full():
    """The rule the issue requires to be preserved: any other difference in
    `_quarto.yml` -> full render."""
    assert qrs.decide([("M", "_quarto.yml")], ENTRIES_NAV)[0] == "full"


def test_the_real_quarto_yml_carries_a_navigation_block():
    """The rule reads a block that has to exist in the repo's own config."""
    text = qrs.QUARTO_YML.read_text(encoding="utf-8")
    assert qrs.nav_block_ranges(text.splitlines()), \
        "the repo's _quarto.yml must carry a navigation block"
    assert "index.qmd" in qrs.nav_hrefs(text)


def test_every_navigation_href_of_the_real_config_designs_an_existing_page():
    """A navigation link to a missing page is a defect: the repo's own config
    must have none, or the organ would start failing PRs for a defect the
    repository already carries."""
    text = qrs.QUARTO_YML.read_text(encoding="utf-8")
    missing = [h for h in qrs.nav_hrefs(text)
               if qrs.classify_nav_href(h, qrs.REPO_ROOT)[0] == "missing"]
    assert missing == []
