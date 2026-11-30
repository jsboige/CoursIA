#!/usr/bin/env python
"""Tests for scripts/ci/quarto_render_scope.py.

The script decides how much of the Quarto site a PR check must render. Getting
that decision wrong is not symmetric:

- **too WIDE** costs an hour of a self-hosted slot and starves the PR gate
  (the defect #14429 fixes);
- **too NARROW** renders fewer documents than the PR changed, and reports
  ``success`` for a document nobody built -- a green check that measured
  nothing. That is the failure this suite exists to make impossible.

So every FULL trigger is asserted individually (a trigger silently dropped from
the tuple would not raise -- it would just return a smaller, cleaner-looking
scope), and ``restrict_yaml`` is asserted to preserve the project's other keys
and the whole tail of the file byte-for-byte.

Tests are CPU-only: no ``git``, no subprocess -- ``decide`` and
``restrict_yaml`` are pure and the changed-file rows are hand-built. Three
exceptions, all deliberate: ``test_every_glob_in_the_real_render_list_is
_representable`` reads the repo's own ``_quarto.yml``,
``test_changed_files_deepens_a_shallow_checkout_and_retries`` drives real git
in a throwaway repo -- the shallow-crash it guards against is plumbing, and a
mock would test the mock -- and ``test_config_named_assets_finds_the_real_
theme`` calls the config scan itself, which reads the repo's configs through
git exactly as the script does in CI. A fixture cannot catch
someone adding an entry this module's glob translator would silently
under-match, and under-matching is the failure mode above.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

# Ensure scripts/ is importable when invoked from anywhere in the repo.
SCRIPTS_DIR = Path(__file__).resolve().parent.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import quarto_render_scope as qrs  # noqa: E402


YML = """project:
  type: site
  output-dir: _site
  render:
    # Landing pages
    - "index.qmd"
    # READMEs
    - "README.md"
    - "MyIA.AI.Notebooks/Search/README.md"
    # Notebooks
    - "MyIA.AI.Notebooks/Search/Search-02c.ipynb"
    - "MyIA.AI.Notebooks/Search/Search-3.ipynb"

site:
  title: "CoursIA"
  navbar:
    left:
      - text: "Accueil"

format:
  html:
    theme: cosmo
"""

ENTRIES = [
    "index.qmd",
    "README.md",
    "MyIA.AI.Notebooks/Search/README.md",
    "MyIA.AI.Notebooks/Search/Search-02c.ipynb",
    "MyIA.AI.Notebooks/Search/Search-3.ipynb",
]


# ---------------------------------------------------------------------------
# render_list_entries
# ---------------------------------------------------------------------------

def test_render_list_entries_reads_every_quoted_path():
    assert qrs.render_list_entries(YML) == ENTRIES


def test_render_list_entries_stops_at_next_top_level_key():
    """`site:` / `format:` carry quoted strings too -- none may leak in."""
    entries = qrs.render_list_entries(YML)
    assert not any("Accueil" in e or "cosmo" in e or e == "CoursIA" for e in entries)


# ---------------------------------------------------------------------------
# decide -- FULL triggers, each asserted on its own
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("path", list(qrs.FULL_RENDER_TRIGGERS))
def test_every_declared_full_trigger_forces_full(path):
    """Asserted from the tuple itself: adding a trigger adds a test."""
    mode, files, _ = qrs.decide([("M", path)], ENTRIES)
    assert mode == "full"
    assert files == []


def test_preprocessing_script_forces_full():
    for p in ("scripts/ci/quarto_yaml_safe.py",
              "scripts/ci/quarto_csharp_kernel_fix.py",
              # NOT regen_quarto_render.py: it is CI machinery (#14431). Its
              # hypothetical sibling below keeps the prefix rule honest (famille
              # relogée scripts/ci/, #13737 V3).
              "scripts/ci/regen_quarto_render_helper.py"):
        assert qrs.decide([("M", p)], ENTRIES)[0] == "full", p


def test_theme_and_metadata_suffixes_force_full():
    for p in ("custom.scss", "assets/extra.css", "MyIA.AI.Notebooks/_metadata.yml"):
        assert qrs.decide([("M", p)], ENTRIES)[0] == "full", p


def test_deleting_a_rendered_document_forces_full():
    """A deletion cannot be rendered, and it breaks links from pages that stay."""
    mode, _, reason = qrs.decide([("D", "MyIA.AI.Notebooks/Search/Search-3.ipynb")], ENTRIES)
    assert mode == "full"
    assert "link integrity" in reason


def test_deleting_an_unlisted_file_does_not_force_full():
    """Only deletions of RENDERED documents matter -- otherwise every PR is full."""
    assert qrs.decide([("D", "scripts/some_helper.py")], ENTRIES)[0] == "empty"


# ---------------------------------------------------------------------------
# decide -- SCOPED / EMPTY
# ---------------------------------------------------------------------------

def test_scoped_selects_exactly_the_changed_rendered_documents():
    rows = [("M", "MyIA.AI.Notebooks/Search/Search-3.ipynb"),
            ("M", "scripts/unrelated.py")]
    mode, files, _ = qrs.decide(rows, ENTRIES)
    assert mode == "scoped"
    assert files == ["MyIA.AI.Notebooks/Search/Search-3.ipynb"]


def test_scoped_preserves_render_list_order_not_diff_order():
    """Quarto reads the list in order; the diff order must not reshuffle it."""
    rows = [("M", "MyIA.AI.Notebooks/Search/Search-3.ipynb"),
            ("A", "index.qmd")]
    _, files, _ = qrs.decide(rows, ENTRIES)
    assert files == ["index.qmd", "MyIA.AI.Notebooks/Search/Search-3.ipynb"]


def test_added_document_is_scoped_in():
    _, files, _ = qrs.decide([("A", "MyIA.AI.Notebooks/Search/README.md")], ENTRIES)
    assert files == ["MyIA.AI.Notebooks/Search/README.md"]


def test_empty_when_nothing_rendered_changed():
    mode, files, _ = qrs.decide([("M", "scripts/pick_idle_grain.py")], ENTRIES)
    assert mode == "empty"
    assert files == []


def test_no_changes_at_all_is_empty_never_scoped():
    """An empty selection must never reach `quarto render`: with no file
    argument and an empty list, Quarto would render the whole site -- the exact
    inverse of the intent."""
    assert qrs.decide([], ENTRIES)[0] == "empty"


# ---------------------------------------------------------------------------
# restrict_yaml
# ---------------------------------------------------------------------------

def test_restrict_yaml_keeps_only_the_selection():
    keep = ["MyIA.AI.Notebooks/Search/Search-3.ipynb"]
    out = qrs.restrict_yaml(YML, keep)
    assert qrs.render_list_entries(out) == keep


def test_restrict_yaml_preserves_other_project_keys():
    out = qrs.restrict_yaml(YML, ["README.md"])
    assert "  type: site" in out
    assert "  output-dir: _site" in out
    assert out.startswith("project:")


def test_restrict_yaml_preserves_the_tail_byte_for_byte():
    """Everything from the next top-level key on must survive untouched."""
    tail_of = lambda t: t[t.index("site:"):]  # noqa: E731
    out = qrs.restrict_yaml(YML, ["README.md"])
    assert tail_of(out) == tail_of(YML)


def test_restrict_yaml_is_idempotent():
    once = qrs.restrict_yaml(YML, ["README.md"])
    twice = qrs.restrict_yaml(once, ["README.md"])
    assert once == twice


def test_restrict_yaml_drops_the_original_comments_with_the_entries():
    """Leaving `# Notebooks` above a list that no longer has any is misleading."""
    out = qrs.restrict_yaml(YML, ["README.md"])
    assert "# Landing pages" not in out
    assert "# Notebooks" not in out
    assert "SCOPED to this PR" in out


# ---------------------------------------------------------------------------
# glob entries
#
# The real list carries `*.qmd`, covering index.qmd -- the remaining root
# landing page since parcours.qmd moved under docs/ (#13751, covered by its
# explicit entry). An exact-string intersection matched neither: a PR
# editing index.qmd fell through to `empty`, skipped the render step, and
# reported success having built nothing. These pin the fix.
# ---------------------------------------------------------------------------

YML_GLOB = """project:
  type: site
  render:
    - "*.qmd"
    - "docs/**/*.md"
    - "README.md"

site:
  title: "CoursIA"
"""

ENTRIES_GLOB = ["*.qmd", "docs/**/*.md", "README.md"]


def test_render_list_entries_reads_glob_entries_verbatim():
    assert qrs.render_list_entries(YML_GLOB) == ENTRIES_GLOB


def test_glob_entry_selects_the_document_it_covers():
    mode, files, _ = qrs.decide([("M", "index.qmd")], ENTRIES_GLOB)
    assert mode == "scoped"
    assert files == ["index.qmd"]


def test_single_star_does_not_cross_a_path_separator():
    """`*.qmd` is root-only -- matching `sub/deep.qmd` would render too much."""
    assert qrs.decide([("M", "sub/deep.qmd")], ENTRIES_GLOB)[0] == "empty"


def test_double_star_does_cross_path_separators():
    _, files, _ = qrs.decide([("M", "docs/a/b/guide.md")], ENTRIES_GLOB)
    assert files == ["docs/a/b/guide.md"]


def test_double_star_segment_covers_zero_directory_level():
    """`docs/**/*.md` must cover `docs/parcours.md` -- zero level.

    Measured defect (#29497, family issue): `**` was translated as `.*` and
    the `/` stayed literal, so the pattern demanded AT LEAST one directory
    level. A PR editing `docs/parcours.md` was then left out of the render
    scope -- the site would be built WITHOUT the page it had just changed,
    and the green check proved nothing.
    """
    _, files, _ = qrs.decide([("M", "docs/parcours.md")], ENTRIES_GLOB)
    assert files == ["docs/parcours.md"]


def test_double_star_segment_covers_several_directory_levels():
    """The same glob must still cover the deeper form."""
    _, files, _ = qrs.decide([("M", "docs/a/b/guide.md")], ENTRIES_GLOB)
    assert files == ["docs/a/b/guide.md"]


def test_deleting_a_glob_covered_document_forces_full():
    """The deletion check must see through globs too, or link rot ships."""
    mode, _, reason = qrs.decide([("D", "parcours.qmd")], ENTRIES_GLOB)
    assert mode == "full"
    assert "link integrity" in reason


def test_glob_expansion_keeps_list_order_and_dedupes():
    rows = [("M", "README.md"), ("M", "parcours.qmd"), ("M", "index.qmd")]
    _, files, _ = qrs.decide(rows, ENTRIES_GLOB)
    assert files == ["index.qmd", "parcours.qmd", "README.md"]


def test_unrepresentable_glob_falls_back_to_full_never_to_a_narrow_scope():
    """Under-matching is the dangerous direction: refuse to guess."""
    mode, _, reason = qrs.decide([("M", "README.md")], ["data-[0-9].qmd", "README.md"])
    assert mode == "full"
    assert "unsupported glob" in reason


def test_every_glob_in_the_real_render_list_is_representable():
    """Guards the production list against an entry the translator would miss."""
    entries = qrs.render_list_entries(qrs.QUARTO_YML.read_text(encoding="utf-8"))
    assert entries, "the repo's _quarto.yml must carry a render list"
    unrepresentable = [e for e in entries
                       if qrs.is_glob(e) and qrs.glob_to_regex(e) is None]
    assert unrepresentable == []


# ---------------------------------------------------------------------------
# CI machinery -> smoke set
#
# Positive control on the remedy: without this exemption, THIS script's own PR
# is classified `full` by its own rule and dies on the 60-min ceiling it exists
# to avoid.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("path", list(qrs.CI_MACHINERY))
def test_ci_machinery_alone_renders_a_smoke_set_not_nothing_and_not_everything(path):
    mode, files, _ = qrs.decide([("M", path)], ENTRIES)
    assert mode == "scoped", path
    assert files, "a machinery-only PR must still exercise the render step"
    assert set(files) <= set(qrs.SMOKE_DOCUMENTS)


def test_this_prs_own_change_set_is_not_a_full_render():
    """The exact rows of the PR introducing this file."""
    rows = [("M", ".github/workflows/quarto-pages-deploy.yml"),
            ("M", "scripts/ci/quarto_render_scope.py"),
            ("M", "scripts/tests/test_quarto_render_scope.py")]
    mode, files, _ = qrs.decide(rows, ENTRIES)
    assert mode == "scoped"
    assert files == ["index.qmd", "README.md"]


@pytest.mark.parametrize("path", [
    "scripts/ci/quarto_readme_titles.py",
    "scripts/ci/tests/test_quarto_readme_titles.py",
])
def test_readme_title_machinery_selects_readme_smoke(path):
    mode, files, _ = qrs.decide([("M", path)], ENTRIES)
    assert mode == "scoped"
    assert files == ["index.qmd", "README.md"]


def test_smoke_yields_to_real_changed_documents():
    """The smoke set is a floor for an empty selection, never an addition."""
    rows = [("M", ".github/workflows/quarto-pages-deploy.yml"),
            ("M", "MyIA.AI.Notebooks/Search/Search-3.ipynb")]
    _, files, _ = qrs.decide(rows, ENTRIES)
    assert files == ["MyIA.AI.Notebooks/Search/Search-3.ipynb"]


def test_notebook_rewriting_scripts_still_force_full():
    """The exemption is for scripts that SELECT, never for those that REWRITE.

    Both live under `scripts/quarto_`; only this one is exempt.
    """
    assert qrs.decide([("M", "scripts/ci/quarto_yaml_safe.py")], ENTRIES)[0] == "full"
    assert qrs.decide([("M", "scripts/ci/quarto_render_scope.py")], ENTRIES)[0] == "scoped"


def test_smoke_documents_are_covered_by_the_real_render_list():
    """A smoke document Quarto would not render makes the floor a no-op."""
    entries = qrs.render_list_entries(qrs.QUARTO_YML.read_text(encoding="utf-8"))
    _, files, _ = qrs.decide([("M", ".github/workflows/quarto-pages-deploy.yml")], entries)
    assert sorted(files) == sorted(qrs.SMOKE_DOCUMENTS)


# ---------------------------------------------------------------------------
# The generated render list is not project config -- #14431
#
# `project.render` is produced by scripts/ci/regen_quarto_render.py, which the job
# runs one step BEFORE this script, and which `--apply` rewrites one step
# after. A delta confined to it says WHICH documents render, never HOW one
# renders. Treating it as a project-wide change classified a 73-notebook move
# as `full` (1238 documents, 60.9 min, killed at the 60-min ceiling, PR gate
# starved) -- a PR that could not pass, ever, on rerun.
#
# The narrowing is only worth anything if it still refuses: every test that
# widens the scope here is paired with one that keeps a real config change
# `full`. A rule that stops accusing everyone is indistinguishable from a rule
# that was deleted.
# ---------------------------------------------------------------------------

YML_RENDER_LIST_MOVED = (
    YML.replace('    - "MyIA.AI.Notebooks/Search/Search-3.ipynb"',
                '    - "MyIA.AI.Notebooks/Search/moved/Search-3.ipynb"')
       .replace("    # Notebooks", "    # Notebooks (2)"))
YML_THEME_CHANGED = YML.replace("theme: cosmo", "theme: flatly")


def test_outside_render_block_ignores_entries_and_their_comments():
    """The measured shape of #14431: paths move, and the generator rewrites the
    comment counters next to them (`450 READMEs` -> `454 READMEs`)."""
    assert qrs.outside_render_block(YML) == qrs.outside_render_block(YML_RENDER_LIST_MOVED)


def test_outside_render_block_sees_a_project_config_change():
    assert qrs.outside_render_block(YML) != qrs.outside_render_block(YML_THEME_CHANGED)


def test_outside_render_block_keeps_an_unknown_construct_inside_render():
    """Fail-closed: a key this parser does not model reads as a difference."""
    odd = YML.replace('    - "index.qmd"', '''    freeze: auto
    - "index.qmd"''')
    assert qrs.outside_render_block(YML) != qrs.outside_render_block(odd)


def test_quarto_yml_render_list_only_is_machinery_not_full():
    rows = [("M", "_quarto.yml"),
            ("R", "MyIA.AI.Notebooks/Search/Search-3.ipynb")]
    mode, files, _ = qrs.decide(rows, ENTRIES, yml_render_list_only=True)
    assert mode == "scoped"
    assert files == ["MyIA.AI.Notebooks/Search/Search-3.ipynb"]


def test_quarto_yml_still_forces_full_when_the_delta_leaves_the_list():
    """Negative control. Without it, the test above is equally satisfied by a
    build that simply dropped `_quarto.yml` from FULL_RENDER_TRIGGERS."""
    rows = [("M", "_quarto.yml"),
            ("R", "MyIA.AI.Notebooks/Search/Search-3.ipynb")]
    assert qrs.decide(rows, ENTRIES, yml_render_list_only=False)[0] == "full"


def test_quarto_yml_render_list_only_alone_renders_the_smoke_set():
    """It must not fall through to `empty`: the job would report success for a
    render it never performed."""
    mode, files, _ = qrs.decide([("M", "_quarto.yml")], ENTRIES,
                                yml_render_list_only=True)
    assert mode == "scoped"
    assert files == ["index.qmd", "README.md"]


def test_list_generator_is_machinery_not_a_full_trigger():
    mode, files, _ = qrs.decide([("M", "scripts/ci/regen_quarto_render.py")], ENTRIES)
    assert mode == "scoped"
    assert files == ["index.qmd", "README.md"]


def test_deletion_still_forces_full_under_a_render_list_only_delta():
    """The two rules compose. Dropping an entry from the generated list is
    safe; deleting the document it named still breaks every inbound link."""
    rows = [("M", "_quarto.yml"),
            ("D", "MyIA.AI.Notebooks/Search/Search-3.ipynb")]
    assert qrs.decide(rows, ENTRIES, yml_render_list_only=True)[0] == "full"


def test_14431_shape_scopes_to_the_moved_documents():
    """End to end on the measured case: the regenerated list, its generator,
    and the moved documents themselves."""
    rows = [("M", "_quarto.yml"),
            ("M", "scripts/ci/regen_quarto_render.py"),
            ("R", "MyIA.AI.Notebooks/Search/Search-02c.ipynb"),
            ("R", "MyIA.AI.Notebooks/Search/Search-3.ipynb")]
    mode, files, _ = qrs.decide(rows, ENTRIES, yml_render_list_only=True)
    assert mode == "scoped"
    assert files == ["MyIA.AI.Notebooks/Search/Search-02c.ipynb",
                     "MyIA.AI.Notebooks/Search/Search-3.ipynb"]


# ---------------------------------------------------------------------------
# decide -- a pure MOVE is not a content change (#28576)
# ---------------------------------------------------------------------------

# No config names these basenames: the Roo-Code demo stylesheet is a static
# asset of a demo site, not an input of any rendering.
NO_NAMED_ASSETS = frozenset()

_DEMO_CSS = "Corrections/04-creation-contenu/demo-1-web/css/style.css"
_DEMO_CSS_OLD = ("Corrections/corriges-ateliers-roo/ateliers-initiaux/"
                 "04-creation-contenu/demo-1-web/css/style.css")


def test_pure_move_of_an_unreferenced_asset_does_not_force_full():
    """The measured case (#28576): the only FULL trigger of the PR was two
    R100 moves of a demo stylesheet, and it paid the full render of 3 088
    documents -- killed at the 60-min ceiling, five attempts, same wall."""
    rows = [("R", _DEMO_CSS, _DEMO_CSS_OLD, "100")]
    mode, files, _ = qrs.decide(rows, ENTRIES, named_assets=NO_NAMED_ASSETS)
    assert mode == "empty"
    assert files == []


def test_rename_with_a_changed_content_still_forces_full():
    """Similarity < 100 means the bytes changed: the suffix rule applies
    under its original reason."""
    rows = [("R", _DEMO_CSS, _DEMO_CSS_OLD, "97")]
    assert qrs.decide(rows, ENTRIES, named_assets=NO_NAMED_ASSETS)[0] == "full"


def test_pure_move_of_the_root_theme_still_forces_full():
    """Moving the site theme changes every page."""
    rows = [("R", "assets/styles.css", "styles.css", "100")]
    assert qrs.decide(rows, ENTRIES, named_assets=NO_NAMED_ASSETS)[0] == "full"


def test_pure_move_of_a_metadata_yml_still_forces_full():
    """A metadata file's scope follows its directory: moving it re-targets
    the metadata, so the rendering of the new directory changes."""
    rows = [("R", "MyIA.AI.Notebooks/_metadata.yml",
             "old/MyIA.AI.Notebooks/_metadata.yml", "100")]
    assert qrs.decide(rows, ENTRIES, named_assets=NO_NAMED_ASSETS)[0] == "full"


def test_pure_move_of_a_config_named_asset_still_forces_full():
    """The config is what turns an asset into a rendering input."""
    rows = [("R", "assets/theme.css", "old/theme.css", "100")]
    named = frozenset({"theme.css"})
    assert qrs.decide(rows, ENTRIES, named_assets=named)[0] == "full"


def test_unknown_named_assets_keeps_the_conservative_full_render():
    """named_assets=None means the config scan could not be performed: the
    exemption is then disabled, never assumed."""
    rows = [("R", _DEMO_CSS, _DEMO_CSS_OLD, "100")]
    assert qrs.decide(rows, ENTRIES)[0] == "full"


def test_two_field_rows_never_benefit_from_the_move_exemption():
    """A caller that only knows (status, path) -- the --changed-from file --
    keeps the conservative behaviour."""
    rows = [("R", _DEMO_CSS)]
    assert qrs.decide(rows, ENTRIES, named_assets=NO_NAMED_ASSETS)[0] == "full"


def test_moved_documents_are_scoped_and_their_moved_asset_is_not_rendered():
    """End to end on the #28576 shape: the rendered documents that moved are
    rendered, the stylesheet that moved alongside them is not (it is not a
    document), and the scope is the seven documents of the measurement."""
    rows = [("M", "_quarto.yml"),
            ("R", "MyIA.AI.Notebooks/Search/Search-02c.ipynb",
             "old/MyIA.AI.Notebooks/Search/Search-02c.ipynb", "100"),
            ("R", _DEMO_CSS, _DEMO_CSS_OLD, "100"),
            ("R", "Corrections/04-creation-contenu/demo-1-web/css/other.css",
             "Corrections/corriges-ateliers-roo/ateliers-initiaux/04-creation-contenu/demo-1-web/css/other.css",
             "100")]
    mode, files, _ = qrs.decide(rows, ENTRIES, yml_render_list_only=True,
                                 named_assets=NO_NAMED_ASSETS)
    assert mode == "scoped"
    assert files == ["MyIA.AI.Notebooks/Search/Search-02c.ipynb"]


def test_config_named_assets_finds_the_real_theme():
    """The one git-driven test of this module: the scan reads the repo's own
    configs the way the script does in CI, and the repo's only project theme
    must be in it -- otherwise a moved theme would be taken for a static
    asset."""
    names = qrs.config_named_assets()
    assert names is not None
    assert "styles.css" in names
    assert "style.css" not in names  # the demo stylesheet is NOT a theme


def test_changed_files_deepens_a_shallow_checkout_and_retries(tmp_path, monkeypatch):
    """Real-git exception to the CPU-only rule (module docstring): the guarded
    failure is git plumbing -- a mock would test the mock. Positive control
    built from the #20220 incident shape: depth-1 clone, base far behind head,
    diff exits 128, deepen + retry recovers the rows."""
    import subprocess as sp

    src = tmp_path / "src"
    src.mkdir()
    gitcfg = ["-c", "user.email=t@example.com", "-c", "user.name=t"]

    def git(*args, cwd):
        sp.run(["git", *gitcfg, *args], cwd=cwd, check=True,
               capture_output=True, text=True)

    git("init", "-q", "-b", "main", cwd=src)
    for i in range(5):
        (src / ("f%d.txt" % i)).write_text(str(i), encoding="utf-8")
        git("add", "-A", cwd=src)
        git("commit", "-qm", ("c%d" % i), cwd=src)

    def rev(spec):
        return sp.run(["git", "rev-parse", spec], cwd=src, check=True,
                      capture_output=True, text=True).stdout.strip()

    base, head = rev("HEAD~4"), rev("HEAD")

    clone = tmp_path / "clone"
    # as_uri() forces the fetch-pack transport: a plain local-path clone
    # hardlinks the whole object store and silently ignores --depth, which
    # would defeat the premise this test builds.
    sp.run(["git", "clone", "-q", "--depth", "1", src.as_uri(), str(clone)],
           check=True, capture_output=True, text=True)

    # Guard the premise: at depth 1 the four intermediate commits are absent
    # and the three-dot diff really does exit 128 ("Could not read <sha>").
    with pytest.raises(sp.CalledProcessError):
        sp.run(["git", "diff", "--name-status", "--find-renames",
                "%s...%s" % (base, head)],
               cwd=clone, capture_output=True, text=True, check=True)

    monkeypatch.setattr(qrs, "REPO_ROOT", clone)
    rows = qrs.changed_files(base, head)
    assert ("A", "f4.txt") in rows
    assert ("A", "f0.txt") not in rows  # base side stays outside the diff


def test_changed_files_reports_gits_stderr_on_a_real_failure(tmp_path, monkeypatch):
    """A red that cannot say WHY is a defect of its own (#24506).

    On the measured failure the CI log showed only
    `returned non-zero exit status 128` -- git's `fatal:` line never reached
    it, so the job could not be diagnosed from its own output. The raised
    error must carry that line, and the deepen leg's own message with it.
    """
    import subprocess as sp

    src = tmp_path / "src"
    src.mkdir()
    gitcfg = ["-c", "user.email=t@example.com", "-c", "user.name=t"]

    def git(*args, cwd):
        sp.run(["git", *gitcfg, *args], cwd=cwd, check=True,
               capture_output=True, text=True)

    git("init", "-q", "-b", "main", cwd=src)
    (src / "f.txt").write_text("x", encoding="utf-8")
    git("add", "-A", cwd=src)
    git("commit", "-qm", "c0", cwd=src)
    git("remote", "add", "origin", src.as_uri(), cwd=src)
    head = sp.run(["git", "rev-parse", "HEAD"], cwd=src, check=True,
                  capture_output=True, text=True).stdout.strip()

    monkeypatch.setattr(qrs, "REPO_ROOT", src)

    # An absent base is a real, non-shallowness 128: the same shape the job hit.
    with pytest.raises(RuntimeError) as err:
        qrs.changed_files("0" * 40, head)

    msg = str(err.value)
    assert "exit 128" in msg, msg
    assert "--- git stderr ---" in msg, msg
    assert "fatal:" in msg, msg                      # git's own words, not a repr
    assert "--- git fetch --deepen=400 origin ---" in msg, msg
    # The original error stays reachable for anyone who needs the process args.
    assert isinstance(err.value.__cause__, sp.CalledProcessError)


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
               if qrs.classify_nav_href(h)[0] == "missing"]
    assert missing == []
