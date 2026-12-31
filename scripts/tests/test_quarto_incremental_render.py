"""Fail-closed tests for the deployment-side Quarto render selector."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import quarto_incremental_render as qir


@pytest.mark.parametrize("path", sorted(qir.GLOBAL_SCOPE_PATHS))
def test_global_render_inputs_force_full(path: str) -> None:
    assert qir.force_full_for_rows([("M", path)]) is not None


def test_render_pipeline_script_forces_full() -> None:
    # A script the deploy job executes can transform every document (#31958).
    assert qir.force_full_for_rows(
        [("M", "scripts/ci/quarto_render_timing.py")]
    ) is not None
    assert qir.force_full_for_rows(
        [("M", "scripts/curriculum/generate_prereq_map.py")]
    ) is not None


def test_non_pipeline_ci_script_does_not_force_full() -> None:
    # CI tooling the deploy job never runs has no rendering effect (#31958).
    assert qir.force_full_for_rows([("M", "scripts/ci/generate_page.py")]) is None
    assert qir.force_full_for_rows([("M", "scripts/ci/cited_paths_diff.py")]) is None
    assert qir.force_full_for_rows(
        [("M", "scripts/notebook_tools/twin_pairs.d/example.yaml")]
    ) is None


def test_other_workflow_does_not_force_full() -> None:
    # Only the deploy workflow affects rendering; other workflows never write
    # _site nor preprocess documents (#31958).
    assert qir.force_full_for_rows(
        [("M", ".github/workflows/curriculum-ttl-freshness.yml")]
    ) is None


def test_deleted_page_becomes_a_removal_not_a_full_render() -> None:
    # #31958 point 2: the old output is removed from the cached site and
    # the delta stays scoped, instead of forcing a full render.
    filtered, removals, vanished, unsafe = qir.plan_removals([("D", "docs/old-guide.md")])
    assert filtered == []
    assert removals == ["docs/old-guide.html"]
    assert vanished == ["docs/old-guide.md"]
    assert unsafe is None


def test_renamed_page_becomes_removal_plus_new_document() -> None:
    filtered, removals, vanished, unsafe = qir.plan_removals(
        [("R", "docs/new-guide.md", "docs/old-guide.md", "100")]
    )
    assert filtered == [("M", "docs/new-guide.md")]
    assert removals == ["docs/old-guide.html"]
    assert vanished == ["docs/old-guide.md"]
    assert unsafe is None


def test_renamed_asset_becomes_removal_only() -> None:
    filtered, removals, vanished, unsafe = qir.plan_removals(
        [("R", "data/new.csv", "data/old.csv", "100")]
    )
    assert filtered == []
    assert removals == ["data/old.csv"]
    assert vanished == []
    assert unsafe is None


def test_deleted_source_helper_becomes_removal() -> None:
    # Helpers are published as resources under _site/<path>; deleting one
    # removes that resource instead of forcing a full render.
    filtered, removals, vanished, unsafe = qir.plan_removals(
        [("D", "MyIA.AI.Notebooks/Config/Settings.cs")]
    )
    assert filtered == []
    assert removals == ["MyIA.AI.Notebooks/Config/Settings.cs"]
    assert vanished == []
    assert unsafe is None


@pytest.mark.parametrize("row", [
    ("D", "_quarto.yml"),
    ("D", "styles.css"),
    ("D", "scripts/ci/quarto_render_scope.py"),
    ("D", ".quarto-ignore"),
    ("R", "docs/new-guide.md", "_quarto.yml", "100"),
    ("R", "scripts/ci/quarto_render_scope.py", "docs/old-guide.md", "100"),
])
def test_fail_closed_paths_stay_full_on_delete_or_rename(row: tuple[str, ...]) -> None:
    # #31958 point 3: project-wide inputs keep the full render, deletion
    # and rename included.
    filtered, removals, vanished, unsafe = qir.plan_removals([row])
    assert unsafe is not None
    assert filtered == removals == vanished == []


def test_quarto_link_postprocessor_can_run_over_cached_html() -> None:
    assert qir.force_full_for_rows([("M", "scripts/ci/quarto_site_link_targets.py")]) is None


def test_slide_only_delta_does_not_require_quarto_render() -> None:
    assert qir.force_full_for_rows([("M", "slides/01-intro/slides.md")]) is None


def test_document_delta_can_be_scoped() -> None:
    rows = [("M", "docs/guide.md")]
    assert qir.force_full_for_rows(rows) is None


def test_non_document_path_does_not_force_full() -> None:
    # quarto_sync_resources.py copies added/modified non-render files into
    # the cached site after a scoped render (#31958 reserve).
    assert qir.force_full_for_rows([("M", "data/new.csv")]) is None
    assert qir.force_full_for_rows([("A", "data/new.csv")]) is None


@pytest.mark.parametrize("path", [
    "MyIA.AI.Notebooks/Config/Settings.cs",
    "MyIA.AI.Notebooks/Probas/Infer/FactorGraphHelper.cs",
    "MyIA.AI.Notebooks/GenAI/Audio/helper.py",
    "MyIA.AI.Notebooks/Physics/Model.rs",
    "MyIA.AI.Notebooks/SymbolicAI/Proof.lean",
    "MyIA.AI.Notebooks/Config/pyproject.toml",
    ".gitignore",
    ".gitattributes",
    ".gitleaks.toml",
])
def test_source_helper_and_tooling_dotfile_does_not_force_full(path: str) -> None:
    # Execution is disabled and no rendered document inlines source files, so
    # these edits cannot change any page (#31958, 25-run measurement).
    assert qir.force_full_for_rows([("M", path)]) is None
    assert qir.force_full_for_rows([("A", path)]) is None


def test_quarto_ignore_stays_fail_closed() -> None:
    # Quarto honours .quarto-ignore: it must not join the safe dotfiles.
    assert qir.force_full_for_rows([("M", ".quarto-ignore")]) is not None


def test_deleted_source_helper_still_forces_full() -> None:
    # A deletion reaching force_full_for_rows is a programming error: D/R
    # rows are consumed by plan_removals first. The guard stays fail-closed
    # if one slips through.
    assert qir.force_full_for_rows([("D", "_quarto.yml")]) is not None


def test_asset_extensions_do_not_force_full() -> None:
    # Assets are copied into the cached site by quarto_sync_resources.py
    # after a scoped render (#31958 reserve); deletions stay fail-closed.
    assert qir.force_full_for_rows([("M", "MyIA.AI.Notebooks/X/figure.png")]) is None
    assert qir.force_full_for_rows([("A", "MyIA.AI.Notebooks/X/figure.png")]) is None
    assert qir.force_full_for_rows([("M", "MyIA.AI.Notebooks/X/data.csv")]) is None
    # Deletion of an asset: removal from the cached site, not a full render.
    _, removals, _, unsafe = qir.plan_removals([("D", "MyIA.AI.Notebooks/X/figure.png")])
    assert removals == ["MyIA.AI.Notebooks/X/figure.png"]
    assert unsafe is None


def test_choose_scope_falls_back_when_qrs_identifies_global_trigger(monkeypatch) -> None:
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "styles.css")])
    monkeypatch.setattr(qir.qrs, "config_named_assets", lambda: frozenset())
    mode, files, reason, removals = qir.choose_scope("base", "head", ["docs/guide.md"])
    assert mode == "full"
    assert files == []
    assert removals == []
    assert "deployment-wide" in reason


def test_empty_delta_without_cached_site_forces_full(tmp_path, monkeypatch) -> None:
    monkeypatch.setattr(qir, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "slides/deck.md")])
    monkeypatch.setattr(qir.qrs, "config_named_assets", lambda: frozenset())

    mode, files, reason, removals = qir.choose_scope("base", "head", ["docs/guide.qmd"])

    assert mode == "full"
    assert files == []
    assert removals == []
    assert "cached site" in reason


def _seed_site(tmp_path, monkeypatch, index_html: str, sources: list[str]) -> None:
    site = tmp_path / "_site"
    site.mkdir(exist_ok=True)
    (site / "index.html").write_text(index_html, encoding="utf-8")
    for source in sources:
        path = tmp_path / source
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("# seed\n", encoding="utf-8")
    monkeypatch.setattr(qir, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(qir.qrs, "config_named_assets", lambda: frozenset())


def test_changed_page_with_inbound_anchor_adds_linking_page(tmp_path, monkeypatch) -> None:
    # #31958 point 1: the unchanged page linking to an anchor of the
    # changed document joins the limited scope instead of forcing a full
    # render.
    _seed_site(
        tmp_path, monkeypatch,
        '<a href="docs/guide.html#installation">Guide</a>',
        ["index.qmd", "docs/guide.qmd"],
    )
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "docs/guide.qmd")])

    mode, files, reason, removals = qir.choose_scope(
        "base", "head", ["docs/guide.qmd", "index.qmd"]
    )

    assert mode == "scoped"
    assert files == ["docs/guide.qmd", "index.qmd"]
    assert removals == []
    assert "inbound-linking" in reason


def test_inbound_page_without_source_fails_closed(tmp_path, monkeypatch) -> None:
    # The limited render would be wrong here and must be seen: the linking
    # page has no source document on disk, so it cannot be re-rendered and
    # the scope falls back to a full render.
    _seed_site(
        tmp_path, monkeypatch,
        '<a href="docs/guide.html#installation">Guide</a>',
        ["docs/guide.qmd"],
    )
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "docs/guide.qmd")])

    mode, files, reason, removals = qir.choose_scope(
        "base", "head", ["docs/guide.qmd", "index.qmd"]
    )

    assert mode == "full"
    assert files == []
    assert removals == []
    assert "cannot be mapped" in reason


def test_deleted_document_is_scoped_with_removal(tmp_path, monkeypatch) -> None:
    _seed_site(tmp_path, monkeypatch, "<main>Home</main>", ["docs/old-guide.md"])
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("D", "docs/old-guide.md")])

    mode, files, reason, removals = qir.choose_scope("base", "head", ["docs/old-guide.md"])

    assert mode == "empty"
    assert files == []
    assert removals == ["docs/old-guide.html"]


def test_renamed_document_renders_new_and_removes_old(tmp_path, monkeypatch) -> None:
    _seed_site(tmp_path, monkeypatch, "<main>Home</main>", ["docs/new-guide.md"])
    monkeypatch.setattr(
        qir.qrs, "changed_files",
        lambda base, head: [("R", "docs/new-guide.md", "docs/old-guide.md", "100")],
    )

    mode, files, reason, removals = qir.choose_scope("base", "head", ["docs/new-guide.md"])

    assert mode == "scoped"
    assert files == ["docs/new-guide.md"]
    assert removals == ["docs/old-guide.html"]


def test_renamed_document_adds_pages_linking_to_old_path(tmp_path, monkeypatch) -> None:
    _seed_site(
        tmp_path, monkeypatch,
        '<a href="docs/old-guide.html#start">Guide</a>',
        ["index.qmd", "docs/new-guide.md"],
    )
    monkeypatch.setattr(
        qir.qrs, "changed_files",
        lambda base, head: [("R", "docs/new-guide.md", "docs/old-guide.md", "100")],
    )

    mode, files, reason, removals = qir.choose_scope(
        "base", "head", ["docs/new-guide.md", "index.qmd"]
    )

    assert mode == "scoped"
    assert files == ["docs/new-guide.md", "index.qmd"]
    assert removals == ["docs/old-guide.html"]


def test_quarto_yml_change_still_forces_full_via_choose_scope(monkeypatch) -> None:
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "_quarto.yml")])
    monkeypatch.setattr(qir.qrs, "config_named_assets", lambda: frozenset())

    mode, files, reason, removals = qir.choose_scope("base", "head", ["docs/guide.md"])

    assert mode == "full"
    assert files == []
    assert removals == []


def test_self_anchor_on_rerendered_page_does_not_force_full(tmp_path) -> None:
    site = tmp_path / "_site"
    page = site / "docs" / "guide.html"
    page.parent.mkdir(parents=True)
    (site / "index.html").write_text("<main>Home</main>", encoding="utf-8")
    page.write_text('<a href="#installation">Guide</a>', encoding="utf-8")

    assert not qir.has_inbound_anchor_references(site, ["docs/guide.qmd"])


def test_github_source_anchor_matches_changed_markdown(tmp_path) -> None:
    site = tmp_path / "_site"
    site.mkdir()
    (site / "index.html").write_text(
        '<a href="https://github.com/jsboige/CoursIA/blob/main/docs/guide.md#start">'
        "Guide</a>",
        encoding="utf-8",
    )

    assert qir.has_inbound_anchor_references(site, ["docs/guide.md"])


def test_cache_base_is_not_read_as_valid_when_missing(tmp_path, monkeypatch) -> None:
    missing = tmp_path / "absent.sha"
    monkeypatch.setattr(qir, "CACHE_BASE", missing)
    assert qir.cache_base() is None


def test_render_list_file_contains_one_source_per_line(tmp_path) -> None:
    output = tmp_path / "quarto" / "render-list.txt"
    qir.write_render_list(output, ["docs/guide.qmd", "MyIA.AI.Notebooks/example.ipynb"])
    assert output.read_text(encoding="utf-8") == (
        "docs/guide.qmd\nMyIA.AI.Notebooks/example.ipynb\n"
    )


def test_remove_list_file_contains_one_cached_path_per_line(tmp_path) -> None:
    output = tmp_path / "quarto" / "remove-list.txt"
    qir.write_remove_list(output, ["docs/old-guide.html", "data/old.csv"])
    assert output.read_text(encoding="utf-8") == "docs/old-guide.html\ndata/old.csv\n"
