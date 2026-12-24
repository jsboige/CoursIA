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


def test_deleted_page_forces_full_even_when_old_output_might_remain() -> None:
    assert qir.force_full_for_rows([("D", "docs/old-guide.md")])


def test_renamed_page_forces_full_to_remove_old_output() -> None:
    assert qir.force_full_for_rows([("R100", "docs/new-guide.md", "docs/old-guide.md", "100")])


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
    # Deletions stay fail-closed, whatever the extension.
    assert qir.force_full_for_rows([("D", "MyIA.AI.Notebooks/Config/Settings.cs")]) is not None


def test_asset_extensions_do_not_force_full() -> None:
    # Assets are copied into the cached site by quarto_sync_resources.py
    # after a scoped render (#31958 reserve); deletions stay fail-closed.
    assert qir.force_full_for_rows([("M", "MyIA.AI.Notebooks/X/figure.png")]) is None
    assert qir.force_full_for_rows([("A", "MyIA.AI.Notebooks/X/figure.png")]) is None
    assert qir.force_full_for_rows([("M", "MyIA.AI.Notebooks/X/data.csv")]) is None
    assert qir.force_full_for_rows([("D", "MyIA.AI.Notebooks/X/figure.png")]) is not None


def test_choose_scope_falls_back_when_qrs_identifies_global_trigger(monkeypatch) -> None:
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "styles.css")])
    monkeypatch.setattr(qir.qrs, "config_named_assets", lambda: frozenset())
    mode, files, reason = qir.choose_scope("base", "head", ["docs/guide.md"])
    assert mode == "full"
    assert files == []
    assert "deployment-wide" in reason


def test_empty_delta_without_cached_site_forces_full(tmp_path, monkeypatch) -> None:
    monkeypatch.setattr(qir, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "slides/deck.md")])
    monkeypatch.setattr(qir.qrs, "config_named_assets", lambda: frozenset())

    mode, files, reason = qir.choose_scope("base", "head", ["docs/guide.qmd"])

    assert mode == "full"
    assert files == []
    assert "cached site" in reason


def test_changed_page_with_inbound_anchor_forces_full(tmp_path, monkeypatch) -> None:
    site = tmp_path / "_site"
    site.mkdir()
    (site / "index.html").write_text(
        '<a href="docs/guide.html#installation">Guide</a>', encoding="utf-8"
    )
    monkeypatch.setattr(qir, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(qir.qrs, "changed_files", lambda base, head: [("M", "docs/guide.qmd")])
    monkeypatch.setattr(qir.qrs, "config_named_assets", lambda: frozenset())

    mode, files, reason = qir.choose_scope("base", "head", ["docs/guide.qmd"])

    assert mode == "full"
    assert files == []
    assert "anchor" in reason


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
