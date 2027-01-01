#!/usr/bin/env python3
"""Tests for scripts/ci/generate_llms_txt.py (issue #35875).

Two layers:
- hermetic fixtures: a tiny fake repository in tmp_path exercises the
  extraction, the link checks and the digit guard, including the error paths;
- the real repository: the four sources must still produce a digit-free
  llms.txt whose links point at existing sources (contract of #35875).
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

import pytest

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
for entry in (SCRIPTS_DIR, SCRIPTS_DIR / "ci"):
    if str(entry) not in sys.path:
        sys.path.insert(0, str(entry))

import generate_llms_txt as glt  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]

QUARTO_YML = """project:
  type: site
  output-dir: _site
  render:
    - "index.qmd"
    - "docs/parcours.qmd"
    - "COURSE_CATALOG.generated.md"
site:
  title: "Fake"
  site-url: https://example.org/Fake
  repo-url: https://github.com/someone/Fake
"""

AGENTS_MD = """# AGENTS

## Ce que ce dépôt est

Fake est un dépôt de test :
notebooks et preuves.

## Autre section

Ne doit pas entrer dans llms.txt.
"""

PARCOURS_MD = """# Parcours

## Commencer par un objectif

Vous pouvez copier cette amorce :

> Je souhaite apprendre [objectif].
> Guide : https://github.com/someone/Fake/blob/main/PARCOURS.md

## Autre section

Rien ici non plus.
"""


def _make_repo(tmp_path: Path, **overrides: str) -> Path:
    files = {
        "_quarto.yml": QUARTO_YML,
        "AGENTS.md": AGENTS_MD,
        "PARCOURS.md": PARCOURS_MD,
        "docs/parcours.qmd": "# Parcours rendu\n",
        "COURSE_CATALOG.generated.md": "# Catalogue\n",
    }
    files.update(overrides)
    for name, content in files.items():
        if content is None:
            continue
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8", newline="\n")
    return tmp_path


def test_extracts_description_lead_and_amorce(tmp_path: Path) -> None:
    text = glt.build_llms_txt(_make_repo(tmp_path))
    assert text.startswith("# CoursIA\n\n")
    assert "> Fake est un dépôt de test : notebooks et preuves." in text
    assert "Vous pouvez copier cette amorce :" in text
    assert ("> Je souhaite apprendre [objectif]. "
            "Guide : https://github.com/someone/Fake/blob/main/PARCOURS.md") in text
    assert "Ne doit pas entrer" not in text
    assert "Rien ici non plus" not in text


def test_links_are_derived_from_config_and_sources(tmp_path: Path) -> None:
    text = glt.build_llms_txt(_make_repo(tmp_path))
    assert "](https://example.org/Fake/PARCOURS.md)" in text
    assert ("](https://github.com/someone/Fake/blob/main/PARCOURS.md"
            "#commencer-par-un-objectif)") in text
    assert "](https://example.org/Fake/docs/parcours.html)" in text
    assert "](https://example.org/Fake/COURSE_CATALOG.generated.html)" in text


def test_generated_text_has_no_digit(tmp_path: Path) -> None:
    text = glt.build_llms_txt(_make_repo(tmp_path))
    assert not re.search(r"\d", text)


def test_output_is_idempotent(tmp_path: Path) -> None:
    repo = _make_repo(tmp_path)
    assert glt.build_llms_txt(repo) == glt.build_llms_txt(repo)


def test_rendered_doc_missing_from_render_list_is_refused(tmp_path: Path) -> None:
    yml = QUARTO_YML.replace('    - "docs/parcours.qmd"\n', "")
    with pytest.raises(glt.SourceError, match="liste de rendu"):
        glt.build_llms_txt(_make_repo(tmp_path, **{"_quarto.yml": yml}))


def test_raw_doc_present_in_render_list_is_refused(tmp_path: Path) -> None:
    yml = QUARTO_YML.replace('    - "docs/parcours.qmd"\n',
                             '    - "docs/parcours.qmd"\n    - "PARCOURS.md"\n')
    with pytest.raises(glt.SourceError, match="fichier brut"):
        glt.build_llms_txt(_make_repo(tmp_path, **{"_quarto.yml": yml}))


def test_missing_source_is_refused(tmp_path: Path) -> None:
    with pytest.raises(glt.SourceError, match="source absente"):
        glt.build_llms_txt(_make_repo(tmp_path, **{"COURSE_CATALOG.generated.md": None}))


def test_missing_heading_is_refused(tmp_path: Path) -> None:
    broken = PARCOURS_MD.replace("## Commencer par un objectif", "## Autre titre")
    with pytest.raises(glt.SourceError, match="introuvable"):
        glt.build_llms_txt(_make_repo(tmp_path, **{"PARCOURS.md": broken}))


def test_missing_amorce_blockquote_is_refused(tmp_path: Path) -> None:
    broken = PARCOURS_MD.replace("> Je souhaite apprendre [objectif].\n", "") \
                        .replace("> Guide : https://github.com/someone/Fake/blob/main/PARCOURS.md\n", "")
    with pytest.raises(glt.SourceError, match="amorce"):
        glt.build_llms_txt(_make_repo(tmp_path, **{"PARCOURS.md": broken}))


def test_missing_config_key_is_refused(tmp_path: Path) -> None:
    yml = QUARTO_YML.replace("  site-url: https://example.org/Fake\n", "")
    with pytest.raises(glt.SourceError, match="site-url"):
        glt.build_llms_txt(_make_repo(tmp_path, **{"_quarto.yml": yml}))


def test_digit_in_source_refuses_to_write(tmp_path: Path) -> None:
    agents = AGENTS_MD.replace("Fake est un dépôt de test :",
                               "Fake est un dépôt de test, 42 fichiers :")
    with pytest.raises(glt.SourceError, match="aucun nombre"):
        glt.build_llms_txt(_make_repo(tmp_path, **{"AGENTS.md": agents}))


def test_render_entries_handle_glob_and_stop_at_next_key() -> None:
    yml = (
        "project:\n"
        "  type: site\n"
        "  render:\n"
        "    - \"index.qmd\"\n"
        "    - \"*.qmd\"\n"
        "site:\n"
        "  render:\n"
        "    - \"not-project.md\"\n"
    )
    entries = glt._render_entries(yml)
    assert entries == {"index.qmd", "*.qmd"}
    assert glt._in_render_list("index.qmd", entries)
    assert glt._in_render_list("docs/parcours.qmd", entries)
    assert not glt._in_render_list("PARCOURS.md", entries)


def test_github_slug() -> None:
    assert glt._github_slug("Commencer par un objectif") == "commencer-par-un-objectif"


def test_cli_writes_lf_file_and_check(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    repo = _make_repo(tmp_path / "repo")
    out = tmp_path / "site" / "llms.txt"

    assert glt.main(["--repo-root", str(repo), "--out", str(out)]) == 0
    raw = out.read_bytes()
    assert b"\r" not in raw
    assert raw.endswith(b"\n")
    assert out.read_text(encoding="utf-8") == glt.build_llms_txt(repo)
    assert "[llms-txt] écrit" in capsys.readouterr().out

    assert glt.main(["--repo-root", str(repo), "--out", str(out), "--check"]) == 0
    out.write_text("stale\n", encoding="utf-8")
    assert glt.main(["--repo-root", str(repo), "--out", str(out), "--check"]) == 1
    out.unlink()
    assert glt.main(["--repo-root", str(repo), "--out", str(out), "--check"]) == 1


def test_cli_default_out_is_site_llms_txt(tmp_path: Path) -> None:
    repo = _make_repo(tmp_path)
    assert glt.main(["--repo-root", str(repo)]) == 0
    assert (repo / "_site" / "llms.txt").is_file()


def test_url_regex_finds_every_link_of_the_generated_text(tmp_path: Path) -> None:
    text = glt.build_llms_txt(_make_repo(tmp_path))
    urls = glt.URL_RE.findall(text)
    assert "https://example.org/Fake/PARCOURS.md" in urls
    assert "https://example.org/Fake/docs/parcours.html" in urls
    assert "https://example.org/Fake/COURSE_CATALOG.generated.html" in urls
    assert "https://github.com/someone/Fake/blob/main/PARCOURS.md" in urls
    # markdown link targets do not keep the closing parenthesis
    assert all(not url.endswith(")") for url in urls)


def test_real_repository_contract() -> None:
    text = glt.build_llms_txt(REPO_ROOT)
    assert not re.search(r"\d", text), "criterion 2 of #35875: no number copied"
    assert text.startswith("# CoursIA\n")
    for needed in (
        "/PARCOURS.md",
        "/docs/parcours.html",
        "/COURSE_CATALOG.generated.html",
        "/blob/main/PARCOURS.md#commencer-par-un-objectif",
    ):
        assert needed in text, needed
    urls = glt.URL_RE.findall(text)
    assert len(urls) == len(set(urls))
    assert len(urls) >= 4
    # every link source exists in the repository
    for source in ("AGENTS.md", "PARCOURS.md", "docs/parcours.qmd",
                   "COURSE_CATALOG.generated.md"):
        assert (REPO_ROOT / source).is_file(), source
