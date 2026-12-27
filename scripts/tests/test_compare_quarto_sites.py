"""Tests for the full-versus-incremental Quarto site comparison tool."""
from __future__ import annotations

import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent / "ci"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from compare_quarto_sites import compare_sites, file_hashes


def write_file(site: Path, name: str, content: str) -> None:
    path = site / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def test_equal_site_files_have_matching_sha256_hashes(tmp_path: Path) -> None:
    full = tmp_path / "full"
    incremental = tmp_path / "incremental"
    write_file(full, "index.html", "<h1>Home</h1>")
    write_file(full, "search.json", "[]")
    write_file(incremental, "index.html", "<h1>Home</h1>")
    write_file(incremental, "search.json", "[]")

    report = compare_sites(full, incremental)

    assert report["matches"] is True
    assert report["full_files"] == report["incremental_files"] == 2
    assert report["full_pages"] == report["incremental_pages"] == 1
    assert report["full_sha256"] == report["incremental_sha256"]


def test_file_path_and_content_differences_are_reported(tmp_path: Path) -> None:
    full = tmp_path / "full"
    incremental = tmp_path / "incremental"
    write_file(full, "index.html", "<h1>Home</h1>")
    write_file(full, "old.html", "old")
    write_file(full, "search.json", "full index")
    write_file(incremental, "index.html", "<h1>Home</h1>")
    write_file(incremental, "new.html", "new")
    write_file(incremental, "search.json", "incremental index")

    report = compare_sites(full, incremental)

    assert report["matches"] is False
    assert report["missing_files"] == ["old.html"]
    assert report["extra_files"] == ["new.html"]
    assert report["different_files"] == ["search.json"]


def test_file_hashes_include_html_and_non_html_outputs(tmp_path: Path) -> None:
    site = tmp_path / "site"
    write_file(site, "index.html", "<h1>Home</h1>")
    write_file(site, "assets/site.css", "body { color: black; }")

    assert list(file_hashes(site)) == ["assets/site.css", "index.html"]
