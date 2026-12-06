"""Tests du rendu nbconvert lab, sans exécution de noyau."""

import json
import importlib.util
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "notebook_tools"))
from render_oversized_nbconvert import _html_stats, render_one

SCRIPT = Path(__file__).resolve().parents[1] / "notebook_tools" / "render_oversized_nbconvert.py"
HAS_NBCONVERT = importlib.util.find_spec("nbconvert") is not None
requires_nbconvert = pytest.mark.skipif(not HAS_NBCONVERT, reason="nbconvert indisponible dans cet env")
PNG = "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mP8/x8AAwMCAO+/l3sAAAAASUVORK5CYII="
KERNEL = {
    "kernelspec": {
        "display_name": "Python 3",
        "language": "python",
        "name": "python3",
    }
}

MINI_NB = {
    "cells": [
        {
            "cell_type": "code",
            "execution_count": 1,
            "metadata": {},
            "outputs": [
                {"output_type": "stream", "name": "stdout", "text": "0.42\n"}
            ],
            # If nbconvert starts a kernel, this test fails; normal export must
            # preserve and render the already committed stream output.
            "source": ['raise RuntimeError("must not execute")\n'],
        }
    ],
    "metadata": KERNEL,
    "nbformat": 4,
    "nbformat_minor": 5,
}

PLAIN_NB = {
    "cells": [
        {"cell_type": "markdown", "metadata": {}, "source": ["Juste du Markdown."]}
    ],
    "metadata": KERNEL,
    "nbformat": 4,
    "nbformat_minor": 5,
}

IMAGE_NB = {
    "cells": [
        {
            "cell_type": "code",
            "execution_count": 1,
            "metadata": {},
            "outputs": [
                {"output_type": "display_data", "data": {"image/png": PNG}, "metadata": {}}
            ],
            "source": ["image déjà produite"],
        }
    ],
    "metadata": KERNEL,
    "nbformat": 4,
    "nbformat_minor": 5,
}

MARKDOWN_IMAGE_NB = {
    "cells": [
        {
            "cell_type": "markdown",
            "metadata": {},
            "source": [f'<img src="data:image/png;base64,{PNG}" alt="pixel">'],
        }
    ],
    "metadata": KERNEL,
    "nbformat": 4,
    "nbformat_minor": 5,
}

MARKDOWN_FAKE_CODE_NB = {
    "cells": [
        {
            "cell_type": "markdown",
            "metadata": {},
            "source": [
                '<div class="jp-CodeCell"><div class="jp-Cell-inputWrapper">'
                '<div class="jp-InputArea jp-Cell-inputArea">faux code</div></div></div>'
            ],
        }
    ],
    "metadata": KERNEL,
    "nbformat": 4,
    "nbformat_minor": 5,
}


def _write_nb(path: Path, notebook: dict = MINI_NB) -> bytes:
    path.parent.mkdir(parents=True, exist_ok=True)
    content = json.dumps(notebook).encode("utf-8")
    path.write_bytes(content)
    return content


def _cli(cwd: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args],
        cwd=cwd,
        text=True,
        capture_output=True,
        check=False,
    )


def test_html_stats_compte_le_dom_des_cellules_et_pas_le_css(tmp_path: Path) -> None:
    html = """<!DOCTYPE html><html><head>
    <style>.jp-InputArea { background: url(data:image/png;base64,CSS); }
    .jp-OutputArea { color: red; }</style></head><body>
    <main>
    <div class="jp-MarkdownCell jp-Cell jp-Notebook-cell">
      <div class="jp-InputArea jp-Cell-inputArea"><div class="jp-InputPrompt jp-InputArea-prompt"></div></div>
      <div class="jp-MarkdownOutput"><img src="data:image/png;base64,MD"></div>
      <div class="jp-MarkdownOutput"><div class="jp-CodeCell"><div class="jp-Cell-inputWrapper">
        <div class="jp-InputArea"></div></div></div></div>
    </div>
    <div class="jp-CodeCell jp-Cell jp-Notebook-cell">
      <div class="jp-Cell-inputWrapper"><div class="jp-InputArea jp-Cell-inputArea"><div class="jp-CodeMirrorEditor jp-InputArea-editor"></div></div></div>
      <div class="jp-Cell-outputWrapper"><div class="jp-OutputArea jp-Cell-outputArea"><div class="jp-RenderedImage jp-OutputArea-output">
        <img src="data:image/png;base64,OUT">
      </div><div class="jp-RenderedHTMLCommon"><div class="jp-InputArea jp-Cell-inputArea"></div><div class="jp-OutputArea jp-Cell-outputArea"></div></div></div></div>
    </div>
    </main>
    <img src="data:image/png;base64,OUTSIDE">
    </body></html>"""
    html_path = tmp_path / "nb.html"
    html_path.write_text(html, encoding="utf-8")
    stats = _html_stats(html_path)
    assert stats["doctype"] == 1
    assert stats["input_areas"] == 1  # markdown wrapper is not a code input
    assert stats["output_areas"] == 1
    assert stats["images"] == 2  # Markdown + code output, not CSS or template
    assert stats["bytes"] > 0


def test_html_stats_ignores_image_outside_a_cell(tmp_path: Path) -> None:
    html = tmp_path / "template.html"
    html.write_text('<!DOCTYPE html><img src="data:image/png;base64,ICON">', encoding="utf-8")
    assert _html_stats(html)["images"] == 0


@requires_nbconvert
def test_render_one_stream_ok_without_executing_and_read_only(tmp_path: Path) -> None:
    nb = tmp_path / "mini.ipynb"
    before = _write_nb(nb)
    out = tmp_path / "out"
    result = render_one(nb, out)
    assert result["status"] == "RENDER_OK", result
    assert result["code_areas"] == 1
    assert result["output_areas"] == 1
    assert result["images"] == 0
    assert (out / "mini.html").is_file()
    assert nb.read_bytes() == before


@requires_nbconvert
def test_render_image_output_counts_embedded_image(tmp_path: Path) -> None:
    nb = tmp_path / "image.ipynb"
    before = _write_nb(nb, IMAGE_NB)
    result = render_one(nb, tmp_path / "out")
    assert result["status"] == "RENDER_OK", result
    assert result["code_areas"] == 1
    assert result["output_areas"] == 1
    assert result["images"] == 1
    assert nb.read_bytes() == before


@requires_nbconvert
def test_render_markdown_image_counts_as_cell_image(tmp_path: Path) -> None:
    nb = tmp_path / "markdown-image.ipynb"
    before = _write_nb(nb, MARKDOWN_IMAGE_NB)
    result = render_one(nb, tmp_path / "out")
    assert result["status"] == "FAIL", result  # no code area for --check workloads
    assert result["code_areas"] == 0
    assert result["output_areas"] == 0
    assert result["images"] == 1
    assert nb.read_bytes() == before


@requires_nbconvert
def test_markdown_html_cannot_masquerade_as_code_cell(tmp_path: Path) -> None:
    nb = tmp_path / "fake-code.ipynb"
    before = _write_nb(nb, MARKDOWN_FAKE_CODE_NB)
    result = render_one(nb, tmp_path / "out")
    assert result["status"] == "FAIL", result
    assert result["code_areas"] == 0
    assert "aucune zone d'entrée de code" in str(result.get("reason", ""))
    assert nb.read_bytes() == before


@requires_nbconvert
def test_cli_check_describes_markdown_only_failure_without_keyerror(tmp_path: Path) -> None:
    nb = tmp_path / "plain.ipynb"
    before = _write_nb(nb, PLAIN_NB)
    result = _cli(tmp_path, "--check", "--outdir", "rendered", str(nb))
    assert result.returncode == 1
    assert "FAIL" in result.stdout
    assert "aucune zone d'entrée de code" in result.stdout
    assert "KeyError" not in result.stdout + result.stderr
    assert (tmp_path / "rendered" / "plain.html").is_file()
    assert nb.read_bytes() == before


@pytest.mark.parametrize("absolute", [False, True], ids=["relative_outdir", "absolute_outdir"])
@requires_nbconvert
def test_cli_outdir_resolves_relative_and_absolute_paths(tmp_path: Path, absolute: bool) -> None:
    nb = tmp_path / "a" / "same.ipynb"
    before = _write_nb(nb)
    outdir = (tmp_path / "result").resolve() if absolute else Path("result")
    result = _cli(tmp_path, "--check", "--outdir", str(outdir), "a/same.ipynb")
    expected = tmp_path / "result" / "same.html"
    assert result.returncode == 0, result.stdout + result.stderr
    assert expected.is_file()
    assert not (tmp_path / "a" / "result" / "same.html").exists()
    assert nb.read_bytes() == before


@requires_nbconvert
def test_cli_defaults_to_notebook_directory(tmp_path: Path) -> None:
    nb = tmp_path / "a" / "local.ipynb"
    before = _write_nb(nb)
    result = _cli(tmp_path, "--check", "a/local.ipynb")
    assert result.returncode == 0, result.stdout + result.stderr
    assert (tmp_path / "a" / "local.html").is_file()
    assert not (tmp_path / "local.html").exists()
    assert nb.read_bytes() == before


def test_cli_refuses_same_output_name_before_writing(tmp_path: Path) -> None:
    a = tmp_path / "a" / "same.ipynb"
    b = tmp_path / "b" / "same.ipynb"
    before_a = _write_nb(a)
    before_b = _write_nb(b, IMAGE_NB)
    outdir = tmp_path / "shared"
    result = _cli(tmp_path, "--outdir", str(outdir), "a/same.ipynb", "b/same.ipynb")
    assert result.returncode == 2
    assert "collision de sortie" in result.stderr
    assert "a/same.ipynb" in result.stderr and "b/same.ipynb" in result.stderr
    assert not outdir.exists()  # preflight happened before any render/write
    assert a.read_bytes() == before_a
    assert b.read_bytes() == before_b


def test_cli_refuses_output_symlink_to_another_input_before_writing(tmp_path: Path) -> None:
    a = tmp_path / "a.ipynb"
    b = tmp_path / "b.ipynb"
    before_a = _write_nb(a)
    before_b = _write_nb(b, IMAGE_NB)
    outdir = tmp_path / "out"
    outdir.mkdir()
    (outdir / "a.html").symlink_to(b)

    result = _cli(tmp_path, "--outdir", "out", "a.ipynb", "b.ipynb")
    assert result.returncode == 2
    assert "symbolique" in result.stderr or "notebook source" in result.stderr
    assert b.read_bytes() == before_b
    assert a.read_bytes() == before_a
    assert (outdir / "a.html").is_symlink()
    assert not (outdir / "b.html").exists()


def test_cli_refuses_existing_output_hardlinks_before_writing(tmp_path: Path) -> None:
    a = tmp_path / "a.ipynb"
    b = tmp_path / "b.ipynb"
    before_a = _write_nb(a)
    before_b = _write_nb(b, IMAGE_NB)
    outdir = tmp_path / "out"
    outdir.mkdir()
    first = outdir / "a.html"
    second = outdir / "b.html"
    first.write_text("existing output", encoding="utf-8")
    try:
        second.hardlink_to(first)
    except OSError as exc:
        pytest.skip(f"hardlink indisponible: {exc}")

    result = _cli(tmp_path, "--outdir", "out", "a.ipynb", "b.ipynb")
    assert result.returncode == 2
    assert "même fichier" in result.stderr
    assert first.read_text(encoding="utf-8") == "existing output"
    assert second.read_text(encoding="utf-8") == "existing output"
    assert a.read_bytes() == before_a
    assert b.read_bytes() == before_b


@requires_nbconvert
def test_cli_escapes_glob_metacharacters_in_input_path(tmp_path: Path) -> None:
    nb = tmp_path / "demo[1].ipynb"
    before = _write_nb(nb)
    outdir = tmp_path / "out"
    result = _cli(tmp_path, "--check", "--outdir", str(outdir), str(nb))
    assert result.returncode == 0, result.stdout + result.stderr
    assert (outdir / "demo[1].html").is_file()
    assert nb.read_bytes() == before


@requires_nbconvert
def test_cli_handles_notebook_name_with_html_suffix(tmp_path: Path) -> None:
    nb = tmp_path / "extra.html.ipynb"
    before = _write_nb(nb)
    outdir = tmp_path / "out"
    result = _cli(tmp_path, "--check", "--outdir", str(outdir), str(nb))
    assert result.returncode == 0, result.stdout + result.stderr
    assert (outdir / "extra.html.html").is_file()
    assert nb.read_bytes() == before


@requires_nbconvert
def test_cli_symlink_aliases_keep_distinct_output_names(tmp_path: Path) -> None:
    source_a = tmp_path / "a" / "same.ipynb"
    source_b = tmp_path / "b" / "same.ipynb"
    before_a = _write_nb(source_a)
    before_b = _write_nb(source_b, IMAGE_NB)
    alias_a = tmp_path / "alias-a.ipynb"
    alias_b = tmp_path / "alias-b.ipynb"
    try:
        alias_a.symlink_to(source_a)
        alias_b.symlink_to(source_b)
    except OSError as exc:
        pytest.skip(f"symlink indisponible: {exc}")
    outdir = tmp_path / "aliases"
    result = _cli(tmp_path, "--check", "--outdir", str(outdir), str(alias_a), str(alias_b))
    assert result.returncode == 0, result.stdout + result.stderr
    assert (outdir / "alias-a.html").is_file()
    assert (outdir / "alias-b.html").is_file()
    assert source_a.read_bytes() == before_a
    assert source_b.read_bytes() == before_b


@requires_nbconvert
def test_render_refuses_destination_symlink_to_source(tmp_path: Path) -> None:
    nb = tmp_path / "source.ipynb"
    before = _write_nb(nb)
    output = tmp_path / "source.html"
    output.symlink_to(nb)
    result = render_one(nb, tmp_path)
    assert result["status"] == "FAIL"
    assert "alias du notebook source" in str(result.get("reason", ""))
    assert nb.read_bytes() == before


@requires_nbconvert
def test_render_one_fail_non_notebook(tmp_path: Path) -> None:
    bogus = tmp_path / "not_a_notebook.txt"
    bogus.write_text("# juste du texte", encoding="utf-8")
    result = render_one(bogus, tmp_path / "out")
    assert result["status"] == "FAIL"
    assert "notebook absent" in str(result.get("reason", "")) or "NotJSONError" in str(result.get("reason", ""))
