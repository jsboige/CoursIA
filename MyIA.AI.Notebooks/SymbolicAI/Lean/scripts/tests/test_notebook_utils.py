"""Tests de notebook_utils.py : `format` ne touche que ce qu'il doit.

Run : python -m pytest scripts/tests/test_notebook_utils.py  (depuis Lean/)
"""

import json
import sys
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SCRIPTS_DIR))

import notebook_utils as nu  # noqa: E402


def _format(text):
    source = text.splitlines(keepends=True)
    return "".join(nu.MarkdownFormatter().format_source(source))


def test_well_formed_cell_is_unchanged():
    text = "## Titre\n\nUn paragraphe."
    assert _format(text) == text


def test_blank_line_is_added_after_a_heading():
    assert _format("## Titre\nTexte\n") == "## Titre\n\nTexte\n"


def test_code_block_content_is_untouched():
    block = "```python\n## commentaire\nx = 1\n\n\ny = 2\n```"
    assert _format(block) == block
    assert _format(f"Avant\n{block}\nApres") == f"Avant\n\n{block}\n\nApres"


def test_format_writes_nothing_when_nothing_to_fix(tmp_path, capsys):
    path = tmp_path / "carnet.ipynb"
    nb = {"cells": [{"cell_type": "markdown", "source": ["# Titre"], "metadata": {}}]}
    path.write_text(json.dumps(nb), encoding="utf-8")
    before = path.read_bytes()
    nu.cmd_format(str(path))
    assert path.read_bytes() == before
    assert "Total: 0 cells modified" in capsys.readouterr().out
