#!/usr/bin/env python3
"""Sortie UTF-8 des deux organes delta de la fast lane, sous une page cp1252.

Fond : mesure du 2026-12-03 sur le siege po-2028 (Windows, page cp1252). Deux
gardes delta de la fast lane ont rendu **rouge** sur la PR #30179 alors que
leur delta valait zero -- les payloads base et tete etaient byte-identiques.
Les organes imprimaient ``Δ`` (U+0394) et ``✓`` (U+2713) sur un stdout dont
l'encodage suivait ``locale.getpreferredencoding()`` : ``UnicodeEncodeError``,
sortie en exit 1, et la lane lisait un defaut de contenu qui n'existait pas.

Les deux temoins forcent la page cp1252 **dans l'enfant** (``PYTHONIOENCODING``
et ``PYTHONUTF8=0`` pour annuler un siege qui aurait active le mode UTF-8) :
le defaut mord donc sur toute plateforme, y compris la CI Linux.

Ces temoins vivent sous ``scripts/tests/`` et non dans
``scripts/notebook_tools/tests/`` : ce dossier est borne par un claim d'une
autre lane au moment de la livraison (``paths: scripts/notebook_tools/tests/**``).
Ils rejoindront leurs modules d'origine quand le claim sera leve -- la
protection, elle, est deja dans les organes.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parents[1] / "notebook_tools"

RESULTATS = "Results: 3 HIGH (leaks), 1 MEDIUM (duplicates), 0 errors\n"


def _env_cp1252() -> dict[str, str]:
    """Environnement d'un enfant dont la page locale est cp1252, par construction."""
    return dict(os.environ, PYTHONIOENCODING="cp1252", PYTHONUTF8="0")


def test_exercise_leak_delta_rend_son_verdict_sous_cp1252(tmp_path: Path):
    """Le glyphe du resume (U+0394) ne doit pas tuer le garde."""
    base = tmp_path / "base.txt"
    head = tmp_path / "head.txt"
    base.write_text(RESULTATS, encoding="utf-8")
    head.write_text(RESULTATS, encoding="utf-8")

    r = subprocess.run(
        [sys.executable, str(TOOLS_DIR / "exercise_leak_delta.py"), str(base), str(head)],
        capture_output=True, env=_env_cp1252())
    assert r.returncode == 0, r.stderr.decode("utf-8", "replace")
    # strict : la sortie doit etre de l'UTF-8, pas de la page locale
    assert "Δhigh=+0" in r.stdout.decode("utf-8")


def test_audit_pip_install_rend_son_verdict_sous_cp1252(tmp_path: Path):
    """Un aperçu de cellule portant U+2713 ne doit pas tuer le garde."""
    cellules = [
        {"cell_type": "code",
         "source": ["!pip install pandas  # ✓ installe\n"],
         "metadata": {}, "outputs": [], "execution_count": 1},
    ]
    carnet = tmp_path / "test.ipynb"
    carnet.write_text(
        json.dumps({"cells": cellules, "metadata": {},
                    "nbformat": 4, "nbformat_minor": 5}),
        encoding="utf-8")

    for extra in ([], ["--json"]):
        r = subprocess.run(
            [sys.executable, str(TOOLS_DIR / "audit_pip_install_cells.py"),
             "--scan", str(carnet), *extra],
            capture_output=True, env=_env_cp1252())
        assert r.returncode == 0, r.stderr.decode("utf-8", "replace")
        assert "✓" in r.stdout.decode("utf-8")
