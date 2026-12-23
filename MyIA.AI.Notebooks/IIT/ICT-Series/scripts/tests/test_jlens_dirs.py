"""Dossier des J-lens locales : meme regle pour l'ajustement et la mesure."""

from __future__ import annotations

import os
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

SCRIPTS = Path(__file__).resolve().parent.parent
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import jlens_dirs  # noqa: E402


def _faux_os(nom: str, environ: dict[str, str]) -> SimpleNamespace:
    """Simule la plateforme sans toucher au ``os.name`` que lit ``pathlib``."""
    return SimpleNamespace(name=nom, environ=environ, path=os.path)


@pytest.mark.parametrize("nom", ["posix", "nt"])
def test_la_variable_d_environnement_prime(monkeypatch, nom):
    monkeypatch.setattr(jlens_dirs, "os", _faux_os(nom, {"JLENS_FITS_DIR": "/data/fits"}))
    assert jlens_dirs.jlens_fits_dir() == Path("/data/fits")


def test_windows_garde_le_chemin_d_origine(monkeypatch):
    monkeypatch.setattr(jlens_dirs, "os", _faux_os("nt", {}))
    assert jlens_dirs.jlens_fits_dir() == Path("C:/dev/jlens_fits")


def test_ailleurs_le_dossier_est_dans_le_compte(monkeypatch):
    monkeypatch.setattr(jlens_dirs, "os", _faux_os("posix", {}))
    dossier = jlens_dirs.jlens_fits_dir()
    assert dossier == Path(os.path.expanduser("~")) / "jlens_fits"
    assert dossier.is_absolute()


@pytest.mark.parametrize("script", ["fit_jlens_local.py", "extract_jlens_fidelity.py"])
def test_les_deux_scripts_passent_par_la_regle(script):
    # Lecture du source : fit_jlens_local importe torch en tete de fichier.
    source = (SCRIPTS / script).read_text(encoding="utf-8")
    assert "FITS_DIR = jlens_fits_dir()" in source
