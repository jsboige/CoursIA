"""Dossier hors depot des J-lens ajustees localement (jamais commitees, #8236)."""

import os
from pathlib import Path


def jlens_fits_dir() -> Path:
    """``JLENS_FITS_DIR`` d'abord ; sinon, sous Windows, le chemin du poste
    d'origine ; sinon ``~/jlens_fits``.
    """
    valeur = os.environ.get("JLENS_FITS_DIR")
    if valeur:
        return Path(os.path.expanduser(valeur))
    if os.name == "nt":
        return Path("C:/dev/jlens_fits")
    return Path(os.path.expanduser("~")) / "jlens_fits"
