#!/usr/bin/env python3
"""Predicat de perimetre des README de projet QuantConnect (issue #3973).

Un dossier de projet QuantConnect porte le plus souvent la paire
`quantbook.ipynb` + `research.ipynb` : deux roles, pas une progression
numerotee. Ces dossiers ne sont pas des series et n'ont pas de « Parcours
principal » a mettre en forme. Le predicat est volontairement etroit -- deux
prefixes seulement -- pour que la frontiere entre README de serie et README
de projet soit tenue par le code, pas par une liste maintenue a la main.

Il est partage : `check_readme_project_form.py` mesure les README de projet,
`check_readme_series_form.py` exclut leurs dossiers de son recensement, de
son delta et de son entree `--paths`.
"""
from __future__ import annotations

PROJECT_ROOTS = (
    "MyIA.AI.Notebooks/QuantConnect/projects",
    "MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/examples",
)


def _normalize(path: str) -> str:
    text = str(path).replace("\\", "/").strip()
    while text.startswith("./"):
        text = text[2:]
    return text.rstrip("/")


def _under_project_root(path: str) -> tuple[str, ...] | None:
    """Segments sous un prefixe de projet, ou None hors perimetre."""
    normalized = _normalize(path)
    for root in PROJECT_ROOTS:
        prefix = root + "/"
        if normalized.startswith(prefix):
            rest = normalized[len(prefix):]
            if rest:
                return tuple(segment for segment in rest.split("/") if segment)
    return None


def is_project_readme(path: str) -> bool:
    """Vrai pour `<prefixe>/<dossier>/README.md` et plus profond.

    `MyIA.AI.Notebooks/QuantConnect/projects/README.md` est l'index des
    projets, pas un README de projet : aucun segment `<dossier>` ne se place
    entre le prefixe et le fichier. Les traductions (`README.en.md`, ...) ne
    sont pas des README de projet.
    """
    parts = _under_project_root(path)
    if not parts:
        return False
    return len(parts) >= 2 and parts[-1] == "README.md"


def is_project_folder(folder: str) -> bool:
    """Vrai pour un dossier sous l'un des deux prefixes de projet.

    Le prefixe lui-meme (`.../projects`, `.../examples`) n'est pas un dossier
    de projet : il indexe les dossiers.
    """
    return bool(_under_project_root(folder))
