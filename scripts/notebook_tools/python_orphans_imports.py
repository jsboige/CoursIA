"""Lecture des cellules de carnet et de leurs imports pour le graphe des modules Python."""

from __future__ import annotations

import ast
import io
import json
import tokenize
import warnings
from dataclasses import dataclass, field
from pathlib import Path


@dataclass
class _Import:
    """Un import lu dans une source.

    `niveau` : 0 pour un import absolu, >0 pour un import relatif
    (`from . import x` : niveau 1). `module` : le module vise (None pour
    `from . import x`). `noms` : les symboles demandes -- pour
    `from paquet import sous_module`, le sous-module est un import a part
    entiere.
    """

    niveau: int = 0
    module: str | None = None
    noms: list[str] = field(default_factory=list)


def _sources_du_carnet(chemin_absolu: Path) -> list[tuple[str, bool]] | None:
    """Source brute et autorisation du préambule IPython pour chaque cellule de code.

    La langue déclarée par la cellule prime sur celle du carnet. Sans indication
    de langue, la paire explicite constitue le seul indice IPython. Les chargeurs
    de chemins continuent d’examiner le texte brut, quel que soit le langage.
    """
    try:
        donnees = json.loads(
            chemin_absolu.read_text(encoding="utf-8", errors="replace")
        )
    except (OSError, ValueError):
        return None
    meta = donnees.get("metadata") or {}
    noyau = meta.get("kernelspec") or {}
    langue = (noyau.get("language") or (meta.get("language_info") or {}).get("name")
              or noyau.get("name") or "python")
    sources = []
    for cellule in donnees.get("cells", []):
        if not isinstance(cellule, dict) or cellule.get("cell_type") != "code":
            continue
        src = cellule.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        if isinstance(src, str):
            config = cellule.get("metadata") or {}
            kernel = ((config.get("polyglot_notebook") or {}).get("kernelName")
                      or (config.get("dotnet_interactive") or {}).get("language")
                      or config.get("language") or langue)
            sources.append((src, str(kernel).lower().startswith("python")))
    return sources


def _arbre_python(source: str) -> ast.Module:
    """Lit l’AST sans afficher les avertissements d’échappement des carnets."""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return ast.parse(source)


def _selecteur_de_noyau(source: str) -> bool:
    """Distingue une directive #! en tête de ligne d'un exemple dans une chaîne."""
    if "#!" not in source:
        return False
    try:
        for jeton in tokenize.generate_tokens(io.StringIO(source).readline):
            if (jeton.type == tokenize.COMMENT and jeton.string.startswith("#!")
                    and not jeton.line[:jeton.start[1]].strip()):
                return True
    except (IndentationError, tokenize.TokenError):
        return True
    return False


def _imports_de_sources(sources: list[str], *, cellule_python: bool = True) -> list[_Import]:
    """Lit les imports Python après un préambule IPython reconnu.

    Uniquement %matplotlib inline ou la paire %load_ext autoreload et
    %autoreload 2 en tête, en ignorant les lignes blanches et les commentaires.
    """
    imports: list[_Import] = []
    for src in sources:
        lignes = src.splitlines(keepends=True)
        actives = (i for i, ligne in enumerate(lignes)
                   if ligne.strip() and not ligne.lstrip().startswith("#"))
        debut = next(actives, None)
        if debut is not None:
            directive = lignes[debut].strip()
            if directive == "%matplotlib inline":
                lignes[debut] = "\n"
            elif (cellule_python and directive == "%load_ext autoreload"
                  and not _selecteur_de_noyau(src)):
                suite = next(actives, None)
                if suite is not None and lignes[suite].strip() == "%autoreload 2":
                    lignes[debut] = lignes[suite] = "\n"
        try:
            arbre = _arbre_python("".join(lignes))
        except (SyntaxError, ValueError):
            continue
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    imports.append(_Import(0, alias.name, []))
            elif isinstance(noeud, ast.ImportFrom):
                imports.append(
                    _Import(noeud.level or 0, noeud.module,
                            [a.name for a in noeud.names])
                )
    return imports
