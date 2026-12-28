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


def _lie_nom(noeud: ast.AST, nom: str) -> bool:
    """Détecte les formes usuelles de liaison d'un nom dans un sous-arbre."""
    for element in ast.walk(noeud):
        if isinstance(element, ast.Name) and element.id == nom and isinstance(
            element.ctx, (ast.Store, ast.Del)
        ):
            return True
        if isinstance(element, ast.arg) and element.arg == nom:
            return True
        if isinstance(element, ast.alias) and (
            element.asname or element.name.split(".")[0]
        ) == nom:
            return True
        if (isinstance(element, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
                and element.name == nom):
            return True
        if isinstance(element, ast.ExceptHandler) and element.name == nom:
            return True
    return False


def _imports_table_dynamique(arbre: ast.Module) -> list[_Import]:
    """Repère une table littérale parcourue pour appeler importlib.import_module.

    Seul ``import importlib`` au niveau du module est reconnu. Seule la colonne
    effectivement passée à l'appel est retenue. Une boucle est écartée si une
    fonction englobante lie le nom de la table, y compris dans une fonction
    imbriquée : cette approximation privilégie la prudence.
    """
    if not any(isinstance(n, ast.Import) and any(
            a.name == "importlib" and a.asname is None for a in n.names)
            for n in arbre.body):
        return []
    tables = {}
    for noeud in arbre.body:
        if isinstance(noeud, ast.AnnAssign) and isinstance(noeud.target, ast.Name):
            tables[noeud.target.id] = noeud.value
        elif isinstance(noeud, ast.Assign) and len(noeud.targets) == 1:
            if isinstance(noeud.targets[0], ast.Name):
                tables[noeud.targets[0].id] = noeud.value
    parents = {enfant: parent for parent in ast.walk(arbre)
               for enfant in ast.iter_child_nodes(parent)}
    imports = []
    for boucle in ast.walk(arbre):
        if not (isinstance(boucle, ast.For) and isinstance(boucle.iter, ast.Name)
                and isinstance(boucle.target, (ast.Tuple, ast.List))):
            continue
        table = tables.get(boucle.iter.id)
        if not isinstance(table, (ast.List, ast.Tuple)):
            continue
        parent = parents.get(boucle)
        masquee = False
        while parent is not None:
            if isinstance(parent, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                if _lie_nom(parent, boucle.iter.id):
                    masquee = True
                    break
            parent = parents.get(parent)
        if masquee:
            continue
        for appel in ast.walk(boucle):
            if not (isinstance(appel, ast.Call) and isinstance(appel.func, ast.Attribute)
                    and isinstance(appel.func.value, ast.Name)
                    and appel.func.value.id == "importlib"
                    and appel.func.attr == "import_module" and len(appel.args) == 1
                    and isinstance(appel.args[0], ast.Name)):
                continue
            for position, cible in enumerate(boucle.target.elts):
                if not isinstance(cible, ast.Name) or cible.id != appel.args[0].id:
                    continue
                # Une variable rebinde dans le corps ne porte plus forcement
                # la valeur de la table au moment de l'appel.
                if any(_lie_nom(instruction, cible.id) for instruction in boucle.body):
                    continue
                for ligne in table.elts:
                    if (isinstance(ligne, (ast.Tuple, ast.List))
                            and len(ligne.elts) == len(boucle.target.elts)):
                        valeur = ligne.elts[position]
                        if isinstance(valeur, ast.Constant) and isinstance(valeur.value, str):
                            imports.append(_Import(0, valeur.value, []))
    return imports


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
        imports.extend(_imports_table_dynamique(arbre))
        for noeud in ast.walk(arbre):
            if (isinstance(noeud, ast.Call)
                    and isinstance(noeud.func, ast.Name)
                    and noeud.func.id == "__import__" and 1 <= len(noeud.args) <= 4
                    and all(mot.arg not in (None, "level") for mot in noeud.keywords)
                    and isinstance(noeud.args[0], ast.Constant)
                    and isinstance(noeud.args[0].value, str)
                    and all(part.isidentifier() for part in noeud.args[0].value.split("."))):
                imports.append(_Import(0, noeud.args[0].value, []))
            elif isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    imports.append(_Import(0, alias.name, []))
            elif isinstance(noeud, ast.ImportFrom):
                imports.append(
                    _Import(noeud.level or 0, noeud.module,
                            [a.name for a in noeud.names])
                )
    return imports
