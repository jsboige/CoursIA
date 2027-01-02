"""Charger les definitions d'un carnet frere sans les recopier.

Un carnet pedagogique melange ses definitions (les fonctions, les classes, les
constantes) et son code de demonstration (les appels, les impressions, les
assertions, les boucles de mesure). Ce module lit le fichier `.ipynb` d'un
carnet et **n'evalue que les definitions** : le code de demonstration n'est
jamais execute, donc aucune impression d'un carnet ne se glisse dans la sortie
d'un autre, et aucune mesure d'un carnet ne depend d'un etat laisse par le
sien.

Ce que le module garantit, et ce qu'il ne garantit pas :

- il ne selectionne rien par index : il parcourt toutes les cellules code et
  garde tout ce qui porte une definition, donc une renumerotation du carnet
  source ne le casse pas ;
- il n'invente rien : si une definition attendue disparait du carnet source,
  l'appelant leve au lieu de recevoir un substitut ;
- il refuse par construction le code de demonstration : seuls les `import`,
  les `def`, les `class` et les affectations **litterales** survivent. Une
  affectation dont la valeur est un appel (`FICHIERS = corpus_test()`) est
  ecartee, car l'evaluer executerait le carnet.

Les tables de fonctions (un dictionnaire `codec -> fonction`) sont le seul
cas ou une valeur non litterale est acceptee : leurs valeurs sont des
references a des noms ou des fonctions sans argument, jamais un appel.

Un `import` n'est pas execute tel quel non plus : les bibliotheques listees
dans `IMPORTS_EXCLUS` sont ecartees (elles ne servent a aucune definition
chargee), et l'appelant peut en ecarter d'autres par le parametre
`imports_exclus`. Le cas qui le demande : une cellule de demonstration du
carnet cable `sys.path` vers un dossier du depot, puis importe un module de
ce dossier. Le cablage n'est pas une definition, le chargeur ne l'execute
pas ; importer le module echouerait donc partout ou il n'est pas installable.
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
from typing import Any

# Ces deux bibliotheques ne servent a aucune des definitions chargees ; les
# ecarter garde le pont dependant de la seule bibliotheque standard.
IMPORTS_EXCLUS = ("pandas", "matplotlib")


def cellules_code(path: Path) -> list[str]:
    """Les sources des cellules code d'un carnet, dans l'ordre du fichier."""
    data = json.loads(path.read_text(encoding="utf-8"))
    return [
        "".join(cell["source"])
        for cell in data["cells"]
        if cell["cell_type"] == "code"
    ]


def _est_litteral(noeud: ast.AST) -> bool:
    """Vrai si la valeur se lit sans executer quoi que ce soit."""
    if isinstance(noeud, ast.Constant):
        return True
    if isinstance(noeud, (ast.Tuple, ast.List, ast.Set)):
        return all(_est_litteral(element) for element in noeud.elts)
    if isinstance(noeud, ast.Dict):
        cles = [cle for cle in noeud.keys if cle is not None]
        return (all(_est_litteral(cle) for cle in cles)
                and all(_est_litteral(valeur) for valeur in noeud.values))
    return False


def _est_valeur_de_table(noeud: ast.AST) -> bool:
    """Litteral, reference a un nom, attribut, ou fonction.

    Une `lambda` est acceptee quel que soit son nombre d'arguments : elle
    n'est pas *appelee* au chargement, son corps n'est donc pas evalue. Les
    references a un nom sont acceptees pour la meme raison -- le nom peut
    designer une fonction d'un module importe (un decodeur de codec), pas
    forcement une valeur du carnet.
    """
    if _est_litteral(noeud):
        return True
    if isinstance(noeud, (ast.Name, ast.Attribute, ast.Lambda)):
        return True
    return False


def _est_table_de_fonctions(noeud: ast.AST) -> bool:
    """Une table dont les valeurs sont des references ou des fonctions.

    C'est la forme des dictionnaires de codecs d'un carnet : `{"zlib": ...}`.
    Les cles doivent rester litterales pour que la table soit deterministe.
    """
    if not isinstance(noeud, ast.Dict):
        return False
    cles = [cle for cle in noeud.keys if cle is not None]
    return (all(_est_litteral(cle) for cle in cles)
            and all(_est_valeur_de_table(valeur) for valeur in noeud.values))


def _garder(noeud: ast.AST) -> bool:
    """Le noeud porte-t-il une definition qu'on a le droit de charger ?"""
    if isinstance(noeud, (ast.Import, ast.ImportFrom, ast.FunctionDef,
                          ast.AsyncFunctionDef, ast.ClassDef)):
        return True
    if (isinstance(noeud, ast.Assign) and len(noeud.targets) == 1
            and isinstance(noeud.targets[0], ast.Name)):
        return _est_litteral(noeud.value) or _est_table_de_fonctions(noeud.value)
    return False


def _racine_import(noeud: ast.AST) -> str:
    if isinstance(noeud, ast.Import):
        return noeud.names[0].name.split(".")[0]
    if isinstance(noeud, ast.ImportFrom) and noeud.module:
        return noeud.module.split(".")[0]
    return ""


def noeuds_filtres(source: str,
                   imports_exclus: tuple[str, ...] = IMPORTS_EXCLUS,
                   ) -> list[ast.stmt]:
    """Les noeuds d'une cellule qui portent une definition chargeable.

    ``imports_exclus`` sont les racines des modules a ecarter ; elle complete
    ``IMPORTS_EXCLUS``, elle ne le remplace pas.
    """
    exclus = set(IMPORTS_EXCLUS) | set(imports_exclus)
    arbre = ast.parse(source)
    gardes = [noeud for noeud in arbre.body if _garder(noeud)]
    return [noeud for noeud in gardes
            if _racine_import(noeud) not in exclus]


def code_filtre(source: str,
                imports_exclus: tuple[str, ...] = IMPORTS_EXCLUS,
                ) -> str:
    """Le source d'une cellule, reduit aux definitions qu'on peut charger."""
    noeuds = noeuds_filtres(source, imports_exclus)
    return ast.unparse(ast.Module(body=noeuds, type_ignores=[]))


def charger_namespace(chemin: Path, noms: set[str],
                      imports_exclus: tuple[str, ...] = (),
                      ) -> dict[str, Any]:
    """Charge les definitions demandees depuis un carnet frere.

    Les cellules sont chargees dans l'ordre du carnet, et **statement par
    statement** : une definition qui depend d'un nom volontairement ecarte
    (une table de familles de donnees, par exemple) est alors sautee au lieu
    de faire echouer le chargement entier. Seule une `NameError` provoque ce
    saut ; toute autre erreur remonte, car elle signalerait un defaut du
    carnet source et non un choix de filtrage.

    ``imports_exclus`` ecarte des imports supplementaires ; l'appelant doit
    alors s'assurer qu'aucune des definitions qu'il demande ne sert d'un nom
    fourni par ces imports.
    """
    namespace: dict[str, Any] = {}
    for source in cellules_code(chemin):
        for noeud in noeuds_filtres(source, imports_exclus):
            code = ast.unparse(ast.Module(body=[noeud], type_ignores=[]))
            try:
                exec(compile(code, str(chemin), "exec"), namespace)  # noqa: S102 - code du carnet filtre
            except NameError:
                continue
    manquants = sorted(noms - set(namespace))
    if manquants:
        raise RuntimeError(
            f"definitions introuvables dans {chemin.name} : {manquants}"
        )
    return {nom: namespace[nom] for nom in sorted(noms)}


__all__ = [
    "IMPORTS_EXCLUS",
    "cellules_code",
    "charger_namespace",
    "code_filtre",
    "noeuds_filtres",
]
