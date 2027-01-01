"""Mesure comparée : instance « départements » contre instance « 13 régions ».

Les solveurs ne sont pas réimplémentés ici : ils sont **extraits** des
cellules de ``MyIA.AI.Notebooks/Search/Part2-CSP/CSP-02-Consistency-Python.ipynb``
(les cellules sont repérées par les définitions qu'elles contiennent, pas par
leur indice), puis exécutés sur les deux instances.

Instance « départements » : 96 sommets, 238 arêtes, dérivée des contours
data.gouv.fr par ``france_departments.adjacence()``.
Instance « 13 régions » : 13 sommets, 23 arêtes, celle que porte déjà
``search_helpers.FRANCE_REGIONS_ADJACENCY``.

Usage :
    python scripts/research/measure_france_departments.py [--json sortie.json]
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

RACINE = Path(__file__).resolve().parents[2]
SERIE = RACINE / "MyIA.AI.Notebooks" / "Search"
sys.path.insert(0, str(SERIE / "Part2-CSP"))
sys.path.insert(0, str(SERIE))

import matplotlib  # noqa: E402

matplotlib.use("Agg")

import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

import france_departments as fd  # noqa: E402
from search_helpers import (  # noqa: E402
    FRANCE_REGION_NAMES,
    FRANCE_REGIONS_ADJACENCY,
    FRANCE_REGIONS_POS,
)

CARNET = SERIE / "Part2-CSP" / "CSP-02-Consistency-Python.ipynb"

#: Symboles que la mesure doit trouver dans le carnet.
SYMBOLES = (
    "class CSP",
    "def different_values",
    "def select_mr",
    "def revise",
    "def ac3",
    "def forward_checking",
    "def backtracking_fc",
    "def backtracking_mac",
    "def backtracking_simple",
)

#: Borne d'assignations : au-dela, le run est cale et declare tel.
BORNE_ASSIGNATIONS = 400_000


class Calage(Exception):
    """La borne d'assignations est atteinte."""


def extraire_cellules(carnet: Path) -> Dict[str, Any]:
    """Namespace contenant les solveurs du carnet, sans les reimplementer."""
    brut = json.loads(carnet.read_text(encoding="utf-8"))
    espace: Dict[str, Any] = {
        "__name__": "csp02_cellules",
        "np": np,
        "plt": plt,
        "matplotlib": matplotlib,
        "FRANCE_REGIONS_ADJACENCY": FRANCE_REGIONS_ADJACENCY,
        "FRANCE_REGIONS_POS": FRANCE_REGIONS_POS,
        "FRANCE_REGION_NAMES": FRANCE_REGION_NAMES,
    }
    trouvees: List[str] = []
    vus: set = set()
    for index, cellule in enumerate(brut["cells"]):
        if cellule.get("cell_type") != "code":
            continue
        source = "".join(cellule["source"])
        presents = [symbole for symbole in SYMBOLES if symbole in source]
        if not presents:
            continue
        # les magies IPython ne sont pas du Python
        source = "\n".join(
            ligne for ligne in source.splitlines() if not ligne.strip().startswith("%")
        )
        exec(compile(source, f"{carnet.name}#cell{index}", "exec"), espace)
        trouvees.append(str(index))
        vus.update(presents)
    if not trouvees:
        raise SystemExit(f"Aucune cellule de solveur trouvee dans {carnet}")
    manquants = [symbole for symbole in SYMBOLES if symbole not in vus]
    if manquants:
        raise SystemExit(f"Solveurs introuvables dans le carnet : {', '.join(manquants)}")
    print(f"Cellules de solveur extraites du carnet : {', '.join(trouvees)}")
    return espace


def csp_cale(espace: Dict[str, Any], variables, domaines, voisins, contrainte):
    """CSP dont le compteur d'assignations leve Calage au-dela de la borne."""
    base = espace["CSP"]

    class CSPBorne(base):
        def __init__(self, *args, **kwargs):
            self._n = 0
            super().__init__(*args, **kwargs)

        @property
        def n_assigns(self):
            return self._n

        @n_assigns.setter
        def n_assigns(self, valeur):
            self._n = valeur
            if valeur > BORNE_ASSIGNATIONS:
                raise Calage()

    return CSPBorne(variables, domaines, voisins, contrainte)


def mesurer(
    espace: Dict[str, Any], adjacence: Dict[str, List[str]], couleurs: int, solveur: str
) -> Dict[str, Any]:
    """Execute un solveur sur une instance et rend ses compteurs."""
    variables = sorted(adjacence)
    domaines = {v: [f"C{i}" for i in range(couleurs)] for v in variables}
    voisins = {v: list(adjacence[v]) for v in variables}
    csp = csp_cale(espace, variables, domaines, voisins, espace["different_values"])
    debut = time.perf_counter()
    cale = False
    try:
        solution = espace[solveur](csp)
    except (Calage, RecursionError):
        solution, cale = None, True
    return {
        "solveur": solveur,
        "couleurs": couleurs,
        "solution": solution is not None,
        "assignations": csp.n_assigns,
        "retours": csp.n_backtracks,
        "secondes": round(time.perf_counter() - debut, 3),
        "cale": cale,
    }


def structure(adjacence: Dict[str, List[str]]) -> Dict[str, Any]:
    """Proprietes structurelles d'une instance."""
    import networkx as nx

    g = nx.Graph()
    g.add_nodes_from(adjacence)
    for gauche, droits in adjacence.items():
        for droite in droits:
            g.add_edge(gauche, droite)
    degres = [d for _, d in g.degree()]
    return {
        "sommets": g.number_of_nodes(),
        "aretes": g.number_of_edges(),
        "planaire": nx.is_planar(g),
        "largeur_arbre_min_remplissage": nx.approximation.treewidth_min_fill_in(g)[0],
        "degre_max": max(degres),
        "degre_moyen": round(sum(degres) / len(degres), 3),
    }


def main(argv: List[str]) -> int:
    analyseur = argparse.ArgumentParser(description=__doc__)
    analyseur.add_argument("--json", help="fichier JSON de sortie")
    arguments = analyseur.parse_args(argv[1:])

    espace = extraire_cellules(CARNET)
    instances = {
        "departements": fd.adjacence(),
        "regions_13": {code: list(voisins) for code, voisins in FRANCE_REGIONS_ADJACENCY.items()},
    }

    rapport: Dict[str, Any] = {"structure": {}, "mesures": []}
    for nom, adjacence in instances.items():
        rapport["structure"][nom] = structure(adjacence)
        for solveur in ("backtracking_simple", "backtracking_fc", "backtracking_mac"):
            for couleurs in (4, 3):
                mesure = mesurer(espace, adjacence, couleurs, solveur)
                mesure["instance"] = nom
                rapport["mesures"].append(mesure)
                print(json.dumps(mesure, ensure_ascii=False))

    print("\n| Instance | Solveur | k | Solution | Assignations | Retours | Secondes |")
    print("|---|---|---|---|---|---|---|")
    for mesure in rapport["mesures"]:
        etat = "oui" if mesure["solution"] else ("cale" if mesure["cale"] else "non")
        print(
            f"| {mesure['instance']} | {mesure['solveur']} | {mesure['couleurs']} | "
            f"{etat} | {mesure['assignations']} | {mesure['retours']} | {mesure['secondes']} |"
        )

    if arguments.json:
        Path(arguments.json).write_text(
            json.dumps(rapport, ensure_ascii=False, indent=2), encoding="utf-8"
        )
        print("ecrit", arguments.json)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
