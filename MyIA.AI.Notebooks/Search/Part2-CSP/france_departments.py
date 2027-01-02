"""Graphe des départements français pour la coloration de carte (CSP).

L'instance est derivée des contours départementaux **déjà présents dans le
dépôt** : ``Part3-Cas-pratiques/data/app02-departements/departements-1000m.geojson``
(jeu data.gouv.fr « Contours administratifs », licence ODbL 1.0 ; provenance,
licence et empreinte SHA-256 dans le ``SOURCE.md`` du meme dossier). Aucune
donnée n'est téléchargée et aucune dépendance n'est ajoutée : la géométrie
n'est pas lue par shapely, les coordonnées sont arrondies à six décimales —
la précision du fichier 1000 m.

Deux départements sont voisins quand leurs contours partagent au moins un
sommet : c'est la règle de voisinage d'une carte, appliquée au seul fichier
du dépôt. Le résultat est l'instance de référence *départements* (96 sommets,
238 arêtes) que la série peut opposer à l'instance *13 régions* (13 sommets,
23 arêtes) déjà portée par ``search_helpers.FRANCE_REGIONS_ADJACENCY``.

Fonctions :
    :func:`departements`  les 96 départements métropolitains (Corse comprise)
    :func:`adjacence`     le graphe de voisinage, sous forme de dictionnaire
    :func:`graphe`        le même graphe, en objet NetworkX
    :func:`contours`      les anneaux extérieurs de chaque département
    :func:`positions`     le centre de chaque département, pour placer une étiquette
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Set, Tuple

__all__ = [
    "CHEMIN_RELATIF_GEOJSON",
    "EMPLACEMENT_SHA256",
    "NOMS_REGION_INSEE",
    "adjacence",
    "contours",
    "departements",
    "graphe",
    "positions",
    "quotient_par_region",
    "racine_depot",
    "regions",
    "sha256_fichier",
]

#: Chemin du GeoJSON des départements, relatif à la racine du dépôt.
CHEMIN_RELATIF_GEOJSON = (
    "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/data/app02-departements/"
    "departements-1000m.geojson"
)

#: Empreinte du fichier, telle que consignée dans le ``SOURCE.md`` du dossier.
EMPLACEMENT_SHA256 = "2a766d5c163988e7851447406eda266dd9edbc58754199b3dffc62832eba3b19"

#: Codes INSEE des départements métropolitains (2A et 2B : la Corse).
_CODE_METROPOLITAIN = re.compile(r"^(0[1-9]|[1-8][0-9]|9[0-5]|2[AB])$")

#: Libellé officiel des régions, à la clé de région INSEE du GeoJSON.
NOMS_REGION_INSEE = {
    "11": "Ile-de-France",
    "24": "Centre-Val de Loire",
    "27": "Bourgogne-Franche-Comte",
    "28": "Normandie",
    "32": "Hauts-de-France",
    "44": "Grand Est",
    "52": "Pays de la Loire",
    "53": "Bretagne",
    "75": "Nouvelle-Aquitaine",
    "76": "Occitanie",
    "84": "Auvergne-Rhone-Alpes",
    "93": "Provence-Alpes-Cote d'Azur",
    "94": "Corse",
}

#: Nombre de decimales conservees pour comparer les coordonnees.
_PRECISION = 6


def racine_depot(depart: Optional[Path] = None) -> Path:
    """Racine du dépôt, deduite de la position de ce module.

    Le module vit dans ``MyIA.AI.Notebooks/Search/Part2-CSP`` ; la racine est
    trois niveaux au-dessus.
    """
    base = Path(depart) if depart is not None else Path(__file__).resolve()
    return base.parent.parent.parent.parent


def chemin_geojson(racine: Optional[Path] = None) -> Path:
    """Chemin du GeoJSON des départements."""
    return (racine or racine_depot()) / CHEMIN_RELATIF_GEOJSON


def sha256_fichier(chemin: Path) -> str:
    """Empreinte SHA-256 d'un fichier, lue par blocs."""
    empreinte = hashlib.sha256()
    with open(chemin, "rb") as fh:
        for bloc in iter(lambda: fh.read(1 << 20), b""):
            empreinte.update(bloc)
    return empreinte.hexdigest()


def _polygones(geometrie: Dict[str, Any]) -> Iterable[List[List[Any]]]:
    """Polygones d'une geometrie GeoJSON (MultiPolygon ou Polygon)."""
    coords = geometrie.get("coordinates") or []
    if geometrie.get("type") == "MultiPolygon":
        return coords
    return [coords]


def _sommets(geometrie: Dict[str, Any], precision: int) -> Set[Tuple[float, float]]:
    """Sommets des anneaux d'une geometrie, arrondis a la precision demandee."""
    sommets: Set[Tuple[float, float]] = set()
    for polygone in _polygones(geometrie):
        for anneau in polygone:
            for point in anneau:
                sommets.add((round(point[0], precision), round(point[1], precision)))
    return sommets


def departements(chemin: Optional[Path] = None) -> List[Dict[str, str]]:
    """Les departements metropolitains du GeoJSON, dans l'ordre du fichier.

    Chaque element porte ``code``, ``nom`` et ``region``. Les departements et
    collectivites d'outre-mer sont exclus : leurs codes ont trois chiffres et
    ils ne partagent aucun sommet avec la metropole.
    """
    source = chemin or chemin_geojson()
    brut = json.loads(Path(source).read_text(encoding="utf-8"))
    retenus = []
    for entree in brut["features"]:
        proprietes = entree["properties"]
        code = str(proprietes["code"])
        if not _CODE_METROPOLITAIN.match(code):
            continue
        retenus.append(
            {
                "code": code,
                "nom": proprietes["nom"],
                "region": str(proprietes.get("region", "")),
            }
        )
    return retenus


def adjacence(
    chemin: Optional[Path] = None, precision: int = _PRECISION
) -> Dict[str, List[str]]:
    """Graphe de voisinage des departements metropolitains.

    Deux departements sont voisins quand leurs contours partagent au moins un
    sommet arrondi. Le dictionnaire returned est symetrique et trie.
    """
    source = chemin or chemin_geojson()
    brut = json.loads(Path(source).read_text(encoding="utf-8"))
    sommets: Dict[str, Set[Tuple[float, float]]] = {}
    for entree in brut["features"]:
        proprietes = entree["properties"]
        code = str(proprietes["code"])
        if not _CODE_METROPOLITAIN.match(code):
            continue
        sommets[proprietes["nom"]] = _sommets(entree["geometry"], precision)

    noms = sorted(sommets)
    voisins: Dict[str, Set[str]] = {nom: set() for nom in noms}
    for i, gauche in enumerate(noms):
        for droite in noms[i + 1:]:
            if sommets[gauche] & sommets[droite]:
                voisins[gauche].add(droite)
                voisins[droite].add(gauche)
    return {nom: sorted(voisins[nom]) for nom in noms}


def graphe(chemin: Optional[Path] = None) -> Any:
    """Le graphe de voisinage sous forme d'objet NetworkX."""
    import networkx as nx

    g = nx.Graph()
    adjacence_ = adjacence(chemin)
    g.add_nodes_from(adjacence_)
    for gauche, droits in adjacence_.items():
        for droite in droits:
            g.add_edge(gauche, droite)
    return g


def regions(chemin: Optional[Path] = None) -> Dict[str, List[str]]:
    """Departements de chaque region, a la cle de region INSEE."""
    par_region: Dict[str, List[str]] = {}
    for departement in departements(chemin):
        par_region.setdefault(departement["region"], []).append(departement["nom"])
    return {code: sorted(noms) for code, noms in sorted(par_region.items())}


def quotient_par_region(chemin: Optional[Path] = None) -> Dict[str, List[str]]:
    """Graphe des regions obtenu en contractant chaque region d'un seul bloc.

    C'est l'image du graphe des departements par la partition des regions : deux
    regions sont voisines quand un departement de l'une touche un departement
    de l'autre. La Corse reste isolee — elle ne touche que la Haute-Corse.
    """
    region_de = {d["nom"]: d["region"] for d in departements(chemin)}
    voisins: Dict[str, set] = {code: set() for code in region_de.values()}
    for gauche, droits in adjacence(chemin).items():
        code_gauche = region_de[gauche]
        for droite in droits:
            code_droite = region_de[droite]
            if code_gauche != code_droite:
                voisins[code_gauche].add(code_droite)
                voisins[code_droite].add(code_gauche)
    return {code: sorted(voisins[code]) for code in sorted(voisins)}


def _anneaux_exterieurs(geometrie: Dict[str, Any]) -> List[List[Any]]:
    """Anneaux exterieurs d'une geometrie : le premier anneau de chaque polygone."""
    return [polygone[0] for polygone in _polygones(geometrie) if polygone]


def contours(
    chemin: Optional[Path] = None
) -> Dict[str, List[List[Tuple[float, float]]]]:
    """Contours des departements metropolitains, en (longitude, latitude).

    Chaque departement a pour valeur la liste de ses anneaux exterieurs, chacun
    comme la suite de ses sommets dans l'ordre du fichier. Les trous ne sont pas
    retenus : le contour sert a dessiner la forme, pas a mesurer une frontiere.
    """
    source = chemin or chemin_geojson()
    brut = json.loads(Path(source).read_text(encoding="utf-8"))
    formes: Dict[str, List[List[Tuple[float, float]]]] = {}
    for entree in brut["features"]:
        proprietes = entree["properties"]
        if not _CODE_METROPOLITAIN.match(str(proprietes["code"])):
            continue
        formes[proprietes["nom"]] = [
            [(float(point[0]), float(point[1])) for point in anneau]
            for anneau in _anneaux_exterieurs(entree["geometry"])
        ]
    return dict(sorted(formes.items()))


def _aire_signee(anneau: List[Tuple[float, float]]) -> float:
    """Aire algebrique d'un anneau ferme (formule du polygone)."""
    return (
        sum(
            anneau[i][0] * anneau[i + 1][1] - anneau[i + 1][0] * anneau[i][1]
            for i in range(len(anneau) - 1)
        )
        / 2.0
    )


def positions(chemin: Optional[Path] = None) -> Dict[str, Tuple[float, float]]:
    """Centre de chaque departement, en (longitude, latitude).

    C'est le centre de gravite du plus grand anneau de son contour, par la
    formule du polygone : il tombe a l'interieur d'une forme convexe, pres du
    milieu d'une forme etroite. Il place une etiquette sur une carte ; il ne
    dit rien de la capitale du departement. Un anneau d'aire nulle retombe sur
    la moyenne de ses sommets.
    """
    centres: Dict[str, Tuple[float, float]] = {}
    for nom, anneaux in contours(chemin).items():
        principal = max(anneaux, key=lambda anneau: abs(_aire_signee(anneau)))
        aire = _aire_signee(principal)
        if aire == 0.0:
            centres[nom] = (
                sum(point[0] for point in principal) / len(principal),
                sum(point[1] for point in principal) / len(principal),
            )
            continue
        somme_x = somme_y = 0.0
        for (x_i, y_i), (x_j, y_j) in zip(principal, principal[1:]):
            croise = x_i * y_j - x_j * y_i
            somme_x += (x_i + x_j) * croise
            somme_y += (y_i + y_j) * croise
        centres[nom] = (somme_x / (6.0 * aire), somme_y / (6.0 * aire))
    return centres
