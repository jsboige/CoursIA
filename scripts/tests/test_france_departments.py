"""Tests du module ``france_departments`` (instance de coloration de carte).

Run with: pytest scripts/tests/test_france_departments.py -v

Le module est celui de la série Search (``Part2-CSP/france_departments.py``) ;
il est teste ici, dans la suite pytest partagee, parce que le dossier de tests
de la serie (``MyIA.AI.Notebooks/Search/tests``) est declare CI-EXCLUDED par
`testpaths-coverage-guard.yml` : un test de plus dans ce dossier ferait
croitre la population exclue et le cliquet refuserait la tete.

L'instance derivee des contours data.gouv.fr (ODbL 1.0) doit rester exacte :
les invariants ci-dessous sont des valeurs **mesurees**, pas des valeurs
declarees. Le plus important est la validation croisee : le quotient du
graphe des departements par la partition des regions doit coincider avec
l'instance des 13 regions deja portee par ``search_helpers`` — deux sources
independantes (contours 1000 m et couche region ADMIN-EXPRESS) decrivent
alors la meme carte.
"""

import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
SERIE_SEARCH = REPO_ROOT / "MyIA.AI.Notebooks" / "Search"
sys.path.insert(0, str(SERIE_SEARCH / "Part2-CSP"))
sys.path.insert(0, str(SERIE_SEARCH))

import france_departments as fd  # noqa: E402
from search_helpers import FRANCE_REGIONS_ADJACENCY  # noqa: E402

#: Sigles de la série pour les codes de région INSEE.
SIGLE_PAR_CODE = {
    "11": "IDF",
    "24": "CVL",
    "27": "BFC",
    "28": "NOR",
    "32": "HDF",
    "44": "GES",
    "52": "PDL",
    "53": "BRE",
    "75": "NAQ",
    "76": "OCC",
    "84": "ARA",
    "93": "PACA",
    "94": "COR",
}


@pytest.fixture(scope="module")
def adjacence():
    return fd.adjacence()


# --- Provenance --------------------------------------------------------------

def test_empreinte_du_fichier_conforme_a_la_source():
    """Le GeoJSON lu est bien celui dont le SOURCE.md consigne l'empreinte."""
    assert fd.sha256_fichier(fd.chemin_geojson()) == fd.EMPLACEMENT_SHA256


def test_fichier_source_present_dans_le_depot():
    assert fd.chemin_geojson().is_file()


# --- Composition -------------------------------------------------------------

def test_soixante_seize_departements_metropolitains():
    departements = fd.departements()
    assert len(departements) == 96
    noms = {d["nom"] for d in departements}
    assert "Corse-du-Sud" in noms and "Haute-Corse" in noms
    assert "Guadeloupe" not in noms and "La Réunion" not in noms


def test_codes_region_connus_pour_tous_les_departements():
    for departement in fd.departements():
        assert departement["region"] in fd.NOMS_REGION_INSEE


def test_treize_regions_declarees():
    regions = fd.regions()
    assert len(regions) == 13
    assert sum(len(noms) for noms in regions.values()) == 96


# --- Graphe ------------------------------------------------------------------

def test_deux_cent_trente_huit_frontieres(adjacence):
    total = sum(len(voisins) for voisins in adjacence.values())
    assert total == 2 * 238


def test_adjacence_symetrique_et_sans_isole(adjacence):
    for nom, voisins in adjacence.items():
        assert voisins, f"{nom} n'a aucun voisin"
        for voisin in voisins:
            assert nom in adjacence[voisin]


def test_adjacence_deterministe():
    assert fd.adjacence() == fd.adjacence()


def test_degre_de_la_seine_et_marne(adjacence):
    """La Seine-et-Marne a dix departements limitrophes (geographie)."""
    assert len(adjacence["Seine-et-Marne"]) == 10


def test_corse_reduite_a_son_voisine(adjacence):
    assert adjacence["Corse-du-Sud"] == ["Haute-Corse"]
    assert adjacence["Haute-Corse"] == ["Corse-du-Sud"]


def test_graphe_planaire():
    import networkx as nx

    assert nx.is_planar(fd.graphe())


# --- Validation croisee avec l'instance des 13 regions -----------------------

def test_quotient_par_region_egal_a_l_instance_des_13_regions():
    """Le quotient du graphe des departements vaut l'instance existante.

    C'est la preuve que l'adjacence mesuree sur les contours est la meme
    carte que celle de la couche region : 23 frontieres de part et d'autre,
    la Corse isolee des deux cotes.
    """
    quotient = {
        SIGLE_PAR_CODE[code]: {SIGLE_PAR_CODE[voisin] for voisin in voisins}
        for code, voisins in fd.quotient_par_region().items()
    }
    reference = {code: set(voisins) for code, voisins in FRANCE_REGIONS_ADJACENCY.items()}
    assert set(quotient) | {"COR"} == set(reference)
    for code in reference:
        assert quotient.get(code, set()) == reference[code], code


def test_frontieres_de_la_corse_nulles():
    assert fd.quotient_par_region()["94"] == []


# --- Contours et positions ---------------------------------------------------

def test_contours_couvrent_les_quatre_vingt_seize_departements():
    contours = fd.contours()
    assert len(contours) == 96
    assert set(contours) == set(fd.adjacence())


def test_chaque_contour_est_un_anneau_ferme():
    for nom, anneaux in fd.contours().items():
        assert anneaux, nom
        for anneau in anneaux:
            assert len(anneau) >= 4, nom
            assert anneau[0] == anneau[-1], nom


def test_positions_couvrent_les_quatre_vingt_seize_departements():
    positions = fd.positions()
    assert len(positions) == 96
    assert set(positions) == set(fd.adjacence())


def test_chaque_centre_tombe_dans_son_contour():
    contours = fd.contours()
    for nom, (x, y) in fd.positions().items():
        xs = [px for anneau in contours[nom] for px, _ in anneau]
        ys = [py for anneau in contours[nom] for _, py in anneau]
        assert min(xs) <= x <= max(xs), nom
        assert min(ys) <= y <= max(ys), nom


def test_la_carte_est_orientee_nord_en_haut():
    """L'orientation mesuree sur les centres : nord en haut, est a droite."""
    positions = fd.positions()
    assert max(positions, key=lambda nom: positions[nom][1]) == "Pas-de-Calais"
    assert min(positions, key=lambda nom: positions[nom][1]) == "Corse-du-Sud"
    assert min(positions, key=lambda nom: positions[nom][0]) == "Finistère"
    assert max(positions, key=lambda nom: positions[nom][0]) == "Haute-Corse"


def test_le_plus_grand_polygone_gagne(tmp_path):
    """Le centre retenu est celui du plus grand anneau, pas celui d'un ilot."""
    chemin = tmp_path / "departements.geojson"
    chemin.write_text(
        json.dumps(
            {
                "type": "FeatureCollection",
                "features": [
                    {
                        "type": "Feature",
                        "properties": {"code": "01", "nom": "Ain", "region": "84"},
                        "geometry": {
                            "type": "MultiPolygon",
                            "coordinates": [
                                [[[1.0, 1.0], [1.2, 1.0], [1.2, 1.2], [1.0, 1.2], [1.0, 1.0]]],
                                [
                                    [
                                        [10.0, 20.0],
                                        [12.0, 20.0],
                                        [12.0, 22.0],
                                        [10.0, 22.0],
                                        [10.0, 20.0],
                                    ]
                                ],
                            ],
                        },
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    assert len(fd.contours(chemin)["Ain"]) == 2
    assert fd.positions(chemin)["Ain"] == pytest.approx((11.0, 21.0))
