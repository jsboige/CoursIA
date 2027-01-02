"""Témoins des deux rayons critiques du banc S1, publiés côte à côte (#35086).

``r*`` (premier rayon strictement sous 50 %) est la convention déjà publiée
par l'analyse pré-enregistrée ; ``r+`` (dernier rayon non strictement sous
50 %) est le rayon où la zone est encore occupée. Les deux seuils sont
publiés ensemble, et les courbes où ils ne se suivent pas sont comptées et
montrées en entier.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from ict.strate6_s1_adoption import _r_star
from ict.strate6_s1_rayons_critiques import (
    SEUIL,
    rayons_critiques,
    r_dernier_au_dessus,
)
from ict.strate6_s1_trois_mesures import MESURES, read_records

_RESULTS = Path(__file__).resolve().parents[5] / "scripts" / "results"
_LIGNES = _RESULTS / "strate6_s1_trois_mesures.jsonl"
_ARTEFACT = _RESULTS / "strate6_s1_rayons_critiques.json"
_RADII = (0.05, 0.10, 0.15, 0.25, 0.35, 0.50)


def test_r_dernier_au_dessus_est_le_complement_du_seuil() -> None:
    """``r+`` est le dernier rayon non strictement sous 50 % ; ``r*`` le premier."""
    decroissante = [1.0, 0.75, 0.40, 0.20]
    assert r_dernier_au_dessus(_RADII, decroissante) == 0.10
    assert _r_star(_RADII, decroissante) == 0.15


def test_les_cas_bord_du_seuil_sont_traites_strictement() -> None:
    """Une valeur exactement à 50 % n'est pas « strictement sous » : elle reste r+."""
    pile = [0.40, 0.50, 0.20, 0.20, 0.10, 0.05]
    assert r_dernier_au_dessus(_RADII, pile) == 0.10
    # r* prend le premier rayon strictement sous 50 %, ici 0,05 (la courbe
    # commence à 40 % puis remonte à 50 % avant de retomber).
    assert _r_star(_RADII, pile) == 0.05


def test_une_courbe_decroissante_n_a_jamais_de_seuils_incoherents() -> None:
    """Contrôle négatif : une courbe monotone a toujours ``r+ < r*``."""
    for courbe in (
        [1.0, 0.9, 0.8, 0.4, 0.3, 0.2],
        [0.9, 0.8, 0.6, 0.5, 0.4, 0.3],
    ):
        plus = r_dernier_au_dessus(_RADII, courbe)
        seuil = _r_star(_RADII, courbe)
        assert plus is not None and seuil is not None
        assert plus < seuil


def test_les_courbes_entieres_sont_publiees() -> None:
    """Chaque courbe qui recoupe 50 % est publiée avec ses six rayons."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    recoupantes = artefact["mesures"]["occupation_finale"][
        "courbes_recoupant_le_seuil"
    ]
    assert len(recoupantes) == 2
    for entree in recoupantes:
        assert len(entree["rayons"]) == len(_RADII)
        for mesure in MESURES:
            assert len(entree["courbes"][mesure]) == len(_RADII)


def test_le_compte_des_courbes_qui_recoupent_le_seuil() -> None:
    """Deux courbes sur quatre-vingts recoupent 50 %, en occupation finale."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    mesures = artefact["mesures"]
    assert mesures["occupation_finale"]["n_courbes_recoupant_le_seuil"] == 2
    assert mesures["maintien"]["n_courbes_recoupant_le_seuil"] == 2
    assert mesures["premier_passage"]["n_courbes_recoupant_le_seuil"] == 0
    couples = [
        (entree["k"], entree["graine"]) for entree in mesures["occupation_finale"][
            "courbes_recoupant_le_seuil"
        ]
    ]
    assert couples == [(1, 13), (1, 16)]


def test_les_deux_seuils_ne_se_suivent_pas_sur_la_graine_13() -> None:
    """La graine 13 du bras 1 : ``r*`` = 0,05 alors que la zone tient à 0,15."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    entree = next(
        e
        for e in artefact["mesures"]["occupation_finale"][
            "courbes_recoupant_le_seuil"
        ]
        if e["k"] == 1 and e["graine"] == 13
    )
    assert entree["r_star"] == 0.05
    assert entree["r_dernier_au_dessus"] == 0.15
    assert entree["courbes"]["occupation_finale"] == [
        0.325,
        0.75,
        0.85,
        0.3,
        0.15,
        0.05,
    ]
    assert entree["courbes"]["premier_passage"] == [
        1.0,
        1.0,
        0.9,
        0.325,
        0.175,
        0.075,
    ]


def test_les_seuils_divergent_sur_six_courbes() -> None:
    """``r*`` diffère entre occupation finale et premier passage sur 6 courbes."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    divergent = artefact["seuils_divergents_occupation_finale_vers_premier_passage"]
    assert divergent["n_courbes"] == 6
    couples = {
        (c["r_star_occupation_finale"], c["r_star_premier_passage"])
        for c in divergent["couples"]
    }
    assert couples == {(0.05, 0.25), (0.15, 0.25)}


def test_le_r_star_publie_est_celui_de_l_agregat_pre_enregistre() -> None:
    """``r*`` n'est pas réimplémenté : c'est celui de l'organe, bras par bras."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    officiel = json.loads(
        (_RESULTS / "strate6_s1_trois_mesures_aggregate.json").read_text(
            encoding="utf-8"
        )
    )
    for mesure in MESURES:
        for k, stats in officiel["mesures"][mesure]["arm_stats"].items():
            publie = artefact["mesures"][mesure]["par_bras"][k]["r_star_par_graine"]
            assert publie == stats["r_star_per_seed"], (mesure, k)


def test_artefact_publie_recalcule_depuis_les_lignes() -> None:
    """L'artefact publié se recalcule à l'identique depuis les lignes versées."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    resultat = rayons_critiques(str(_LIGNES), source=artefact["source"])
    assert json.loads(json.dumps(resultat)) == artefact


@pytest.mark.parametrize("mesure", MESURES)
def test_chaque_mesure_publie_les_deux_seuils_par_graine(mesure: str) -> None:
    """Chaque mesure publie ``r*`` et ``r+`` pour chacune de ses vingt graines."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    par_bras = artefact["mesures"][mesure]["par_bras"]
    assert sorted(par_bras) == ["1", "2", "4", "8"]
    for stats in par_bras.values():
        assert stats["n_graines"] == 20
        assert len(stats["r_star_par_graine"]) == 20
        assert len(stats["r_dernier_au_dessus_par_graine"]) == 20


def test_les_lignes_source_sont_bien_les_80_courbes_du_banc() -> None:
    """Le compte porte sur les quatre-vingts courbes versées, pas sur un extrait."""
    records = read_records(str(_LIGNES))
    assert len(records) == 80
    assert artefact_seuil() == SEUIL


def artefact_seuil() -> float:
    """Le seuil de lecture, tel que publié."""
    return json.loads(_ARTEFACT.read_text(encoding="utf-8"))["seuil"]


def test_le_r_star_de_l_organe_ignore_les_valeurs_exactement_a_la_frontiere() -> None:
    """L'organe et le module partagent la même frontière (strictement sous)."""
    courbe = [0.6, 0.5, 0.49, 0.4, 0.3, 0.2]
    assert _r_star(_RADII, courbe) == 0.15
    assert r_dernier_au_dessus(_RADII, courbe) == 0.10


def test_les_mesures_publiees_sont_bien_les_trois_mesures() -> None:
    """L'artefact porte les trois mesures, chacune avec ses deux seuils."""
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    assert set(artefact["mesures"]) == set(MESURES)
    assert artefact["organe_r_star"].startswith("ict.strate6_s1_trois_mesures.analyze")


def test_les_seuils_de_l_organe_sont_inchanges_par_l_artefact() -> None:
    """L'analyse pré-enregistrée n'est pas touchée : mêmes ``r*`` sur la médiane."""
    officiel = json.loads(
        (_RESULTS / "strate6_s1_trois_mesures_aggregate.json").read_text(
            encoding="utf-8"
        )
    )
    artefact = json.loads(_ARTEFACT.read_text(encoding="utf-8"))
    for mesure in MESURES:
        for k, stats in officiel["mesures"][mesure]["arm_stats"].items():
            publie = artefact["mesures"][mesure]["par_bras"][k]
            assert publie["r_star_courbe_mediane"] == stats["r_star_median_curve"]
