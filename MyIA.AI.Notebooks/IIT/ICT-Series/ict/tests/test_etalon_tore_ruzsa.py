"""Tests du pli 3.3 (#32077) : étalonnage de la distance de Ruzsa sur le tore 3×3."""

from __future__ import annotations

import contextlib
import io
import json
import random
from pathlib import Path

import pytest

from ict import etalon_tore_ruzsa as etalon

ruzsa = etalon.ruzsa

_ICT = Path(__file__).resolve().parents[1]
_RESULTATS = _ICT / "results" / "etalon_tore_ruzsa.json"
_CARNET_SOURCE = (
    _ICT.parents[2]
    / "SciencesCalcul"
    / "Mathematiques"
    / "Analyse"
    / "ANALYSE-04-PFR-Primitives-Python.ipynb"
)


@pytest.fixture(scope="module")
def rapport() -> dict:
    return etalon.mesurer()


def _loi_aleatoire(rng: random.Random, taille_groupe: int) -> dict:
    support = rng.sample(range(taille_groupe), rng.randint(1, taille_groupe))
    poids = [rng.random() + 0.01 for _ in support]
    return {x: p / sum(poids) for x, p in zip(support, poids)}


# --------------------------------------------------------------- organe (pli 3.1)
def test_module_identique_au_carnet_source():
    """Sur Z/nZ, le module rend les valeurs de la cellule 2 d'ANALYSE-04."""
    cellules = json.loads(_CARNET_SOURCE.read_text(encoding="utf-8"))["cells"]
    source = "".join(cellules[2]["source"])
    assert "def d_ruzsa(X_dist, Y_dist, n):" in source
    espace: dict = {}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(source, espace)  # noqa: S102 - cellule versionnée du dépôt
    rng = random.Random(32077)
    for n in (4, 8, 13):
        for _ in range(20):
            x, y = _loi_aleatoire(rng, n), _loi_aleatoire(rng, n)
            attendu = espace["d_ruzsa"](x, y, n)
            assert ruzsa.d_ruzsa(x, y, ruzsa.difference_mod(n)) == pytest.approx(attendu, abs=1e-12)


def test_garanties_sous_xor():
    rng = random.Random(3)
    for _ in range(50):
        x, y = _loi_aleatoire(rng, 16), _loi_aleatoire(rng, 16)
        d = ruzsa.d_ruzsa(x, y, ruzsa.difference_xor)
        assert d >= -1e-12
        assert d == pytest.approx(ruzsa.d_ruzsa(y, x, ruzsa.difference_xor), abs=1e-12)
        x_translatee = {k ^ 5: p for k, p in x.items()}
        assert d == pytest.approx(ruzsa.d_ruzsa(x_translatee, y, ruzsa.difference_xor), abs=1e-12)


@pytest.mark.parametrize("loi", [{0: 0.5, 1: 0.4}, {0: 1.5, 1: -0.5}, {}])
def test_loi_invalide_refusee(loi):
    with pytest.raises(ValueError):
        ruzsa.d_ruzsa(loi, {0: 1.0}, ruzsa.difference_xor)


def test_temoin_d_echec_du_contrat(rapport):
    assert rapport["temoins_de_la_distance"] == {"a_soi_0123": 0.0, "a_soi_0124": 0.75}


# --------------------------------------------------------------- étalonnage (pli 3.3)
def test_life_sur_le_tore_3x3_se_lit_sur_la_population():
    """3 vivantes remplissent la grille, 4 sont un point fixe, le reste meurt."""
    for x, suivant in enumerate(etalon.successeur_life()):
        vivantes = bin(x).count("1")
        attendu = etalon.COMPLEMENT if vivantes == 3 else x if vivantes == 4 else 0
        assert suivant == attendu


def test_effectivites_publiees_par_ict01(rapport):
    assert round(rapport["reference_ict01"]["micro"], 3) == 0.344
    assert round(rapport["reference_ict01"]["population"], 3) == 0.278
    assert rapport["partition_p"] == {"classes": 128, "tailles": {"302": 1, "84": 1, "1": 126}}


def test_memes_distances_effectivites_opposees(rapport):
    assert rapport["distances_p_et_q"] == {"paires_de_classes": 16384, "ecart_maximal": 0.0}
    assert rapport["effectivite"]["p"] == pytest.approx(447 / 448, abs=1e-11)
    assert rapport["effectivite"]["q"] == 0.0


def test_conjuguer_la_dynamique_restaure_l_effectivite(rapport):
    assert rapport["effectivite"]["q_dynamique_conjuguee"] == rapport["effectivite"]["p"]


def test_observable_des_singletons_separe_p_de_q(rapport):
    assert rapport["singletons"]["p"]["paires_confondues"] == 0
    assert rapport["singletons"]["q"]["paires_confondues"] == rapport["singletons"]["q"]["paires"] == 7875


def test_translations_de_meme_poids_meme_effectivite(rapport):
    par_poids = rapport["translations_de_p_par_poids"]
    assert sum(v["translations"] for v in par_poids.values()) == 512
    for valeurs in par_poids.values():
        assert valeurs["effectivite_max"] - valeurs["effectivite_min"] < 1e-11


def test_population_poids_complementaires_indiscernables(rapport):
    population = rapport["partition_par_population"]
    assert population["ecart_maximal_entre_w_et_9_moins_w"] == 0.0
    successeurs = population["poids_des_successeurs"]
    assert (successeurs["3"], successeurs["6"]) == ([9], [0])
    assert (successeurs["4"], successeurs["5"]) == ([4], [0])


def test_automate_lineaire_complement_ne_change_rien(rapport):
    """Contrôle : quand la règle respecte la loi de groupe, Q est la partition P."""
    temoin = rapport["automate_xor"]
    assert temoin["q_egale_p"] is True
    assert temoin["effectivite_p"] == temoin["effectivite_q"] == 1.0
    assert temoin["distance_maximale_entre_classes"] == 0.0


def test_la_loi_de_groupe_change_les_distances(rapport):
    groupe = rapport["groupe"]
    classe_84 = groupe["classes_non_ponctuelles"][1]
    assert classe_84["taille"] == 84
    assert classe_84["a_soi_z512"] - classe_84["a_soi_xor"] > 0.9
    # Le complément vaut 511 - x : sous Z/512 aussi, P et Q gardent les mêmes distances.
    assert groupe["ecart_maximal_p_q_sous_z512"] == 0.0


def _approx(attendu):
    if isinstance(attendu, dict):
        return {k: _approx(v) for k, v in attendu.items()}
    if isinstance(attendu, list):
        return [_approx(v) for v in attendu]
    if isinstance(attendu, float):
        return pytest.approx(attendu, abs=1e-9)
    return attendu


def test_resultats_commites_rejouables(rapport):
    commite = json.loads(_RESULTATS.read_text(encoding="utf-8"))
    assert rapport == _approx(commite)
