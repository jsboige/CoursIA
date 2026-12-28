"""Temoin de l'axe 3 (#20300) pour ICT-38 -- la self-location sur des modeles pre-entraines.

Ce test est le temoin du harnais `ict38_axe3_non_jouet.py`. Il verifie, sans
telecharger de modele, les proprietes sur lesquelles les verdicts reposent :

  - le banc : la reference est retrouvee par un oracle qui ne lit que la
    sequence, et la position de la requete ne la donne pas ;
  - les donneurs : l'apparie garde le contexte, l'autre change de contexte et de
    reference ;
  - les lectures (sonde, tete, taux d'echange) sur des entrees dont la reponse
    est connue par construction ;
  - l'echange de residus sur un GPT-2 minuscule non entraine : l'auto-echange
    ne change rien, et l'echange a la derniere couche rend la sortie du donneur ;
  - le verdict publie, rederive des mesures par graine.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("torch")

RACINE = Path(__file__).resolve().parents[2]
SERIE = RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series"
HARNESS = SERIE / "scripts" / "ict38_axe3_non_jouet.py"
ARTEFACT = SERIE / "results" / "ict38" / "axe3_non_jouet.json"


def _charger():
    """Charge le harnais depuis son fichier (il n'est pas un paquet installe)."""
    spec = importlib.util.spec_from_file_location("ict38_axe3_non_jouet", HARNESS)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


H = _charger()
IDS = list(range(10, 1010))
BOS = 1


def _banc(n: int = 200, graine: int = 4242) -> dict:
    return H.generer(np.random.default_rng(graine), IDS, BOS, n)


def test_l_oracle_retrouve_la_reference_depuis_la_seule_sequence():
    banc = _banc()
    assert np.array_equal(H.oracle(banc["jetons"]), banc["reference"])
    lignes = np.arange(len(banc["k"]))
    assert np.array_equal(banc["cible"], banc["contextes"][lignes, banc["reference"]])


def test_la_position_de_la_requete_ne_donne_pas_la_reference():
    """La requete occupe toujours les memes positions ; la reference varie."""
    banc = _banc()
    assert banc["jetons"].shape[1] == 1 + H.N_CONTEXTE + H.N_REQUETE
    assert len(set(banc["reference"].tolist())) == H.N_CONTEXTE - H.N_REQUETE


def test_l_oracle_refuse_une_requete_absente_du_contexte():
    banc = _banc(4)
    jetons = banc["jetons"].copy()
    jetons[0, -1] = 5  # token hors vocabulaire : la requete n'est plus dans le contexte
    with pytest.raises(ValueError):
        H.oracle(jetons)


def test_les_donneurs_separent_reference_et_reponse():
    banc = _banc()
    lignes = np.arange(60)
    don = H.donneurs(np.random.default_rng(7), banc, lignes, BOS)
    assert np.array_equal(don["apparie"][:, 1:1 + H.N_CONTEXTE], banc["contextes"][lignes])
    assert np.all(don["k_apparie"] != banc["k"][lignes])
    assert np.all(don["indice_autre"] != lignes)
    assert np.all(banc["reference"][don["indice_autre"]] != banc["reference"][lignes])


def test_le_decoupage_est_disjoint_et_refuse_une_autre_taille():
    total = H.N_AJUSTE + H.N_CHOIX + H.N_MESURE
    ajuste, choix, mesure = H.decoupage(total)
    assert len(set(ajuste) | set(choix) | set(mesure)) == total
    assert (len(ajuste), len(choix), len(mesure)) == (H.N_AJUSTE, H.N_CHOIX, H.N_MESURE)
    with pytest.raises(ValueError):
        H.decoupage(total - 1)


def test_la_sonde_trouve_la_couche_qui_porte_la_classe():
    """Couche 1 = classe en clair ; les couches 0 et 2 sont du bruit."""
    rng = np.random.default_rng(4242)
    classes = rng.integers(0, 4, size=600)
    bruit = [rng.standard_normal((600, 8)) for _ in range(3)]
    bruit[1][:, :4] += 6.0 * np.eye(4)[classes]
    ajuste, choix, mesure = np.arange(300), np.arange(300, 400), np.arange(400, 600)
    res = H.sonder(bruit, classes, ajuste, choix, mesure, rng=np.random.default_rng(1))
    assert res["couche"] == 1, res
    assert res["mesure"] >= 0.95, res
    assert res["melange"] <= 0.45, "le plancher des etiquettes melangees reste au hasard"


def test_la_meilleure_tete_est_celle_qui_designe_la_reference():
    rng = np.random.default_rng(4242)
    reference = rng.integers(0, H.N_CONTEXTE, size=200)
    attention = rng.random((200, 3, 2, H.N_CONTEXTE))
    attention[np.arange(200), 2, 1, reference] += 10.0
    res = H.meilleure_tete(attention, reference, np.arange(100), np.arange(100, 200))
    assert (res["couche"], res["tete"]) == (2, 1)
    assert res["mesure"] == 1.0


def test_le_taux_d_echange_distingue_reference_et_reponse_du_donneur():
    """Une sortie construite pour porter la reference du donneur est comptee comme telle."""
    banc = _banc()
    lignes = np.arange(80)
    don = H.donneurs(np.random.default_rng(7), banc, lignes, BOS)
    rang = np.arange(len(lignes))
    contextes = banc["contextes"][lignes]
    porte_la_reference = contextes[rang, banc["reference"][don["indice_autre"]]]
    propre = banc["cible"][lignes]
    res = H.taux_echange(
        {"propre": propre, "apparie": [propre], "auto": [propre],
         "autre": [porte_la_reference]},
        banc, lignes, don)
    assert res["reference_du_donneur"] == [1.0]
    assert res["auto_identique"] == [1.0]
    assert res["reponse_du_donneur"][0] < 0.1


def test_l_echange_de_residus_sur_un_gpt2_minuscule():
    """Deux controles sur l'instrument : auto-echange neutre, derniere couche causale."""
    torch = pytest.importorskip("torch")
    transformers = pytest.importorskip("transformers")
    torch.manual_seed(0)
    config = transformers.GPT2Config(vocab_size=1100, n_positions=32, n_embd=32,
                                     n_layer=2, n_head=2)
    modele = transformers.GPT2LMHeadModel(config).eval()
    banc = _banc(24)
    hotes, donneur = banc["jetons"][:12], banc["jetons"][12:]
    sorties = H.echanger(modele, hotes, {
        "auto": H.passer(modele, hotes)["residus"],
        "autre": H.passer(modele, donneur)["residus"],
    })
    assert sorties["ecart_cache_max"] < 1e-3
    for couche in sorties["auto"]:
        assert np.array_equal(couche, sorties["propre"])
    assert np.array_equal(sorties["autre"][-1], H.passer(modele, donneur)["prediction"])


def _graine(exactitude: float, ecart: float) -> dict:
    lecture = {"exactitude": exactitude,
               "sonde": {"mesure": 0.30 + ecart, "melange": 0.30},
               "tete": {"mesure": 0.40 + ecart}}
    nu = {"exactitude": 0.0, "sonde": {"mesure": 0.20}, "tete": {"mesure": 0.40}}
    return {"lectures": {"entraine": lecture, "non_entraine": nu},
            "reference_portee": {"ecart": ecart}}


def test_un_banc_non_resolu_rend_tout_inconclusif():
    verdicts = H.juger([_graine(0.95, 0.5), _graine(0.5, 0.5)])
    assert {verdicts[c] for c in ("banc", "sonde", "tete", "reference_portee")} == {"INCONCLUSIVE"}


def test_une_seule_graine_sous_la_marge_suffit_a_refuser():
    assert H.juger([_graine(0.9, 0.5), _graine(0.9, 0.4)])["sonde"] == "SUPPORTED"
    verdicts = H.juger([_graine(0.9, 0.5), _graine(0.9, 0.1)])
    assert verdicts["sonde"] == verdicts["tete"] == verdicts["reference_portee"] == "NOT_SUPPORTED"


def test_le_verdict_publie_se_rederive_de_ses_mesures():
    publie = json.loads(ARTEFACT.read_text(encoding="utf-8"))
    assert sorted(publie["modeles"]) == sorted(H.MODELES)
    for nom, modele in publie["modeles"].items():
        assert [g["graine"] for g in modele["graines"]] == list(H.GRAINES), nom
        assert H.juger(modele["graines"]) == modele["verdicts"], nom
        for graine in modele["graines"]:
            echange = graine["echange_mesure"]
            assert all(v == 1.0 for v in echange["auto_identique"]), (nom, graine["graine"])
    assert publie["seuils"] == {"exactitude_min": H.EXACTITUDE_MIN, "marge": H.MARGE}
