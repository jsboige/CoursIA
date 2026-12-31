"""Tests de l'analyser du terrain 1 (#35130), à surprise appariée.

Les cas fabriqués sont déterministes : un contenu (la chute la plus drôle) par
paire, des lecteurs qui votent ce contenu, et des classements posés à la main.
"""

from __future__ import annotations

import pytest

from ict.humor_surprise_matched_gain import (
    ACCORD_A_GRANDE_TAILLE,
    ACCORD_DE_MARGE,
    NON_CONCLUANT,
    REFUTE,
    analyser,
    seuil,
)

N = 36
CONTENU = ["y1" if i % 2 == 0 else "y2" for i in range(N)]


def _inverse(choix, paires):
    return [("y2" if c == "y1" else "y1") if i in paires else c for i, c in enumerate(choix)]


def _cas(o1, o2, g35, g08, a35, a08, mots):
    """o1, o2 : par paire, un choix pour les 4 lecteurs, ou un quadruplet."""
    cas = []
    for i in range(len(g35)):
        par_ordre = []
        for choix in (o1[i], o2[i]):
            par_ordre.append(choix if isinstance(choix, tuple) else (choix,) * 4)
        lectures = [
            {"lecteur": f"L{j}", "famille": "F0" if j % 2 == 0 else "F1", "ordre": ordre,
             "choix": par_ordre[ordre - 1][j]}
            for j in range(4) for ordre in (1, 2)
        ]
        cas.append({
            "paire": f"P{i:02d}",
            "lectures": lectures,
            "gain_factuel": {"0.8b": g08[i], "35b-a3b": g35[i]},
            "surprise_seule": {"0.8b": a08[i], "35b-a3b": a35[i]},
            "mots_seuls": mots[i],
        })
    return cas


def _effet_vrai(n=N):
    """Le grand modèle suit le contenu (n - 4 accords), le petit 14, A et mots 12."""
    contenu = CONTENU[:n]
    g35 = _inverse(contenu, range(4))
    g08 = _inverse(contenu, range(14, n))
    faible = _inverse(contenu, range(12, n))
    return _cas(contenu, contenu, g35, g08, faible, faible, faible)


def test_seuil_exact_a_un_cote() -> None:
    assert seuil(36) == 24
    assert seuil(30) == 20
    assert seuil(24) == 17
    assert seuil(40) == 26
    assert seuil(1) is None


def test_effet_vrai_est_un_accord_a_grande_taille() -> None:
    r = analyser(_effet_vrai())
    assert r["verdict"] == ACCORD_A_GRANDE_TAILLE
    assert r["regle_primaire"]["passe"] is True
    assert r["accords"]["gain_factuel_35b-a3b"] == 32
    assert all(v["ok"] for v in r["conditions_nettes"].values())
    assert r["bruit_ordres"]["ok"] is True


def test_une_egalite_des_lecteurs_n_est_jamais_un_accord() -> None:
    cas = _effet_vrai()
    for paire in cas:
        for lecture in paire["lectures"]:
            if paire["paire"] in ("P04", "P06"):  # deux paires où le grand modèle s'accordait
                lecture["choix"] = "y1" if lecture["lecteur"] in ("L0", "L1") else "y2"
    r = analyser(cas, n_reechantillons=200)
    assert r["paires_departagees"] == N - 2
    assert r["accords"]["gain_factuel_35b-a3b"] == 32 - 2


def test_marge_partagee_sans_correspondance_echoue_aux_conditions_nettes() -> None:
    # Les lecteurs préfèrent y1 sur 30 paires ; le grand modèle aussi, mais sur
    # d'autres paires (24 accords), le petit a la marge opposée. Aucune
    # correspondance par paire : la redistribution garde ces mêmes marges.
    pref_y1 = set(range(30))
    o = ["y1" if i in pref_y1 else "y2" for i in range(N)]
    g35 = ["y1" if i in set(range(6, 36)) else "y2" for i in range(N)]
    opposes = ["y1" if i < 6 else "y2" for i in range(N)]
    r = analyser(_cas(o, o, g35, opposes, opposes, opposes, opposes))
    assert r["accords"]["gain_factuel_35b-a3b"] == 24
    assert r["accords"]["gain_factuel_0.8b"] == 12
    # La partie « compte » de la règle primaire est satisfaite par la marge seule.
    assert r["regle_primaire"]["seuil"] is True
    assert r["regle_primaire"]["ecart"] is True
    # Ce que la redistribution laisse dépasse le compte observé : rien de net.
    for nom, valeur in r["conditions_nettes"].items():
        assert valeur["ok"] is False, nom
    assert r["verdict"] != ACCORD_A_GRANDE_TAILLE


def test_la_marge_sans_depassement_net_rend_accord_de_marge() -> None:
    # La règle publiée passe sur ses cinq conditions, mais l'écart contre la
    # surprise seule (30 contre 28) ne dépasse pas ce que la redistribution
    # produit par hasard : verdict « accord de marge », jamais un succès.
    pref = ["y1"] * 24 + ["y2"] * 12
    g35 = ["y1"] * 24 + ["y2"] * 6 + ["y1"] * 6  # 30 accords
    g08 = ["y2"] * 36  # 12 accords
    a35 = ["y1"] * 24 + ["y2"] * 4 + ["y1"] * 8  # 28 accords
    r = analyser(_cas(pref, pref, g35, g08, a35, a35, ["y1"] * 36))
    assert r["regle_primaire"]["passe"] is True
    assert r["conditions_nettes"]["surprise_seule"]["ok"] is False
    assert r["verdict"] == ACCORD_DE_MARGE


def test_seconde_reponse_au_hasard_rend_non_concluant() -> None:
    # Premier ordre : le grand modèle suit le contenu des lecteurs. Second
    # ordre : chaque lecteur répond au hasard (deux y1, deux y2), donc sans avis.
    cas = _effet_vrai()
    for paire in cas:
        for lecture in paire["lectures"]:
            if lecture["ordre"] == 2:
                lecture["choix"] = "y1" if lecture["lecteur"] in ("L0", "L2") else "y2"
    r = analyser(cas)
    assert r["verdict"] == NON_CONCLUANT
    assert r["bruit_ordres"]["ok"] is False
    assert r["regle_primaire"]["passe"] is True


def test_un_temoin_surprise_seule_du_meme_niveau_refute() -> None:
    cas = _effet_vrai()
    for paire in cas:
        paire["surprise_seule"]["35b-a3b"] = paire["gain_factuel"]["35b-a3b"]
    r = analyser(cas)
    assert r["verdict"] == REFUTE
    assert r["regle_primaire"]["surprise_seule"] is False
    assert r["regle_primaire"]["passe"] is False


def test_les_mots_seuls_aussi_bons_refutent() -> None:
    cas = _effet_vrai()
    for paire in cas:
        paire["mots_seuls"] = paire["gain_factuel"]["35b-a3b"]
    r = analyser(cas)
    assert r["verdict"] == REFUTE
    assert r["regle_primaire"]["mots_seuls"] is False


def test_moins_de_36_paires_est_non_concluant() -> None:
    r = analyser(_effet_vrai(n=20), n_reechantillons=200)
    assert r["verdict"] == NON_CONCLUANT


def test_une_seule_famille_de_lecteurs_est_refusee() -> None:
    cas = _effet_vrai()
    for paire in cas:
        for lecture in paire["lectures"]:
            lecture["famille"] = "F0"
    with pytest.raises(ValueError):
        analyser(cas, n_reechantillons=200)


def test_un_lecteur_sans_second_ordre_est_refuse() -> None:
    cas = _effet_vrai()
    for paire in cas:
        paire["lectures"] = [
            lecture for lecture in paire["lectures"]
            if not (lecture["lecteur"] == "L3" and lecture["ordre"] == 2)
        ]
    with pytest.raises(ValueError):
        analyser(cas, n_reechantillons=200)


def test_des_lectures_qui_different_d_une_paire_a_l_autre_sont_refusees() -> None:
    cas = _effet_vrai()
    cas[3]["lectures"] = cas[3]["lectures"][:-1]
    with pytest.raises(ValueError):
        analyser(cas, n_reechantillons=200)


def test_un_classement_absent_est_refuse() -> None:
    cas = _effet_vrai()
    del cas[0]["mots_seuls"]
    with pytest.raises(ValueError):
        analyser(cas, n_reechantillons=200)
