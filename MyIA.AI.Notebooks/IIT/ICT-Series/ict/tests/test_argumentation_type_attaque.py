"""Témoins du terrain 2 (#35130) : graphes identiques et arbre de décision.

Les tests qui appellent Tweety sont sautés, avec la raison, là où l'organe
natif manque (il n'est pas versionné, cf. :mod:`ict.tweety_bridge`).
"""

from __future__ import annotations

import pytest

from ict.argumentation_type_attaque import (
    BASCULE_PREDITE,
    CLASSES,
    analyser,
    profil,
    seuil,
    verifier,
)
from ict.tweety_bridge import availability

_OK, _RAISON = availability()
natif = pytest.mark.skipif(not _OK, reason=f"Tweety indisponible : {_RAISON}")


@natif
@pytest.mark.parametrize("classe", sorted(CLASSES))
def test_classe_a_graphe_identique_et_etat_prevu(classe: str) -> None:
    assert verifier(classe) == []


@natif
@pytest.mark.parametrize(
    "forme, type_attaque",
    [("argumentee", "inference"), ("argumentee", "conclusion"),
     ("affirmee", "inference"), ("affirmee", "premisse")],
)
def test_temoin_de_meme_type(forme: str, type_attaque: str) -> None:
    assert verifier(f"temoin_meme_type:{forme}", (type_attaque, type_attaque)) == []


@natif
def test_table_des_bascules_conforme_a_tweety() -> None:
    for (forme, type_attaque), bascule in BASCULE_PREDITE.items():
        assert profil(type_attaque, forme, "toutes").these == ("tient" if bascule else "tombe")


@natif
def test_un_couple_hors_fiche_est_refuse_par_le_calcul() -> None:
    """Conclusion contre prémisse, objection argumentée : pas de graphe égal."""
    conclusion = profil("conclusion", "argumentee")
    premisse = profil("premisse", "argumentee")
    assert (conclusion.attaques, conclusion.these) != (premisse.attaques, premisse.these)


@pytest.mark.parametrize("n, k", [(24, 18), (22, 17), (20, 16), (16, 13), (4, None)])
def test_seuil(n: int, k) -> None:
    assert seuil(n) == k


def _cas() -> list:
    cas = [
        {"paire": f"IC{i}", "classe": "inference_conclusion",
         "types": {"a": "conclusion", "b": "inference"}}
        for i in range(12)
    ]
    cas += [
        {"paire": f"IP{i}", "classe": "inference_premisse",
         "types": {"a": "inference", "b": "premisse"}}
        for i in range(12)
    ]
    cas += [
        {"paire": f"T{i}", "classe": "temoin_regles",
         "types": {"a": "premisse", "b": "inference"}}
        for i in range(12)
    ]
    return cas


def _lectures(bascule, tombe_avant: bool = True) -> list:
    """8 lectures par dialogue et formulation ; ``bascule(paire, membre)`` en huitièmes."""
    lignes = []
    for paire in _cas():
        for membre in ("a", "b"):
            huitiemes = bascule(paire["paire"], membre)
            for formulation in ("F1", "F2"):
                for lecteur in range(8):
                    lignes.append(
                        {
                            "paire": paire["paire"],
                            "membre": membre,
                            "formulation": formulation,
                            "lecteur": f"L{lecteur}",
                            "avant": "tombe" if tombe_avant else "tient",
                            "apres": "tient" if lecteur < huitiemes else "tombe",
                        }
                    )
    return lignes


def _predit(paire: str) -> str:
    return "a" if paire.startswith("IC") else "b"


def _effet_net(paire: str, membre: str) -> int:
    if paire.startswith("T"):
        return 2
    return 6 if membre == _predit(paire) else 1


def _mots(choix) -> dict:
    return {p["paire"]: choix(p["paire"]) for p in _cas() if not p["paire"].startswith("T")}


def _mots_au_hasard(paire: str) -> str:
    """Un membre sur deux dans chaque classe : bon une fois sur deux."""
    return "a" if int(paire[2:]) % 2 else "b"


def test_effet_net_suit_le_type() -> None:
    res = analyser(_lectures(_effet_net), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "SUIT_LE_TYPE", res["raison"]
    assert res["par_formulation"]["F1"] == {
        "B": 24, "B_conditionnel": 24, "mots_seuls": 12, "graphe_nu": 0,
    }


def test_effet_a_l_envers_est_une_refutation() -> None:
    inverse = lambda p, m: 2 if p.startswith("T") else (1 if m == _predit(p) else 6)
    res = analyser(_lectures(inverse), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "REFUTE"


def test_des_mots_seuls_aussi_bons_refutent() -> None:
    res = analyser(_lectures(_effet_net), _cas(), _mots(_predit), n_reechantillons=500)
    assert res["verdict"] == "REFUTE"


def test_les_mots_seuls_sont_orientes_en_leur_faveur() -> None:
    contre = lambda p: "b" if _predit(p) == "a" else "a"
    res = analyser(_lectures(_effet_net), _cas(), _mots(contre), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["mots_seuls"] == 24


def test_une_these_qui_ne_tombe_pas_ne_conclut_rien() -> None:
    res = analyser(
        _lectures(_effet_net, tombe_avant=False), _cas(), _mots(_mots_au_hasard),
        n_reechantillons=500,
    )
    assert res["verdict"] == "NON_CONCLUANT"


def test_des_temoins_qui_bougent_bloquent_la_conclusion() -> None:
    bouge = lambda p, m: (8 if m == "a" else 0) if p.startswith("T") else _effet_net(p, m)
    res = analyser(_lectures(bouge), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "NON_CONCLUANT"
    assert res["temoins"]["ecart_moyen"] > res["temoins"]["p95_bruit"]


@pytest.mark.parametrize(
    "gardees",
    [
        lambda p: not p.startswith("T") or p in {f"T{i}" for i in range(5)},
        lambda p: p.startswith("T") or int(p[2:]) < 7,
    ],
    ids=["5_temoins", "14_paires_principales"],
)
def test_sous_un_plancher_on_ne_refute_pas(gardees) -> None:
    """Effet à l'envers mais cas trop peu nombreux : jamais un verdict négatif."""
    inverse = lambda p, m: 2 if p.startswith("T") else (1 if m == _predit(p) else 6)
    cas = [p for p in _cas() if gardees(p["paire"])]
    res = analyser(_lectures(inverse), cas, _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "NON_CONCLUANT", res["raison"]
    assert "au moins" in res["raison"]


def test_un_temoin_qui_ne_departage_pas_ne_compte_dans_aucun_sens() -> None:
    res = analyser(
        _lectures(_effet_net), _cas(), _mots(lambda p: "egal"), n_reechantillons=500
    )
    assert res["par_formulation"]["F1"]["mots_seuls"] == 0


def test_moins_de_huit_lectures_est_refuse() -> None:
    with pytest.raises(ValueError):
        analyser(_lectures(_effet_net)[1:], _cas(), _mots(_mots_au_hasard))


def test_huit_lectures_d_un_seul_lecteur_sont_refusees() -> None:
    lectures = [dict(ligne, lecteur="L0") for ligne in _lectures(_effet_net)]
    with pytest.raises(ValueError):
        analyser(lectures, _cas(), _mots(_mots_au_hasard))
