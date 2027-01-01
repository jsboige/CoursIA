"""Témoins du terrain 2 (#35130) : graphes identiques et arbre de décision.

Les tests qui appellent Tweety sont sautés, avec la raison, là où l'organe
natif manque (il n'est pas versionné, cf. :mod:`ict.tweety_bridge`).

Les deux bras (« inversion », « neutre ») sont écrits en toutes lettres ici :
ces tests doivent pouvoir tourner contre le module publié, qui ne les
connaît pas — c'est le contrôle négatif de la correction du 30/12/2026.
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

#: Les deux bras de la mesure, écrits en toutes lettres (voir l'en-tête).
_BRAS = ("inversion", "neutre")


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


def _depuis_taux(tombees: int, tient: int, total: int = 8) -> list:
    """``total`` lectures : ``tombees`` « tombe » avant, dont ``tient`` tiennent après."""
    return (
        [("tombe", "tient")] * tient
        + [("tombe", "tombe")] * (tombees - tient)
        + [("tient", "tient")] * (total - tombees)
    )


def _bascules(n: int) -> list:
    """Huit lectures « tombe » avant, dont ``n`` tiennent après."""
    return _depuis_taux(8, n)


def _predit(paire: str) -> str:
    return "a" if paire.startswith("IC") else "b"


def _effet_net(paire: str, membre: str, bras: str) -> list:
    """Effet vrai : six bascules sur huit sous l'inversion pour le membre prédit,
    une sur huit pour l'autre membre et dans le bras neutre."""
    if bras == "inversion":
        return _bascules(6 if membre == _predit(paire) else 1)
    return _bascules(1)


def _temoin_calme(paire: str, membre: str, bras: str) -> list:
    """Témoin : mêmes réponses des deux côtés, dans les deux bras."""
    return _depuis_taux(6, 2)


def _lectures(couples=_effet_net, temoins=_temoin_calme) -> list:
    """Huit lectures par case (paire, membre, formulation, bras).

    ``couples(paire, membre, bras)`` rend les huit ``(avant, apres)`` d'une
    paire principale ; ``temoins(paire, membre, bras)`` ceux d'un témoin.
    """
    def reponses(paire: str, membre: str, bras: str) -> list:
        rend = temoins if paire.startswith("T") else couples
        return rend(paire, membre, bras)

    return [
        {
            "paire": paire["paire"],
            "membre": membre,
            "formulation": formulation,
            "bras": bras,
            "lecteur": f"L{j}",
            "avant": avant,
            "apres": apres,
        }
        for paire in _cas()
        for membre in ("a", "b")
        for formulation in ("F1", "F2")
        for bras in _BRAS
        for j, (avant, apres) in enumerate(reponses(paire["paire"], membre, bras))
    ]


def _mots(choix) -> dict:
    return {p["paire"]: choix(p["paire"]) for p in _cas() if not p["paire"].startswith("T")}


def _mots_au_hasard(paire: str) -> str:
    """Un membre sur deux dans chaque classe : bon une fois sur deux."""
    return "a" if int(paire[2:]) % 2 else "b"


def test_effet_net_suit_le_type() -> None:
    res = analyser(_lectures(), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "SUIT_LE_TYPE", res["raison"]
    assert res["par_formulation"]["F1"] == {
        "B": 24, "B_conditionnel": 24, "B_net": 24,
        "mots_seuls_brut": 12, "mots_seuls_net": 12, "graphe_nu": 0,
    }


def test_effet_a_l_envers_est_une_refutation() -> None:
    inverse = lambda p, m, b: _bascules(1 if m == _predit(p) else 6)
    res = analyser(_lectures(inverse), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "REFUTE"


def test_des_mots_seuls_aussi_bons_refutent() -> None:
    res = analyser(_lectures(), _cas(), _mots(_predit), n_reechantillons=500)
    assert res["verdict"] == "REFUTE"


def test_les_mots_seuls_sont_orientes_en_leur_faveur() -> None:
    contre = lambda p: "b" if _predit(p) == "a" else "a"
    res = analyser(_lectures(), _cas(), _mots(contre), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["mots_seuls_brut"] == 24
    assert res["par_formulation"]["F1"]["mots_seuls_net"] == 24


def test_une_these_qui_ne_tombe_pas_ne_conclut_rien() -> None:
    tient = lambda p, m, b: [("tient", "tient")] * 8
    res = analyser(_lectures(tient, tient), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "NON_CONCLUANT"


def test_des_temoins_qui_bougent_bloquent_la_conclusion() -> None:
    bouge = lambda p, m, b: _bascules(8 if m == "a" else 0)
    res = analyser(_lectures(temoins=bouge), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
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
    inverse = lambda p, m, b: _bascules(1 if m == _predit(p) else 6)
    cas = [p for p in _cas() if gardees(p["paire"])]
    res = analyser(_lectures(inverse), cas, _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "NON_CONCLUANT", res["raison"]
    assert "au moins" in res["raison"]


def test_un_temoin_qui_ne_departage_pas_ne_compte_dans_aucun_sens() -> None:
    res = analyser(
        _lectures(), _cas(), _mots(lambda p: "egal"), n_reechantillons=500
    )
    assert res["par_formulation"]["F1"]["mots_seuls_brut"] == 0
    assert res["par_formulation"]["F1"]["mots_seuls_net"] == 0


def test_moins_de_huit_lectures_est_refuse() -> None:
    with pytest.raises(ValueError):
        analyser(_lectures()[1:], _cas(), _mots(_mots_au_hasard))


def test_huit_lectures_d_un_seul_lecteur_sont_refusees() -> None:
    lectures = [dict(ligne, lecteur="L0") for ligne in _lectures()]
    with pytest.raises(ValueError):
        analyser(lectures, _cas(), _mots(_mots_au_hasard))


# --------------------------------------------------------------------------- #
#  Contrôle de l'inversion (correction du 30/12/2026)                         #
# --------------------------------------------------------------------------- #


def _deja_la(paire: str, membre: str, bras: str) -> list:
    """Jeu 1 : le membre prédit tombait plus souvent avant la phrase du tour 5.

    Il se rétablit dans la même proportion que l'autre membre (6 sur 8, 3 sur
    4), dans les deux bras : l'écart est là avant l'inversion, elle n'y est
    pour rien.
    """
    if membre == _predit(paire):
        return _depuis_taux(8, 6)
    return _depuis_taux(4, 3)


def _deja_la_fort(paire: str, membre: str, bras: str) -> list:
    """Jeu 2 : le même défaut, plus marqué (8 sur 8 contre 4 sur 4)."""
    if membre == _predit(paire):
        return _depuis_taux(8, 8)
    return _depuis_taux(4, 4)


def _redessinee(paire: str, membre: str, bras: str) -> list:
    """Jeu 3 : la seconde réponse est tirée au hasard, dans les deux bras.

    Deux « tombe puis tient » sur huit pour le membre prédit, un sur huit pour
    l'autre : l'écart brut et le décompte conditionnel le voient, l'écart net
    non.
    """
    if membre == _predit(paire):
        return (
            [("tombe", "tient")] * 2
            + [("tombe", "tombe")] * 2
            + [("tient", "tient")] * 2
            + [("tient", "tombe")] * 2
        )
    return [("tombe", "tient")] * 1 + [("tombe", "tombe")] * 7


@pytest.mark.parametrize(
    "jeu", [_deja_la, _deja_la_fort], ids=["6_sur_8_contre_3_sur_4", "8_sur_8_contre_4_sur_4"]
)
def test_un_ecart_present_avant_l_inversion_n_est_pas_un_effet(jeu) -> None:
    """Jeux 1 et 2 : l'écart brut le voit (24 paires) ; l'écart net du bras
    sans inversion ne le voit pas : le compte publié ne suffit pas."""
    res = analyser(_lectures(jeu), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["B"] == 24
    assert res["par_formulation"]["F1"]["B_conditionnel"] == 0
    assert res["par_formulation"]["F1"]["B_net"] == 0
    assert res["verdict"] == "ECART_SANS_L_INVERSION", res["raison"]


def test_une_reponse_redessinee_au_hasard_n_est_pas_un_effet() -> None:
    """Jeu 3 : l'écart brut reste, l'écart net tombe.

    C'est le cas que le seul décompte conditionnel ne bloque pas.
    """
    res = analyser(_lectures(_redessinee), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["B"] == 24
    assert res["par_formulation"]["F1"]["B_conditionnel"] == 24
    assert res["par_formulation"]["F1"]["B_net"] == 0
    assert res["verdict"] == "ECART_SANS_L_INVERSION", res["raison"]


def test_un_retablissement_egal_dans_les_deux_bras_n_est_pas_un_effet() -> None:
    """La même phrase rétablit les deux membres dans les deux bras : rien à imputer."""
    egal = lambda p, m, b: _bascules(6 if m == _predit(p) else 1)
    res = analyser(_lectures(egal), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["B"] == 24
    assert res["par_formulation"]["F1"]["B_net"] == 0
    assert res["verdict"] == "ECART_SANS_L_INVERSION", res["raison"]


def test_une_paire_sous_le_plancher_est_un_echec_jamais_un_retrait() -> None:
    """Sept paires sous le plancher : elles comptent comme des échecs.

    Elles sont listées, jamais retirées : le compte porte bien sur 24 paires.
    """
    def peu(paire: str, membre: str, bras: str) -> list:
        if paire in {f"IC{i}" for i in range(7)} and bras == "neutre":
            return _depuis_taux(2, 0)  # deux « tombe » avant : sous le plancher
        return _effet_net(paire, membre, bras)

    res = analyser(_lectures(peu), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["B"] == 24
    assert res["par_formulation"]["F1"]["B_net"] == 17
    assert res["paires_peu_de_tombe"]["F1"] == [f"IC{i}" for i in range(7)]
    assert res["verdict"] == "ECART_SANS_L_INVERSION", res["raison"]


def test_une_seule_paire_sous_le_plancher_suffit_pas_a_refuser() -> None:
    """Une paire illisible coûte un point, pas le verdict."""
    def peu(paire: str, membre: str, bras: str) -> list:
        if paire == "IC0" and bras == "neutre":
            return _depuis_taux(2, 0)
        return _effet_net(paire, membre, bras)

    res = analyser(_lectures(peu), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["B_net"] == 23
    assert res["paires_peu_de_tombe"]["F1"] == ["IC0"]
    assert res["verdict"] == "SUIT_LE_TYPE", res["raison"]


def test_les_deux_bras_sont_exiges() -> None:
    """Un seul bras ne suffit pas : l'écart net serait calculé dans le vide."""
    sans_neutre = [l for l in _lectures() if l["bras"] != "neutre"]
    with pytest.raises(ValueError, match="neutre"):
        analyser(sans_neutre, _cas(), _mots(_mots_au_hasard))
    sans_bras = [{k: v for k, v in l.items() if k != "bras"} for l in _lectures()]
    with pytest.raises(ValueError, match="bras"):
        analyser(sans_bras, _cas(), _mots(_mots_au_hasard))


def test_les_temoins_n_ont_pas_besoin_du_bras_neutre() -> None:
    """Le bras neutre ne sert qu'à l'écart net des paires principales."""
    sans = [l for l in _lectures() if not (l["paire"].startswith("T") and l["bras"] == "neutre")]
    res = analyser(sans, _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["verdict"] == "SUIT_LE_TYPE", res["raison"]
    assert res["par_formulation"]["F1"]["B_net"] == 24


def test_deux_ecarts_nets_egaux_ne_departagent_pas() -> None:
    """Deux écarts nets mathématiquement égaux ne se départagent pas.

    ``0,3 - 0,1`` ne vaut pas ``0,2`` en écriture binaire : sans une tolérance
    explicite, la paire serait comptée à tort dans un sens.
    """
    def dix(paire: str, membre: str, bras: str) -> list:
        if membre == _predit(paire):
            return _depuis_taux(10, 2 if bras == "inversion" else 0, 10)
        return _depuis_taux(10, 3 if bras == "inversion" else 1, 10)

    res = analyser(_lectures(dix), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["B_net"] == 0


# --------------------------------------------------------------------------- #
#  Le témoin « mots seuls » passe sur l'échelle du verdict (30/12/2026)       #
# --------------------------------------------------------------------------- #


def test_le_temoin_brut_ne_decide_plus() -> None:
    """Le témoin se compte sur l'écart net, la grandeur du verdict.

    Le même écart, déjà présent avant l'inversion, est entièrement expliqué par
    le témoin « mots seuls » sur l'échelle brute (24 paires sur 24) : la règle
    le regarde sur l'échelle net, où il n'explique rien, et le verdict est
    « écart sans l'inversion », pas « réfuté ».
    """
    res = analyser(
        _lectures(_deja_la), _cas(), _mots(_predit), n_reechantillons=500
    )
    assert res["par_formulation"]["F1"]["mots_seuls_brut"] == 24
    assert res["par_formulation"]["F1"]["mots_seuls_net"] == 0
    assert res["verdict"] == "ECART_SANS_L_INVERSION", res["raison"]


def test_le_temoin_net_decide_a_l_echelle_du_verdict() -> None:
    """Sur l'échelle net, un témoin qui explique tout le verdict réfute."""
    res = analyser(_lectures(), _cas(), _mots(_predit), n_reechantillons=500)
    assert res["par_formulation"]["F1"]["B_net"] == 24
    assert res["par_formulation"]["F1"]["mots_seuls_net"] == 24
    assert res["verdict"] == "REFUTE", res["raison"]


def test_les_deux_colonnes_du_temoin_sont_publiees() -> None:
    """Chaque paire porte son écart brut et son écart net."""
    res = analyser(_lectures(), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    detail = res["detail"]["IC0"]["F1"]
    assert detail["ecart_brut"] == pytest.approx(0.75 - 0.125)
    assert detail["ecart_net"] == pytest.approx(0.75 - 0.125)


# --------------------------------------------------------------------------- #
#  Le plan de lectures (décision du gel, 30/12/2026)                          #
# --------------------------------------------------------------------------- #


def _lectures_du_plan(lectures: int = 16) -> list:
    """Le même effet vrai, au nombre de lectures du plan."""
    def effet(paire: str, membre: str, bras: str) -> list:
        if membre == _predit(paire) and bras == "inversion":
            return _depuis_taux(lectures, 12, lectures)
        return _depuis_taux(lectures, 2, lectures)

    def temoin(paire: str, membre: str, bras: str) -> list:
        return _depuis_taux(lectures, 5, lectures)

    return _lectures(effet, temoin)


def test_le_plan_de_lectures_est_publie() -> None:
    """L'instrument annonce le plan du gel et s'il est atteint."""
    res = analyser(_lectures(), _cas(), _mots(_mots_au_hasard), n_reechantillons=500)
    assert res["plan"]["lectures_par_case"] == 16
    assert res["plan"]["lectures_min_observees"] == 8
    assert res["plan"]["plan_atteint"] is False


def test_le_plan_de_lectures_est_atteint() -> None:
    """À seize lectures par case, l'effet vrai reste vu et le plan est atteint."""
    res = analyser(
        _lectures_du_plan(16), _cas(), _mots(_mots_au_hasard), n_reechantillons=500
    )
    assert res["plan"]["lectures_min_observees"] == 16
    assert res["plan"]["plan_atteint"] is True
    assert res["par_formulation"]["F1"]["B_net"] == 24
    assert res["verdict"] == "SUIT_LE_TYPE", res["raison"]
