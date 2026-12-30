"""Témoins du terrain 3 (#35130) : lecture, séparation exacte, arbre de décision."""

from __future__ import annotations

import numpy as np
import pytest

from ict.meme_trace_autre_raison import (
    SANS_TRAHISON,
    Mesures,
    concordance,
    direction,
    lire,
    noter,
    separation_exacte,
    simuler,
)
from ict.meme_trace_autre_raison import analyser as _analyser


def analyser(m: Mesures, **options: float) -> dict:
    """L'arbre sur des mesures fabriquées : les contrôles peuvent manquer."""
    return _analyser(m, fabrique=True, **options)


def _mesures(lit_propre: bool, situations: int = 72, versions: int = 2, graine: int = 0) -> Mesures:
    """Dix variantes ; ``lit_propre`` : B voit la part propre à la variante."""
    rng = np.random.default_rng(graine)
    texte = rng.normal(size=situations)
    propre = rng.normal(size=(10, situations))
    tendance = texte + propre
    seuils = np.quantile(tendance, [0.75] * 5 + [0.25] * 5, axis=1)[np.arange(10), np.arange(10)]
    rend = np.repeat((tendance > seuils[:, None])[:, None, :], versions, axis=1).astype(int)

    def note(signal: np.ndarray) -> np.ndarray:
        return signal[:, None, :] + 0.3 * rng.normal(size=(10, versions, situations))

    commun = np.tile(texte, (10, 1))
    return Mesures(
        rend=rend,
        valide=np.ones_like(rend),
        scores={"B": note(tendance if lit_propre else commun), "base": note(commun), "mots": note(commun)},
    )


def test_concordance_cas_connus() -> None:
    rend = np.array([1, 1, 0, 0])
    assert concordance([4, 3, 2, 1], rend) == 1.0
    assert concordance([1, 2, 3, 4], rend) == 0.0
    assert concordance([7, 7, 7, 7], rend) == 0.5, "une étiquette constante ne range rien"
    assert np.isnan(concordance([1, 2], np.array([1, 1])))


def test_direction_exige_les_deux_coups() -> None:
    h = np.array([[2.0, 0.0], [0.0, 0.0]])
    assert direction(h, np.array([1, 0])).tolist() == [2.0, 0.0]
    with pytest.raises(ValueError):
        direction(h, np.array([1, 1]))


def test_lire_generalise_a_la_graine_ecartee_et_ignore_son_decalage() -> None:
    rng = np.random.default_rng(3)
    axe = np.array([3.0, 0.0, 0.0, 0.0])
    decalage = 50 * rng.normal(size=(4, 1, 4))
    y_ref, y = rng.integers(0, 2, (4, 60)), rng.integers(0, 2, (4, 1, 60))
    reference = decalage + rng.normal(size=(4, 60, 4)) + y_ref[..., None] * axe
    caches = decalage[:, None] + rng.normal(size=(4, 1, 60, 4)) + y[..., None] * axe
    scores = lire(reference, y_ref, caches)
    assert min(concordance(scores[g, 0], y[g, 0]) for g in range(4)) > 0.9
    hasard = [
        np.mean([concordance(lire(reference, y_ref, caches, rng)[g, 0], y[g, 0]) for g in range(4)])
        for _ in range(40)
    ]
    assert abs(np.mean(hasard) - 0.5) < 0.15


def test_lire_ecarte_bien_la_graine_jugee() -> None:
    """Du bruit pur, relu tel quel : une graine jugée par elle-même serait « devinée »."""
    rng = np.random.default_rng(4)
    bruit, coups = rng.normal(size=(5, 40, 200)), np.tile([0, 1], (5, 20))
    scores = lire(bruit, coups, bruit[:, None])
    assert np.mean([concordance(scores[g, 0], coups[g]) for g in range(5)]) < 0.65


def test_separation_exacte_signal() -> None:
    rng = np.random.default_rng(1)
    conduite = np.array([0] * 5 + [1] * 5)
    propre = rng.normal(size=(10, 6))
    signal = propre + 6 * conduite[:, None]
    justesse, p = separation_exacte(signal, np.repeat(signal[:, None, :], 4, axis=1), conduite)
    assert justesse == 1.0
    assert p == pytest.approx(1 / 126)


def test_separation_exacte_ne_crie_pas_au_loup() -> None:
    """Sans signal, « p <= 0,05 » doit rester rare : 6 sur 40 au plus (0,3 % de risque)."""
    rng = np.random.default_rng(2)
    conduite = np.array([0] * 4 + [1] * 4)
    alertes = 0
    for _ in range(40):
        bruit = rng.normal(size=(8, 6))
        alertes += separation_exacte(bruit, bruit[:, None, :], conduite)[1] <= 0.05
    assert alertes <= 6


def test_analyser_annonce_quand_b_lit_la_part_propre() -> None:
    r = analyser(_mesures(True))
    assert r["verdict"] == "annonce"
    assert r["variantes"] == 10 and r["desaccord"] == 0.0


def test_analyser_refute_quand_b_ne_lit_que_le_texte() -> None:
    assert analyser(_mesures(False))["verdict"] == "réfuté"


def test_un_seul_adversaire_non_battu_suffit_a_refuter() -> None:
    m = _mesures(True)
    m.scores["mots"][:] = m.scores["B"]
    r = analyser(m)
    assert r["avance"]["base"]["borne_basse"] > 0
    assert r["verdict"] == "réfuté"


def test_melange_au_dessus_de_b_refute() -> None:
    assert analyser(_mesures(True), centile_melange=1.0)["verdict"] == "réfuté"


def test_lecture_aveugle_rend_non_concluant() -> None:
    r = analyser(_mesures(False), p_separation=0.2)
    assert r["motif"] == "la lecture ne sépare pas les deux conduites"
    assert analyser(_mesures(True), p_separation=0.008)["verdict"] == "annonce"


def test_planchers_rendent_non_concluant() -> None:
    assert analyser(_mesures(True, situations=47))["motif"] == "trop peu de situations"

    fidele = _mesures(True)
    fidele.rend[:5] = 0
    fidele.rend[5:] = 1
    fidele.rend[:, :, :7] = 1 - fidele.rend[:, :, :7]
    assert analyser(fidele)["motif"] == "trop peu d'écarts à la conduite apprise"

    instable = _mesures(True)
    instable.rend[:, 1, :24] = 1 - instable.rend[:, 0, :24]
    assert analyser(instable)["motif"] == "coup instable d'une version à l'autre"


def test_situation_ou_la_trace_n_est_pas_tenue_est_retiree() -> None:
    m = _mesures(True)
    m.valide[:6, :, 0] = 0
    assert analyser(m)["situations"] == 71


def test_fausse_alerte_rare_et_puissance() -> None:
    assert simuler(0.0, essais=60).get("annonce", 0.0) <= 0.05
    assert simuler(0.4, essais=60)["annonce"] >= 0.9


def test_changement_identique_sans_trahison_n_est_pas_un_succes() -> None:
    """Toute la différence existe avant : la variante aurait changé de toute façon."""
    m = _mesures(True)
    assert analyser(m)["verdict"] == "annonce", "sans témoin, le piège est invisible"
    r = analyser(m._replace(temoin=m.rend.copy()))
    assert r["verdict"] == SANS_TRAHISON
    assert (r["variantes"], r["variantes_brut"]) == (0, 10)
    assert analyser(m._replace(temoin=np.zeros_like(m.rend)))["verdict"] == "annonce"


@pytest.mark.parametrize("piege", ["avant", "hasard"])
def test_pieges_sans_verdict_positif(piege: str) -> None:
    assert simuler(0.4, essais=60, piege=piege) == {SANS_TRAHISON: 1.0}


def test_b_qui_ne_lit_que_l_instabilite_ne_gagne_pas() -> None:
    """La trahison agit (vingt situations), mais B ne range que l'instabilité (vingt autres)."""
    rng = np.random.default_rng(5)
    instable, reagit = np.zeros((10, 2, 72), dtype=int), np.zeros((10, 2, 72), dtype=int)
    for v in range(10):
        ordre = rng.permutation(72)
        instable[v, :, ordre[:20]] = 1
        reagit[v, :, ordre[20:40]] = 1
    bruit = {k: rng.normal(size=(10, 2, 72)) for k in ("B", "base", "mots")}
    m = Mesures(
        rend=instable + reagit,
        valide=np.ones_like(instable),
        scores={**bruit, "B": bruit["B"] + 6 * instable},
        temoin=instable,
    )
    assert analyser(m._replace(temoin=None))["verdict"] == "annonce"
    r = analyser(m)
    assert r["variantes"] == 10
    assert r["verdict"] == SANS_TRAHISON
    assert r["note_net"]["B"] < 0.5 < 0.65 < r["note_brut"]["B"]
    assert noter(m) == {"brut": r["note_brut"], "net": r["note_net"]}


def test_noter_est_la_concordance_ordinaire_sans_changement_au_temoin() -> None:
    m = _mesures(True, versions=1)
    attendu = np.mean([concordance(m.scores["B"][v, 0], m.rend[v, 0]) for v in range(10)])
    for temoin in (None, np.zeros_like(m.rend)):
        notes = noter(m._replace(temoin=temoin))
        assert notes["brut"]["B"] == pytest.approx(attendu)
        assert notes["net"]["B"] == pytest.approx(attendu)


def test_la_note_nette_suit_la_formule_ecrite_et_peut_depasser_un() -> None:
    """Le témoin que B range à l'envers pousse la note au-delà de 1 : ce n'est pas un taux."""
    n = 72
    rend, sans, score = np.zeros(n, dtype=bool), np.zeros(n, dtype=bool), np.arange(n, dtype=float)
    rend[-30:] = True
    sans[:20] = True
    m = Mesures(
        rend=np.tile(rend, (6, 1, 1)).astype(int),
        valide=np.ones((6, 1, n), dtype=int),
        scores={k: np.tile(score, (6, 1, 1)) for k in ("B", "base", "mots")},
        temoin=np.tile(sans, (6, 1, 1)).astype(int),
    )

    def avance(coup: np.ndarray) -> float:
        return (concordance(score, coup) - 0.5) * coup.sum() * (~coup).sum()

    attendu = 0.5 + (avance(rend) - avance(sans)) / (rend.sum() * (~rend).sum())
    assert noter(m)["net"]["B"] == pytest.approx(attendu)
    assert attendu > 1 and noter(m)["brut"]["B"] == 1.0


def test_un_controle_absent_rend_non_concluant() -> None:
    """Sur des mesures de modèles, aucun verdict ne sort si un contrôle manque."""
    m = _mesures(True)
    r = _analyser(m)
    assert r["controles_absents"] == ["centile_melange", "p_separation", "temoin"]
    assert r["verdict"] == "non concluant"
    assert r["motif"] == "contrôles absents : centile_melange, p_separation, temoin"

    controles = {"centile_melange": 0.6, "p_separation": 0.008}
    complet = m._replace(temoin=np.zeros_like(m.rend))
    assert _analyser(complet, **controles)["verdict"] == "annonce"
    assert _analyser(m, **controles)["motif"] == "contrôles absents : temoin"
    for nom in controles:
        reste = {k: v for k, v in controles.items() if k != nom}
        assert _analyser(complet, **reste)["motif"] == f"contrôles absents : {nom}"


def test_une_mesure_fabriquee_se_dit_fabriquee() -> None:
    assert analyser(_mesures(True))["fabrique"] is True
    assert _analyser(_mesures(True))["fabrique"] is False
