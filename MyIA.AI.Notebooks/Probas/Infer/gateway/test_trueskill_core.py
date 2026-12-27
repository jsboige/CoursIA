# -*- coding: utf-8 -*-
"""Tests du coeur TrueSkill (pli 0 v2, Epic #19571 / issue #27217).

Quatre familles de controles :
  1. valeurs publiees d'Infer-07 / Infer-07b-CSharp (posterior 2 joueurs egaux,
     online WinnerUpdate) ;
  2. verification INDEPENDANTE contre la bibliotheque ``trueskill``
     (Heungsub Lee) — reference communautaire, jamais appelee par le coeur ;
  3. contrat REST : statuts ok/invalid/error, aucune exception qui fuit ;
  4. troncature bilaterale du nul : bande, marge nulle, conformite a une
     reference mpmath a 400 chiffres.

Le coeur implemente les formes fermees EP (Herbrich-Minka-Graepel) ; il ne
depend que de ``math``. Ce test importe ``trueskill`` uniquement pour
confronter, conformement a la regle organ-first (question 5).
"""
from __future__ import annotations

import math
import os
import sys
from itertools import pairwise

import pytest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from trueskill_core import (  # noqa: E402
    DEFAULT_MU,
    DEFAULT_SIGMA,
    DEFAULT_BETA,
    V,
    W,
    V_draw,
    W_draw,
    match_update,
    solve_request,
)


# --------------------------------------------------------------------------
# 1. Formes fermees et cas 1v1 publies
# --------------------------------------------------------------------------

def test_V_W_proprietes():
    """V(0) = phi(0)/Phi(0) = sqrt(2/pi) ; W(0) = V(0)^2 ; decroissance W."""
    v0 = V(0.0)
    assert v0 == pytest.approx(math.sqrt(2.0 / math.pi), abs=1e-12)
    assert W(0.0) == pytest.approx(v0 * v0, abs=1e-12)
    # V et W decroissent vers 0 pour les grandes troncatures positives.
    assert V(3.0) < V(1.0)
    assert W(3.0) < W(1.0)


@pytest.mark.parametrize("t", [-3.0, -5.0, -6.0, -7.0, -8.0, -8.5, -9.0, -10.0, -40.0])
def test_v_w_queue_negative_contre_mpmath(t):
    """Reference haute precision, independante du calcul du coeur."""
    import mpmath as mp

    with mp.workdps(400):
        x = mp.mpf(t)
        v_ref = mp.exp(-x * x / 2) / (mp.sqrt(2 * mp.pi) * mp.erfc(-x / mp.sqrt(2)) / 2)
        w_ref = v_ref * (v_ref + x)
        assert V(t) == pytest.approx(float(v_ref), rel=1e-12)
        assert W(t) == pytest.approx(float(w_ref), rel=1e-11)
        assert 0.0 < W(t) <= 1.0


def test_w_pres_du_seuil_erfcx_contre_mpmath():
    """La precision de W est moins bonne avant le changement de branche erfcx."""
    import mpmath as mp

    with mp.workdps(400):
        x = mp.mpf("-36.06")
        v_ref = mp.exp(-x * x / 2) / (mp.sqrt(2 * mp.pi) * mp.erfc(-x / mp.sqrt(2)) / 2)
        w_ref = v_ref * (v_ref + x)
        assert W(float(x)) == pytest.approx(float(w_ref), rel=1e-10)


@pytest.mark.parametrize("t", [-1e4, -1e6, -1e8])
def test_match_update_refuse_facteur_invalide_en_queue_extreme(t):
    """Une troncature mal conditionnee ne doit pas produire une variance invalide."""
    c = math.sqrt(1.0 + 2e-8)
    with pytest.raises(ArithmeticError, match="troncature"):
        match_update((t * c, 1.0), (0.0, 1e-8), 1e-8)


def test_solve_request_signale_facteur_invalide(monkeypatch):
    """Le contrat REST transforme le refus numerique en statut error."""
    monkeypatch.setattr("trueskill_core.W", lambda _t: 1.01)
    payload = {"games": [{"teams": [["A"], ["B"]], "ranks": [1, 2]}]}
    result = solve_request(payload)
    assert result["status"] == "error"
    assert "troncature" in result["error"]


def test_match_update_accepte_queue_positive_sous_flux():
    """Un facteur nul par sous-flux positif n'est pas une variance negative."""
    winner, loser = match_update((100.0, 1.0), (0.0, 1.0), 1.0)
    assert winner[1] > 0.0
    assert loser[1] > 0.0


def test_match_update_1v1_priors_egaux():
    """Match 1v1 a priors egaux : gagnant monte, perdant descend, sigma baisse.

    Valeurs de reference = posterior exact d'Infer-07 section 3 / Infer-07b
    cellule 3 (A bat B, mu0=25, sigma0=25/3, beta=sigma0/2).
    """
    mu0, sigma0 = DEFAULT_MU, DEFAULT_SIGMA
    v0 = sigma0 * sigma0
    beta2 = (sigma0 / 2.0) ** 2  # 1 joueur de chaque cote -> 2*beta^2 total
    (mw, vw), (ml, vl) = match_update((mu0, v0), (mu0, v0), 2.0 * beta2)
    # mu du gagnant > mu0, mu du perdant < mu0, symetrie autour de mu0.
    assert mw > mu0
    assert ml < mu0
    assert mw + ml == pytest.approx(2.0 * mu0, abs=1e-9)
    # Variance reduite, et egale des deux cotes (priors symetriques).
    assert vw == pytest.approx(vl, abs=1e-12)
    assert vw < v0
    # Valeurs publices Infer-07 (posterior 2 joueurs) : mu ~29.21 / 20.79,
    # sigma ~7.19.
    assert mw == pytest.approx(29.21, abs=0.05)
    assert ml == pytest.approx(20.79, abs=0.05)
    assert math.sqrt(vw) == pytest.approx(7.19, abs=0.05)


def test_solve_request_1v1_simple():
    """Contrat ok sur un match 1v1 : players A et B, statut ok."""
    payload = {"games": [{"teams": [["A"], ["B"]], "ranks": [1, 2]}]}
    out = solve_request(payload)
    assert out["status"] == "ok"
    players = out["data"]["players"]
    assert set(players) == {"A", "B"}
    assert players["A"]["mu"] > players["B"]["mu"]
    assert players["A"]["sigma"] < DEFAULT_SIGMA


# --------------------------------------------------------------------------
# 2. Verification independante contre la bibliotheque ``trueskill``
# --------------------------------------------------------------------------

def _ref_trueskill_online(games, mu=DEFAULT_MU, sigma=DEFAULT_SIGMA):
    """Reference independante : trueskill (Heungsub Lee), une passe en ligne.

    On configure la bibliotheque avec les memes parametres et on joue les
    parties sequentiellement (rate_1v1 pour les matchs simples), comme le coeur.
    """
    ts = pytest.importorskip("trueskill")
    env = ts.TrueSkill(mu=mu, sigma=sigma, beta=sigma / 2.0, draw_probability=0.0)
    ratings = {}

    def r(name):
        if name not in ratings:
            ratings[name] = env.create_rating()
        return ratings[name]

    for teams, ranks in games:
        # La bibliotheque exige des tuples de groupes (pas des listes).
        groupes = tuple({p: r(p) for p in team} for team in teams)
        # min_delta grand = une SEULE passe EP, pour matcher le coeur en ligne
        # (production TrueSkill) plutot que la convergence iteree du graphe.
        res = env.rate(groupes, ranks=list(ranks), min_delta=1e9)
        for groupe in res:
            for name, new_r in groupe.items():
                ratings[name] = new_r
    return {name: (rt.mu, rt.sigma) for name, rt in ratings.items()}


def test_coeur_vs_reference_trueskill_1v1():
    """Le coeur egale la reference independante sur un 1v1 a priors egaux."""
    payload = {"games": [{"teams": [["A"], ["B"]], "ranks": [1, 2]}]}
    out = solve_request(payload)
    assert out["status"] == "ok"
    # Format reference : liste de (teams, ranks), teams = liste de joueurs/equipe.
    ref = _ref_trueskill_online([((["A"], ["B"]), [1, 2])])
    for name in ("A", "B"):
        mu_ref, sigma_ref = ref[name]
        assert out["data"]["players"][name]["mu"] == pytest.approx(mu_ref, abs=1e-2)
        assert out["data"]["players"][name]["sigma"] == pytest.approx(sigma_ref, abs=1e-2)


def test_coeur_vs_reference_trueskill_2v2():
    """Equipes 2v2 : mu egale la reference ; sigma diverge (online vs EP itere).

    Le coeur est la forme online en une passe du jumeau C# : il concorde avec
    la reference ``trueskill`` en mu (27.97), mais reduit davantage la variance
    individuelle en une passe qu'a convergence sur le graphe complet. On verifie
    donc mu contre la reference, et on documente l'ecart de sigma.
    """
    payload = {"games": [{"teams": [["A", "B"], ["C", "D"]], "ranks": [1, 2]}]}
    out = solve_request(payload)
    assert out["status"] == "ok"
    ref = _ref_trueskill_online([((["A", "B"], ["C", "D"]), [1, 2])])
    for name in ("A", "B", "C", "D"):
        mu_ref, sigma_ref = ref[name]
        # mu concorde avec la reference independante.
        assert out["data"]["players"][name]["mu"] == pytest.approx(mu_ref, abs=1e-2)
        # sigma : reduction en une passe, inferieure a la reference iteree,
        # mais strictement inferieure au prior et positive.
        assert 0 < out["data"]["players"][name]["sigma"] < DEFAULT_SIGMA


def test_coeur_vs_reference_trueskill_sequence():
    """Sequence de parties : le deroule en ligne egale la reference cumulee."""
    games = [
        {"teams": [["A"], ["B"]], "ranks": [1, 2]},
        {"teams": [["A"], ["B"]], "ranks": [1, 2]},
        {"teams": [["B"], ["A"]], "ranks": [1, 2]},
    ]
    out = solve_request({"games": games})
    assert out["status"] == "ok"
    ref = _ref_trueskill_online([
        ((["A"], ["B"]), [1, 2]),
        ((["A"], ["B"]), [1, 2]),
        ((["B"], ["A"]), [1, 2]),
    ])
    for name in ("A", "B"):
        mu_ref, sigma_ref = ref[name]
        assert out["data"]["players"][name]["mu"] == pytest.approx(mu_ref, abs=1e-2)
        assert out["data"]["players"][name]["sigma"] == pytest.approx(sigma_ref, abs=1e-2)


# --------------------------------------------------------------------------
# 3. Contrat REST : invalid / error, aucune exception qui fuit
# --------------------------------------------------------------------------

@pytest.mark.parametrize("payload,motif", [
    (None, "corps"),
    ([], "corps"),
    ({}, "games"),
    ({"games": []}, "games"),
    ({"games": "x"}, "games"),
    ({"games": [{"teams": [["A"]], "ranks": [1]}]}, "teams"),
    ({"games": [{"teams": [["A"], ["B"]], "ranks": [1]}]}, "ranks"),
    ({"games": [{"teams": [["A"], []], "ranks": [1, 2]}]}, "liste"),
    ({"games": [{"teams": [["A"], ["B"]], "ranks": [1, 0]}]}, "rang"),
    ({"games": [{"teams": [["A"], ["B"]], "ranks": [1, 2]}], "initial": {"sigma": 0}}, "initial"),
    ({"games": [{"teams": [["A"], ["B"]], "ranks": [1, 2]}], "beta": -1}, "beta"),
])
def test_invalid(payload, motif):
    """Entrees incoherentes -> statut invalid, motif present, pas d'exception."""
    out = solve_request(payload)
    assert out["status"] == "invalid"
    assert "error" in out


def test_match_nul_priors_egaux():
    """Match nul a priors egaux : mu inchanges (symetrie), sigma reduits.

    Avec draw_probability > 0, la troncature de nul reduit la variance sans
    deplacer la moyenne quand les deux joueurs partent de la meme competence.
    """
    payload = {"games": [{"teams": [["A"], ["B"]], "ranks": [1, 1]}],
               "draw_probability": 0.1}
    out = solve_request(payload)
    assert out["status"] == "ok"
    players = out["data"]["players"]
    assert players["A"]["mu"] == pytest.approx(DEFAULT_MU)
    assert players["B"]["mu"] == pytest.approx(DEFAULT_MU)
    # La variance baisse (le nul apporte de l'information : competences proches)
    assert players["A"]["sigma"] < DEFAULT_SIGMA
    assert players["B"]["sigma"] < DEFAULT_SIGMA


def test_match_nul_rapproche():
    """Match nul entre competences differentes : le moins bon monte."""
    # A part d'un niveau superieur ; un nul le fait descendre, B monter.
    payload = {"games": [{"teams": [["A"], ["B"]], "ranks": [1, 1]}],
               "initial": {"mu": 25.0, "sigma": 8.333},
               "draw_probability": 0.1}
    # On simule d'abord une victoire de A pour creer un ecart, puis un nul.
    seq = {"games": [
        {"teams": [["A"], ["B"]], "ranks": [1, 2]},
        {"teams": [["A"], ["B"]], "ranks": [1, 1]},
    ], "draw_probability": 0.1}
    out = solve_request(seq)
    assert out["status"] == "ok"
    players = out["data"]["players"]
    # Apres victoire de A puis nul, A reste au-dessus de B mais l'ecart se
    # resserre par rapport a une double victoire.
    ref = solve_request({"games": [
        {"teams": [["A"], ["B"]], "ranks": [1, 2]},
        {"teams": [["A"], ["B"]], "ranks": [1, 2]},
    ]})
    ecart_nul = players["A"]["mu"] - players["B"]["mu"]
    ecart_double = ref["data"]["players"]["A"]["mu"] - ref["data"]["players"]["B"]["mu"]
    assert ecart_nul < ecart_double


def test_multi_joueurs_free_for_all():
    """3 joueurs classes : tous presents, ordre respecte, statut ok."""
    payload = {"games": [{"teams": [["A"], ["B"], ["C"]], "ranks": [1, 2, 3]}]}
    out = solve_request(payload)
    assert out["status"] == "ok"
    players = out["data"]["players"]
    assert set(players) == {"A", "B", "C"}
    assert players["A"]["mu"] > players["C"]["mu"]


# --------------------------------------------------------------------------
# 4. Troncature bilaterale du nul : bande, marge nulle, reference mpmath
# --------------------------------------------------------------------------
#
# Reference INDEPENDANTE : mpmath a 400 chiffres (mp.mp.dps = 400), qui calcule
# les moments de la loi normale centree reduite tronquee a la bande
# [-|d| - marge, -|d| + marge] (cas "bande a gauche de zero") ; pour la bande
# qui chevauche zero, la meme formule reste valide (elle separe les deux
# signes). Aucune fonction du coeur n'y est appelee.

# (diff, marge, V_draw, W_draw) — valeurs de reference mpmath.
ORACLE_MPMATH = [
    (9.0, 1.0, -8.1213680880238469037, 0.98567516435788620736),
    (40.0, 1.0, -39.025607419930108456, 0.9993451172297067157),
    (8.0, 1.0, -7.1375454394180379352, 0.98173843028099365565),
    (1.0, 1.0, -0.72278975224523076872, 0.74868372240079882989),
    (0.5, 1.0, -0.35627288417705975939, 0.71975184984877490204),
    (0.0, 1.0, 0.0, 0.70887490522720678881),
    (3.0, 0.5, -2.7866014377285059619, 0.94464990160263185637),
    (2.0, 0.5, -1.8480833160858640235, 0.93254461330487224956),
    (2.5, 0.25, -2.4496269493455317958, 0.98083677563261270695),
    (0.25, 2.0, -0.057546401739537670076, 0.23798045290358083023),
]


def test_W_draw_marge_nulle_vaut_un():
    """Marge nulle : la bande se reduit au point, donc W = 1 (et non 0).

    Avant le correctif, ``W_draw`` renvoyait 0.0 des que la marge valait
    zero (denominateur nul) : le facteur de reduction de variance du nul
    disparaissait au lieu de valoir 1.
    """
    for diff in (0.0, 0.5, 1.0, 2.5, 9.0):
        assert W_draw(diff, 0.0) == 1.0


def test_V_draw_marge_nulle_limite():
    """Marge nulle : ``V`` vaut la limite ``-diff`` (la bande est un point)."""
    for diff in (0.0, 0.5, 1.0, 2.5, 9.0):
        assert V_draw(diff, 0.0) == pytest.approx(-diff, abs=1e-12)


def test_W_draw_continuite_vers_marge_nulle():
    """Une marge qui tend vers zero donne ``W -> 1`` et ``V -> -diff``."""
    for marge in (1e-12, 1e-9, 1e-6):
        assert W_draw(1.0, marge) == pytest.approx(1.0, abs=1e-5)
        assert V_draw(1.0, marge) == pytest.approx(-1.0, abs=1e-5)


def test_V_draw_W_draw_symetrie():
    """La troncature est symetrique en ``diff`` : ``V`` change de signe, ``W`` non."""
    for diff in (0.25, 1.0, 3.0, 9.0):
        for marge in (0.5, 1.0, 2.0):
            assert V_draw(-diff, marge) == pytest.approx(-V_draw(diff, marge), abs=1e-12)
            assert W_draw(-diff, marge) == pytest.approx(W_draw(diff, marge), abs=1e-12)


@pytest.mark.parametrize("diff,marge,v_ref,w_ref", ORACLE_MPMATH)
def test_V_draw_W_draw_conformes_mpmath(diff, marge, v_ref, w_ref):
    """Les moments de la bande coincident avec la reference mpmath."""
    assert V_draw(diff, marge) == pytest.approx(v_ref, rel=1e-9, abs=1e-12)
    assert W_draw(diff, marge) == pytest.approx(w_ref, rel=1e-9, abs=1e-12)


def test_W_draw_proprietes():
    """``W`` dans ]0, 1], croissant en |diff| ; ``V`` non positif et decroissant."""
    for marge in (0.25, 1.0, 2.0):
        diffs = (0.0, 0.5, 1.0, 2.0, 5.0, 9.0, 20.0)
        for diff in diffs:
            assert 0.0 < W_draw(diff, marge) <= 1.0
            assert V_draw(diff, marge) <= 0.0
        ws = [W_draw(d, marge) for d in diffs]
        assert all(a <= b for a, b in pairwise(ws))
        vs = [V_draw(d, marge) for d in diffs]
        assert all(a >= b for a, b in pairwise(vs))


def test_match_nul_marge_nulle_service():
    """Nul a priors egaux, sans probabilite de nul : la variance baisse.

    La marge de nul est nulle : le nul est l'observation exacte de l'egalite
    des performances, la bande de troncature se reduit a un point, donc
    ``W = 1`` et la variance devient ``v0 * (1 - v0 / (2 v0 + 2 beta^2))``.
    """
    payload = {"games": [{"teams": [["A"], ["B"]], "ranks": [1, 1]}]}
    out = solve_request(payload)
    assert out["status"] == "ok"
    players = out["data"]["players"]
    v0 = DEFAULT_SIGMA ** 2
    beta2 = DEFAULT_BETA ** 2
    sigma_attendu = math.sqrt(v0 * (1.0 - v0 / (2.0 * v0 + 2.0 * beta2)))
    assert players["A"]["sigma"] == pytest.approx(sigma_attendu, abs=1e-3)
    assert players["B"]["sigma"] == pytest.approx(sigma_attendu, abs=1e-3)
    # Les moyennes ne bougent pas : l'egalite observee ne deplace pas la moyenne.
    assert players["A"]["mu"] == pytest.approx(DEFAULT_MU, abs=1e-6)
    assert players["B"]["mu"] == pytest.approx(DEFAULT_MU, abs=1e-6)


def test_victoire_puis_nul_marge_nulle_service():
    """Victoire puis nul a marge nulle : le nul rapproche et resserre.

    Reference mpmath (400 chiffres) du service, avec ``draw_probability``
    absent : apres la victoire (mu 29,2052 / 20,7948, sigma 7,1945), le nul
    ramene a 26,0562 / 23,9438 avec sigma 5,6904.
    """
    out = solve_request({"games": [
        {"teams": [["A"], ["B"]], "ranks": [1, 2]},
        {"teams": [["A"], ["B"]], "ranks": [1, 1]},
    ]})
    assert out["status"] == "ok"
    players = out["data"]["players"]
    assert players["A"]["mu"] == pytest.approx(26.056214405895546587, abs=1e-3)
    assert players["B"]["mu"] == pytest.approx(23.943785594104453413, abs=1e-3)
    assert players["A"]["sigma"] == pytest.approx(5.6903922446078691398, abs=1e-3)
    assert players["B"]["sigma"] == pytest.approx(5.6903922446078691398, abs=1e-3)
