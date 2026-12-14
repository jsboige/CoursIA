"""Tests du quotient d'equivalence de la strate 7 (#32078).

Le quotient promet l'invariance au changement de representation : un
renommage transcrit par COPIE ne doit pas changer la dynamique de fond. Le
moteur tient cette promesse par construction — le choix se fait SUR LES
CLASSES (tirage de la classe, puis d'un representant), et non par une
fusion d'histogrammes POSTERIEURE au tirage.

Les trois cas sont ceux de l'issue :

- COPIE COEXISTANTE : la copie joue avec l'original ; sous quotient, la
  classe est invariante, donc ``P(R) marginalisee < eps`` ;
- REMPLACEMENT : la copie remplace l'original ; une classe a un seul
  representant de part et d'autre, donc le tirage par classe est
  BIT-IDENTIQUE au tirage par actions et le verdict est inchange ;
- VRAIE EXTENSION : une classe nouvelle n'existe que dans un bras, donc
  ``P(R)`` reste elevee sous les DEUX lectures.

CPU-only, deterministe (rng seedee partout).
"""

from __future__ import annotations

import numpy as np
import pytest

from ict import free_coordinates as fc

EPS = 1e-2
HORIZON = 50
N_SIM = 200
SEED = 0


def _jeu_reference() -> fc.EvolutiveGame:
    """Jeu de reference : deux agents, ``x : 1.0`` et ``y : 0.5``."""
    return fc.EvolutiveGame(
        agents=("alice", "bob"),
        lexicon=frozenset({"echange"}),
        actions=frozenset({"x", "y"}),
        payoffs={
            ("alice", "x"): 1.0, ("alice", "y"): 0.5,
            ("bob", "x"): 1.0, ("bob", "y"): 0.5,
        },
    )


def _copie_coexistante() -> fc.EvolutiveGame:
    """Le meme jeu plus la copie ``x2`` de ``x``, aux gains identiques."""
    g0 = _jeu_reference()
    return fc.EvolutiveGame(
        agents=g0.agents,
        lexicon=g0.lexicon,
        actions=frozenset({"x", "x2", "y"}),
        payoffs={
            ("alice", "x"): 1.0, ("alice", "x2"): 1.0, ("alice", "y"): 0.5,
            ("bob", "x"): 1.0, ("bob", "x2"): 1.0, ("bob", "y"): 0.5,
        },
    )


def _remplacement() -> fc.EvolutiveGame:
    """La copie ``x2`` REMPLACE l'original : ``x`` n'existe plus."""
    g0 = _jeu_reference()
    return fc.EvolutiveGame(
        agents=g0.agents,
        lexicon=g0.lexicon,
        actions=frozenset({"x2", "y"}),
        payoffs={
            ("alice", "x2"): 1.0, ("alice", "y"): 0.5,
            ("bob", "x2"): 1.0, ("bob", "y"): 0.5,
        },
    )


def _extension_reelle() -> fc.EvolutiveGame:
    """Une classe nouvelle (``z``) qui n'existe pas dans le bras de reference."""
    g0 = _jeu_reference()
    return fc.EvolutiveGame(
        agents=g0.agents,
        lexicon=g0.lexicon,
        actions=frozenset({"x", "y", "z"}),
        payoffs={
            ("alice", "x"): 1.0, ("alice", "y"): 0.5, ("alice", "z"): 0.2,
            ("bob", "x"): 1.0, ("bob", "y"): 0.5, ("bob", "z"): 0.2,
        },
    )


def _p_classe_x(game, equivalence=None, seed: int = SEED) -> float:
    """Part de jeu tiree sur la classe ``x`` (mesure directe, hors ``P(R)``)."""
    rng = np.random.default_rng(seed)
    total = 0
    classe = 0
    for _ in range(N_SIM):
        for a, c in fc.simulate_trajectory(
            game, HORIZON, rng, equivalence=equivalence
        ).items():
            total += c
            if (equivalence.get(a, a) if equivalence else a) == "x":
                classe += c
    return classe / total


class TestCopieCoexistante:
    """Le defaut corrige : une copie COEXISTANTE ne doit pas lire 'latent'."""

    def test_marginalisee_sous_le_seuil(self):
        g0, g1 = _jeu_reference(), _copie_coexistante()
        p_marg = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED),
            equivalence={"x2": "x"},
        )
        assert p_marg < EPS, (
            f"P(R) marginalisee = {p_marg:.4f} bit : la copie co-existe encore "
            "dans la loi de jeu, le quotient n'est pas tenu"
        )

    def test_brute_reste_elevee(self):
        """La lecture brute reste BRUTE : la copie est une option distinguee."""
        g0, g1 = _jeu_reference(), _copie_coexistante()
        p_brut = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED)
        )
        assert p_brut > EPS

    def test_la_classe_est_invariante(self):
        """La loi de jeu sur les CLASSES ne depend pas du nombre de representants."""
        g0, g1 = _jeu_reference(), _copie_coexistante()
        ref = _p_classe_x(g0)
        copie = _p_classe_x(g1, equivalence={"x2": "x"})
        assert abs(copie - ref) < 0.02, f"{copie:.4f} != {ref:.4f}"

    def test_le_verdict_est_decoratif(self):
        """Le classifieur lit 'decoratif', pas 'latent'."""
        g0, g1 = _jeu_reference(), _copie_coexistante()
        p_marg = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED),
            equivalence={"x2": "x"},
        )
        classe = fc.classer_proxys(0, 1, 1, p_marg, 0.0, EPS, 0)
        assert classe == "decoratif", classe


class TestRemplacement:
    """Le remplacement est INCHANGE : une classe, un representant de chaque cote."""

    def test_tirage_par_classe_identique_au_tirage_par_action(self):
        g1 = _remplacement()
        par_action = fc.simulate_trajectory(
            g1, HORIZON, np.random.default_rng(SEED)
        )
        par_classe = fc.simulate_trajectory(
            g1, HORIZON, np.random.default_rng(SEED), equivalence={"x2": "x"}
        )
        assert par_action == par_classe

    def test_marginalisee_nulle_mais_brute_nonzero(self):
        """La lecture marginalisee est nulle (les classes coincident) ; la
        lecture brute voit le renommage (les NOMS d'actions diffèrent)."""
        g0, g1 = _jeu_reference(), _remplacement()
        p_brut = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED)
        )
        p_marg = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED),
            equivalence={"x2": "x"},
        )
        assert p_marg <= EPS
        assert p_brut > EPS

    def test_la_carte_d_equivalence_est_coherente(self):
        g0, g1 = _jeu_reference(), _remplacement()
        assert fc.verifier_equivalence(g0, g1, {"x2": "x"}) == ()


class TestVraieExtension:
    """Une vraie extension garde un P(R) eleve sous les deux lectures."""

    def test_elevee_sous_les_deux_lectures(self):
        g0, g1 = _jeu_reference(), _extension_reelle()
        p_brut = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED)
        )
        p_marg = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED),
            equivalence={"x2": "x"},
        )
        assert p_brut > EPS
        assert p_marg > EPS

    def test_le_verdict_ne_decore_pas(self):
        g0, g1 = _jeu_reference(), _extension_reelle()
        p_marg = fc.performative_power(
            g1, g0, HORIZON, N_SIM, np.random.default_rng(SEED),
            equivalence={"x2": "x"},
        )
        classe = fc.classer_proxys(0, 1, 1, p_marg, 0.0, EPS, 1)
        assert classe != "decoratif", classe


class TestCohérenceDuMoteur:
    """Les briques du quotient : classes, utilites, garde de coherence."""

    def test_les_classes_regroupent_les_actions(self):
        g1 = _copie_coexistante()
        classes = fc._classes_de_jeu(g1, {"x2": "x"})
        assert classes == {"x": ("x", "x2"), "y": ("y",)}

    def test_une_classe_incoherente_prend_la_moyenne(self):
        g1 = _copie_coexistante()
        g1 = fc.EvolutiveGame(
            agents=g1.agents, lexicon=g1.lexicon, actions=g1.actions,
            payoffs={**g1.payoffs, ("alice", "x2"): 3.0},
        )
        classes = fc._classes_de_jeu(g1, {"x2": "x"})
        utilite = fc._utilite_de_classe(g1, "alice", classes["x"])
        assert utilite == pytest.approx(2.0)  # (1.0 + 3.0) / 2

    def test_sans_equivalence_le_tirage_ne_bouge_pas(self):
        """Pas de carte d'equivalence : le moteur joue les actions, comme avant."""
        g0 = _jeu_reference()
        counts = fc.simulate_trajectory(g0, HORIZON, np.random.default_rng(SEED))
        assert set(counts) == {"x", "y"}
        assert sum(counts.values()) == HORIZON * len(g0.agents)
