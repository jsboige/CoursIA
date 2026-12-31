"""Tests du module :mod:`ict.reversibility_budget` (ICT-18b, Epic #4588).

Chaque test valide une propriete falsifiable du budget de reversibilite,
numerotee par *gate* pour le cross-reference avec les predictions P1/P2/P3
du notebook ICT-18b. Pattern herite de ``test_time_arrow.py`` : bootstrap
``sys.path`` module-level, sans fixtures, tolerances commentees.
"""

from __future__ import annotations

import os
import sys

import numpy as np
import pytest

_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.dirname(_HERE)
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

from ict import reversibility_budget as rb  # noqa: E402
from ict import time_arrow  # noqa: E402
from ict.first_passage import measure_returns  # noqa: E402


def _rng_for(seed: int) -> np.random.Generator:
    return np.random.default_rng(seed)


# --------------------------------------------------------------------------- #
#  Gate 1 : sample_ball est uniforme dans le volume                            #
# --------------------------------------------------------------------------- #


def test_sample_ball_uniform_in_volume():
    """L'echantillonnage est uniforme dans la boule (pas concentre au centre).

    Pour une boule 2-D de rayon 1, la fraction de points dans le disque
    interieur de rayon 0.5 doit valoir ``0.5**2 = 0.25`` (les volumes vont
    comme r^n). Une concentration au centre donnerait >> 0.25 ; une
    concentration sur la surface donnerait ~ 0.
    """
    rng = _rng_for(1)
    pts = rb.sample_ball(radius=1.0, n_dims=2, n_samples=20000, rng=rng)
    assert pts.shape == (20000, 2)
    norms = np.linalg.norm(pts, axis=1)
    # Tous dans la boule de rayon 1.
    assert norms.max() <= 1.0 + 1e-9
    # Fraction dans le disque interieur de rayon 0.5 ~= 0.25 (a l'echantillonnage).
    frac_inner = float(np.mean(norms <= 0.5))
    assert abs(frac_inner - 0.25) < 0.02, (
        f"uniformite volumique attendue (frac_inner ~= 0.25), recu {frac_inner}"
    )


def test_sample_ball_1d_is_uniform():
    """En dimension 1, sample_ball = uniforme sur [-radius, radius]."""
    rng = _rng_for(2)
    pts = rb.sample_ball(radius=3.0, n_dims=1, n_samples=10000, rng=rng)
    # Moyenne ~= 0, |max| <= 3.
    assert abs(float(pts.mean())) < 0.2
    assert float(np.abs(pts).max()) <= 3.0 + 1e-9


# --------------------------------------------------------------------------- #
#  Gate 2 : B_state = 1 sur un attracteur stable, 0 sur un etat perdu          #
# --------------------------------------------------------------------------- #


def test_state_space_budget_stable_attractor_returns_one():
    """Un attracteur stable lineaire renvoie un budget maximal.

    Dynamique : ``x_{t+1} = 0.5 * x`` (contraction vers 0). Toute perturbation
    dans une boule finie revient a l'origine. ``B_state(r, tau)`` doit etre
    ~1.0 des que ``tau`` est assez grand pour que la contraction ramene l'etat
    dans la consigne.
    """
    rng = _rng_for(3)

    def contract(x: np.ndarray) -> np.ndarray:
        return 0.5 * x

    anchor = np.array([0.0])
    B = rb.state_space_budget(
        contract, anchor, radius=1.0, tau=8, n_samples=300, rng=rng,
        consigne_radius=0.1,
    )
    # Apres 8 pas de facteur 0.5, |x0| <= 1 => |x_tau| <= 1/256 ~= 4e-3 < 0.1.
    assert B >= 0.98, f"attracteur stable : B devrait etre ~1.0, recu {B}"


def test_state_space_budget_lost_attractor_returns_zero():
    """Une dynamique qui fuit l'ancre renvoie un budget nul.

    Dynamique : ``x_{t+1} = x + 1`` (translation). Toute perturbation est
    poussee vers le grand ``+infty`` ; aucun retour a l'ancre.
    """
    rng = _rng_for(4)

    def diverge(x: np.ndarray) -> np.ndarray:
        return x + 1.0

    anchor = np.array([0.0])
    B = rb.state_space_budget(
        diverge, anchor, radius=0.5, tau=5, n_samples=300, rng=rng,
        consigne_radius=0.2,
    )
    assert B <= 0.02, f"etat perdu : B devrait etre ~0.0, recu {B}"


def test_state_space_budget_decreases_with_perturbation_size():
    """Plus la perturbation est grande, plus le budget s'epuise (sur seuil).

    Dynamique : ``x_{t+1} = clip(x, -1, 1)`` (le seuil a +/- 1 est l'attracteur
    plat ; au-dela l'etat est clippe). Une petite perturbation autour de 0 est
    dans la zone de retour ; une perturbation >= 1 part d'un bord clippe.
    Le budget (taux de retour dans la consigne) decroit avec le rayon.
    """
    rng = _rng_for(5)

    def threshold(x: np.ndarray) -> np.ndarray:
        return np.clip(x, -1.0, 1.0)

    anchor = np.array([0.0])
    radii = [0.2, 0.5, 1.0, 2.0, 5.0]
    curve = rb.budget_curve(
        threshold, anchor, radii=radii, tau=3, n_samples=400, rng=rng,
        consigne_radius=0.2,
    )
    # Monotone decroissant (a la tolerance d'echantillonnage pres).
    for a, b in zip(curve[:-1], curve[1:]):
        assert b <= a + 0.05, (
            f"budget doit decroitre avec le rayon, recu {curve}"
        )


def test_state_space_budget_is_the_final_occupancy_of_its_trajectories():
    """``B`` compte les trajectoires dans la consigne au dernier instant."""

    def drift(x: np.ndarray) -> np.ndarray:
        return 0.7 * x + 0.05

    anchor = np.array([0.1, 0.1])
    trajectories = rb.state_space_trajectories(
        drift, anchor, radius=0.6, tau=5, n_samples=60, rng=_rng_for(6)
    )
    assert trajectories.shape == (60, 6, 2)
    budget = rb.state_space_budget(
        drift, anchor, radius=0.6, tau=5, n_samples=60, rng=_rng_for(6),
        consigne_radius=0.15,
    )
    measures = measure_returns(trajectories, anchor, 0.15, include_initial=False)
    assert budget == measures.occupancy[-1]


def test_final_occupancy_is_not_first_passage(monkeypatch):
    """#35086 : entree puis sortie = succes au premier passage, echec au budget."""
    monkeypatch.setattr(
        rb,
        "sample_ball",
        lambda radius, n_dims, n_samples, rng: np.full((n_samples, n_dims), 0.8),
    )

    def flip(x: np.ndarray) -> np.ndarray:
        return np.where(x > 0.5, 0.0, 1.0)

    anchor = np.array([0.0])
    kwargs = dict(radius=1.0, n_samples=3, consigne_radius=0.1)
    assert rb.state_space_budget(flip, anchor, tau=1, **kwargs) == 1.0
    assert rb.state_space_budget(flip, anchor, tau=2, **kwargs) == 0.0
    trajectories = rb.state_space_trajectories(
        flip, anchor, radius=1.0, tau=2, n_samples=3
    )
    measures = measure_returns(trajectories, anchor, 0.1, include_initial=False)
    assert measures.first_passage[-1] == 1.0
    assert measures.maintained[-1] == 0.0


# --------------------------------------------------------------------------- #
#  Gate 2 bis : premier passage et occupation sont deux mesures distinctes     #
#  (#35086, tranche 1)                                                         #
# --------------------------------------------------------------------------- #


def _fixed_perturbation(monkeypatch, value: float) -> None:
    """Injecte une perturbation unique et deterministe dans ``sample_ball``."""
    monkeypatch.setattr(
        rb,
        "sample_ball",
        lambda radius, n_dims, n_samples, rng: np.full((n_samples, n_dims), value),
    )


def test_first_passage_succeeds_where_final_occupancy_fails(monkeypatch):
    """Entree a t=1 puis sortie a t=2 : succes au passage, echec a l'occupation."""
    _fixed_perturbation(monkeypatch, 0.8)

    def flip(x: np.ndarray) -> np.ndarray:
        return np.where(x > 0.5, 0.0, 1.0)

    anchor = np.array([0.0])
    kwargs = dict(radius=1.0, n_samples=3, consigne_radius=0.1)
    # A t=1 l'etat est dans la consigne : les deux mesures reussissent.
    assert rb.state_space_budget_occupation(flip, anchor, tau=1, **kwargs) == 1.0
    assert rb.state_space_budget_first_passage(flip, anchor, tau=1, **kwargs) == 1.0
    # A t=2 l'etat est sorti : l'occupation echoue, le passage reussit.
    assert rb.state_space_budget_occupation(flip, anchor, tau=2, **kwargs) == 0.0
    assert rb.state_space_budget_first_passage(flip, anchor, tau=2, **kwargs) == 1.0


def test_first_passage_negative_control_without_any_passage(monkeypatch):
    """Controle negatif : une trajectoire qui n'entre jamais ne passe pas."""
    _fixed_perturbation(monkeypatch, 0.8)

    def diverge(x: np.ndarray) -> np.ndarray:
        return x + 1.0

    anchor = np.array([0.0])
    kwargs = dict(radius=1.0, n_samples=5, consigne_radius=0.1)
    assert rb.state_space_budget_first_passage(diverge, anchor, tau=6, **kwargs) == 0.0
    assert rb.state_space_budget_occupation(diverge, anchor, tau=6, **kwargs) == 0.0


def test_first_passage_is_monotone_in_horizon(monkeypatch):
    """Horizon croissant : le premier passage ne peut pas retrograder."""
    _fixed_perturbation(monkeypatch, 0.8)

    def flip(x: np.ndarray) -> np.ndarray:
        return np.where(x > 0.5, 0.0, 1.0)

    anchor = np.array([0.0])
    kwargs = dict(radius=1.0, n_samples=4, consigne_radius=0.1)
    values = [
        rb.state_space_budget_first_passage(flip, anchor, tau=t, **kwargs)
        for t in (1, 2, 3, 4, 5)
    ]
    for a, b in zip(values[:-1], values[1:]):
        assert b >= a, f"premier passage monotone en horizon, recu {values}"
    assert values[0] == 1.0
    # L'occupation finale, elle, n'est pas monotone : elle tombe a 0 des t=2.
    occupancies = [
        rb.state_space_budget_occupation(flip, anchor, tau=t, **kwargs)
        for t in (1, 2, 3)
    ]
    assert occupancies[0] == 1.0
    assert occupancies[1] == 0.0


def test_initial_state_inside_consigne_is_a_passage_only_when_allowed(monkeypatch):
    """Traitement explicite d'un etat initial deja dans la consigne."""
    # Perturbation nulle : x_0 = anchor = 0, deja dans la consigne (rayon 0.1).
    _fixed_perturbation(monkeypatch, 0.0)

    def flee(x: np.ndarray) -> np.ndarray:
        return x + 1.0

    anchor = np.array([0.0])
    kwargs = dict(radius=1.0, n_samples=4, consigne_radius=0.1)
    assert rb.state_space_budget_first_passage(
        flee, anchor, tau=1, include_initial=True, **kwargs
    ) == 1.0
    assert rb.state_space_budget_first_passage(
        flee, anchor, tau=1, include_initial=False, **kwargs
    ) == 0.0


def test_state_space_budget_keeps_the_occupancy_semantics():
    """Le nom historique reste l'occupation finale : aucun resultat ne bouge."""
    rng = _rng_for(7)

    def drift(x: np.ndarray) -> np.ndarray:
        return 0.7 * x + 0.05

    anchor = np.array([0.1, 0.1])
    kwargs = dict(radius=0.6, tau=5, n_samples=120, consigne_radius=0.15)
    historical = rb.state_space_budget(drift, anchor, rng=_rng_for(8), **kwargs)
    occupation = rb.state_space_budget_occupation(drift, anchor, rng=_rng_for(8), **kwargs)
    assert historical == occupation


def test_first_passage_curve_dominates_the_occupancy_curve():
    """Sur les memes perturbations, le premier passage domine l'occupation.

    L'appariement vient des temoins : chaque courbe recoit un generateur
    **distinct** reinitialise a la meme graine. Les deux fonctions de courbe
    ne tirent que par ``state_space_trajectories``, avec les memes arguments
    et dans le meme ordre, donc les deux generateurs produisent les memes
    perturbations, rayon par rayon.
    """
    def threshold(x: np.ndarray) -> np.ndarray:
        return np.clip(x, -1.0, 1.0)

    anchor = np.array([0.0])
    radii = [0.2, 0.5, 1.0, 2.0, 5.0]
    kwargs = dict(tau=3, n_samples=400, consigne_radius=0.2)
    occupancy = rb.budget_curve(threshold, anchor, radii, rng=_rng_for(9), **kwargs)
    passage = rb.budget_curve_first_passage(
        threshold, anchor, radii, rng=_rng_for(9), **kwargs
    )
    for radius, occ, fp in zip(radii, occupancy, passage):
        assert fp >= occ - 1e-9, (
            f"le premier passage domine l'occupation, recu {occupancy} / {passage}"
            f" au rayon {radius}"
        )


def test_paired_reads_match_a_single_realization():
    """Deux generateurs distinct, meme graine : une seule realisation lue deux fois.

    Le contrat dit que les deux mesures, appelees chacune avec un generateur
    distinct reinitialise a la meme graine, lisent la meme realisation. Ce
    temoin le verifie contre la lecture directe : trajectoires tirees une
    fois par ``state_space_trajectories``, puis les deux colonnes de
    ``measure_returns`` sur ce tableau. Les deux primitives doivent
    retrouver exactement ces deux valeurs.
    """
    def drift(x: np.ndarray) -> np.ndarray:
        return np.clip(0.5 * x - 0.1, -1.0, 1.0)

    anchor = np.array([0.0])
    radii = [0.4, 1.5, 3.0]
    tau, n_samples, consigne_radius = 4, 300, 0.2

    for radius in radii:
        # Reference : une seule realisation, lue deux fois.
        trajectories = rb.state_space_trajectories(
            drift, anchor, radius, tau, n_samples=n_samples, rng=_rng_for(11)
        )
        direct = measure_returns(trajectories, anchor, consigne_radius)
        # Lectures appariees : un generateur distinct par mesure, meme graine
        # que la reference.
        occupation = rb.state_space_budget(
            drift, anchor, radius=radius, tau=tau, n_samples=n_samples,
            consigne_radius=consigne_radius, rng=_rng_for(11),
        )
        passage = rb.state_space_budget_first_passage(
            drift, anchor, radius=radius, tau=tau, n_samples=n_samples,
            consigne_radius=consigne_radius, rng=_rng_for(11),
        )
        assert occupation == direct.occupancy[-1], (
            f"occupation non appariee au rayon {radius} : "
            f"{occupation} != {direct.occupancy[-1]}"
        )
        assert passage == direct.first_passage[-1], (
            f"premier passage non apparie au rayon {radius} : "
            f"{passage} != {direct.first_passage[-1]}"
        )


def test_a_shared_generator_object_does_not_pair_two_calls():
    """Un meme objet generateur passe a deux appels ne les apparie pas.

    Chaque appel tire ses propres trajectoires : le generateur a avance
    depuis le premier appel, le second tire d'autres perturbations. C'est la
    condition que le contrat de la primitive pose a l'appelant.
    """
    def identity(x: np.ndarray) -> np.ndarray:
        return x

    anchor = np.array([0.0])
    shared = _rng_for(13)
    first = rb.state_space_trajectories(identity, anchor, 1.0, 2, n_samples=64, rng=shared)
    second = rb.state_space_trajectories(identity, anchor, 1.0, 2, n_samples=64, rng=shared)
    assert not np.array_equal(first, second), (
        "un meme objet generateur doit avancer entre deux appels : "
        "les deux tirages ne sont pas la meme realisation"
    )
    reseeded = rb.state_space_trajectories(
        identity, anchor, 1.0, 2, n_samples=64, rng=_rng_for(13)
    )
    assert np.array_equal(first, reseeded), (
        "un generateur distinct reinitialise a la meme graine doit redonner "
        "la meme realisation"
    )


# --------------------------------------------------------------------------- #
#  Gate 3 : B_work = 0 sur une chaine reversible, > 0 sinon                    #
# --------------------------------------------------------------------------- #


def test_work_budget_reversible_chain_is_zero():
    """Une chaine symetrique (detailed balance par construction) : B_work ~ 0."""
    P = np.array([[0.5, 0.5], [0.5, 0.5]])
    pi = np.array([0.5, 0.5])
    bw = rb.work_budget(P, pi)
    assert bw < 1e-9, f"chaine reversible : B_work ~= 0, recu {bw}"


def test_work_budget_irreversible_chain_positive():
    """Un cycle dirige 3-etats : B_work strictement positif."""
    P = np.array([[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [1.0, 0.0, 0.0]])
    pi = np.array([1 / 3, 1 / 3, 1 / 3])
    bw = rb.work_budget(P, pi)
    # La chaine est completement irreversible (P_rev la moyennise) -> distance
    # maximale pour k=3. L1/2 ~= somme des |1 - 1/3| / 2 sur 6 hors-diagonaux.
    assert bw > 1.0, f"cycle dirige : B_work eleve attendu, recu {bw}"


def test_work_budget_normalized_in_unit_interval():
    """B_work normalise reste dans [0, 1]."""
    P = np.array([[0.1, 0.9], [0.4, 0.6]])
    pi = time_arrow.stationary_distribution(P)
    bwn = rb.work_budget_normalized(P, pi)
    assert 0.0 <= bwn <= 1.0


# --------------------------------------------------------------------------- #
#  Gate 4 : co-variation budget <-> EWS (lecture-ressource, P1)               #
# --------------------------------------------------------------------------- #


def test_covariation_contract_valid_on_synthetic_collapse():
    """Le contrat lecture-ressource se valide sur une donnee synthetique.

    On simule l'approche d'un pli : le parametre croit, le budget decroit
    (le bassin se retracte) et l'EWS croit (critical slowing down). Le contrat
    ``tau_budget_vs_ews <= -0.5`` doit etre valide.
    """
    param = np.arange(1, 11, dtype=float)  # parametre croissant vers le pli
    budgets = 1.0 / param  # budget decroissant (retraction du bassin)
    ews = param.astype(float) ** 2  # EWS croissant (variance qui explose)
    diag = rb.covariation_with_ews(param, budgets, ews)
    assert diag["contract_valid"], (
        f"contrat lecture-ressource devrait etre valide, diag={diag}"
    )
    assert diag["tau_budget"] <= -0.5
    assert diag["tau_ews"] >= 0.5
