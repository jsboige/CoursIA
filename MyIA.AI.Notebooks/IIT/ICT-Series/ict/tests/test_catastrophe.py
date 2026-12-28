"""Tests du module :mod:`ict.catastrophe` (ICT-10 prélude Thom, Epic #4588).

La grammaire des catastrophes élémentaires de Rene Thom outille ICT-10 : le
**cusp** (fronce), potentiel ``V(x;a,b) = x^4/4 + a x^2/2 + b x``. Dans la région
``4 a^3 + 27 b^2 < 0`` (donc ``a < 0``) le cubique ``x^3 + a x + b = 0`` a trois
racines réelles — deux minima stables séparés par un col instable (bistable,
deux bassins/actants). Ailleurs, une seule racine. La courbe de bifurcation
``4 a^3 + 27 b^2 = 0`` est le lieu des **plis** (fusion min+col, disparition).

Ces tests verrouillent les invariants falsifiables du squelette morphodynamique :

  * **Identités analytiques** du potentiel/force/courbure (dérivées exactes).
  * **Géométrie du cusp** : nombre d'équilibres (1 vs 3), stabilité (V''>0),
    discriminant (signe = région bistable), courbe de bifurcation (NaN hors ``a<0``).
  * **Relaxation + lacet d'hystérésis** : descente de gradient converge vers le
    minimum du bassin de départ ; le lacet adiabatique suit une branche puis
    saute au pli (``loop_jumps`` localise les catastrophes).
  * **Représentant interne p_hat** : extrapolation à vitesse constante
    (``p_hat ≈ obs + lead·v`` après warmup EMA), persistance (retard d'un pas),
    corrélation croisée normalisée (lags + pic), erreur d'anticipation, baselines
    adverses (moyenne mobile causale = retard sur rampe, AR(1) d'une rampe ~1).

Numpy uniquement, comme le reste du package léger ``ict``. Pattern hérité de
``test_compression.py`` : bootstrap ``sys.path`` module-level, sans fixtures.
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

from ict import catastrophe as c  # noqa: E402


def _rng(seed: int) -> np.random.Generator:
    return np.random.default_rng(seed)


# --------------------------------------------------------------------------- #
#  Identités analytiques : potentiel, force (gradient), courbure
# --------------------------------------------------------------------------- #


class TestCuspIdentities:
    def test_potential_zero_at_origin(self):
        # V(0; a, b) = 0 pour tout (a, b).
        assert c.cusp_potential(0.0, 1.0, 2.0) == 0.0
        assert c.cusp_potential(np.zeros(3), -1.0, 0.5).tolist() == [0.0, 0.0, 0.0]

    def test_force_is_negative_gradient(self):
        # dx/dt = -dV/dx = -(x^3 + a x + b). En x=1, a=1, b=1 => -(1+1+1) = -3.
        assert c.cusp_force(1.0, 1.0, 1.0) == pytest.approx(-3.0)
        # Vectorisé : force(array) = -(x^3 + a x + b) élément par élément.
        xs = np.array([-1.0, 0.0, 2.0])
        got = c.cusp_force(xs, 1.0, 0.0)
        assert np.allclose(got, -(xs ** 3 + xs))

    def test_curvature_signs_distinguish_min_and_col(self):
        # V''(x) = 3 x^2 + a. En a=-1 : V''(0) = -1 (col), V''(1) = 2 (min).
        assert c.cusp_curvature(0.0, -1.0) == pytest.approx(-1.0)
        assert c.cusp_curvature(1.0, -1.0) == pytest.approx(2.0)


# --------------------------------------------------------------------------- #
#  Géométrie du cusp : équilibres, discriminant, bistable, plis
# --------------------------------------------------------------------------- #


class TestCuspGeometry:
    @pytest.mark.parametrize("a, b, expected", [
        (-3.0, 2.0, [(-2.0, True), (1.0, False)]),
        (-3.0, -2.0, [(-1.0, False), (2.0, True)]),
        (-12.0, 16.0, [(-4.0, True), (2.0, False)]),
        (-0.75, -0.25, [(-0.5, False), (1.0, True)]),
    ])
    def test_fold_has_two_distinct_equilibria(self, a, b, expected):
        eq = c.cusp_equilibria(a, b)
        assert len(eq) == 2
        for (x, stable), (expected_x, expected_stable) in zip(eq, expected):
            assert x == pytest.approx(expected_x)
            assert stable is expected_stable
        assert c.count_equilibria(a, b) == 2
        assert c.count_stable(a, b) == 1

    def test_cusp_triple_root_is_counted_once(self):
        assert c.cusp_equilibria(0.0, 0.0) == [(0.0, False)]
        assert c.count_equilibria(0.0, 0.0) == 1

    @pytest.mark.parametrize("sign", [-1.0, 1.0])
    def test_near_fold_distinct_roots_are_not_merged(self, sign):
        inside = c.cusp_equilibria(-3.0, sign * (2.0 - 1e-6))
        outside = c.cusp_equilibria(-3.0, sign * (2.0 + 1e-6))
        assert len(inside) == 3
        assert sum(stable for _, stable in inside) == 2
        assert len(outside) == 1
        assert outside[0][1] is True

    def test_equilibria_bistable_three_real_two_stable(self):
        # a=-1, b=0 : cubique x^3 - x = 0 => racines {-1, 0, 1}.
        # Stables : V''(-1)=2>0, V''(0)=-1<0 (col), V''(1)=2>0.
        eq = c.cusp_equilibria(-1.0, 0.0)
        xs = [round(x, 9) for x, _ in eq]
        stable = [s for _, s in eq]
        assert xs == [-1.0, 0.0, 1.0]
        assert stable == [True, False, True]

    def test_equilibria_sorted_by_x(self):
        # Le contrat documente un tri par x croissant.
        eq = c.cusp_equilibria(-2.0, 0.7)
        xs = [x for x, _ in eq]
        assert xs == sorted(xs)

    def test_equilibria_monostable_single_real(self):
        # a>0 (hors bistable) : une seule racine réelle, stable.
        eq = c.cusp_equilibria(1.0, 0.0)
        assert len(eq) == 1
        assert eq[0][1] is True  # stable

    def test_discriminant_sign_encodes_region(self):
        # Delta = -(4 a^3 + 27 b^2). Delta>0 => bistable.
        assert c.cusp_discriminant(-1.0, 0.0) == pytest.approx(4.0)  # >0
        assert c.cusp_discriminant(1.0, 0.0) == pytest.approx(-4.0)  # <0
        # Sur le pli (a=0, b=0) : Delta = 0 (frontière).
        assert c.cusp_discriminant(0.0, 0.0) == 0.0

    def test_in_bistable_region_matches_discriminant(self):
        assert c.in_bistable_region(-1.0, 0.0) is True
        assert c.in_bistable_region(1.0, 0.0) is False
        assert c.in_bistable_region(0.0, 0.0) is False  # Delta=0, strictement >

    def test_count_equilibria_and_stable(self):
        # Bistable : 3 équilibres dont 2 stables.
        assert c.count_equilibria(-1.0, 0.0) == 3
        assert c.count_stable(-1.0, 0.0) == 2
        # Monostable : 1 équilibre, 1 stable.
        assert c.count_equilibria(1.0, 0.0) == 1
        assert c.count_stable(1.0, 0.0) == 1

    def test_fold_lines_none_when_not_bistable(self):
        # Pas de pli si a >= 0 (région monostable).
        assert c.fold_lines(0.0) is None
        assert c.fold_lines(1.5) is None

    def test_fold_lines_symmetric_when_bistable(self):
        # b = +/- sqrt(-4 a^3 / 27), symétrique en 0.
        lo, hi = c.fold_lines(-3.0)
        assert lo < 0.0 < hi
        assert abs(lo + hi) < 1e-12  # symétrie ±
        # Valeur exacte pour a=-3 : sqrt(-4*(-27)/27) = sqrt(4) = 2.
        assert hi == pytest.approx(2.0)

    def test_bifurcation_curve_nan_outside_bistable(self):
        grid = np.array([-1.0, 0.0, 1.0])
        b_inf, b_sup = c.bifurcation_curve(grid)
        # a<0 : branches réelles ; a>=0 : NaN.
        assert np.isfinite(b_inf[0]) and np.isfinite(b_sup[0])
        assert np.isnan(b_inf[1]) and np.isnan(b_sup[1])
        assert np.isnan(b_inf[2]) and np.isnan(b_sup[2])
        # Symétrie ± sur la branche finie.
        assert abs(b_inf[0] + b_sup[0]) < 1e-12


# --------------------------------------------------------------------------- #
#  Relaxation gradient + lacet d'hystérésis (lacet de prédation)
# --------------------------------------------------------------------------- #


class TestRelaxationAndHysteresis:
    def test_relax_converges_to_basin_minimum(self):
        # a=-1, b=0 : minima en ±1. x0>0 => converge vers +1, x0<0 => vers -1.
        assert c.relax_to_equilibrium(0.5, -1.0, 0.0) == pytest.approx(1.0, abs=1e-3)
        assert c.relax_to_equilibrium(-0.5, -1.0, 0.0) == pytest.approx(-1.0, abs=1e-3)

    def test_relax_monostable_single_minimum(self):
        # a>0 : un seul minimum global ; la convergence est indépendante de x0.
        xstar = c.relax_to_equilibrium(3.0, 1.0, 0.0)
        assert xstar == pytest.approx(0.0, abs=1e-3)

    def test_hysteresis_loop_returns_aligned_array(self):
        # xs a la même forme que b_values (suivi pas-à-pas).
        b = np.linspace(-0.5, 0.5, 30)
        xs = c.hysteresis_loop(-1.0, b, x_start=-1.0, relax_steps=100)
        assert xs.shape == b.shape

    def test_loop_jumps_detects_branch_switches(self):
        # Un aller-retour en b à a<0 traverse deux plis : loop_jumps doit
        # localiser au moins les sauts catastrophiques (threshold large pour
        # tolérer la résolution numérique).
        b = np.concatenate([
            np.linspace(-0.6, 0.6, 60),
            np.linspace(0.6, -0.6, 60),
        ])
        xs = c.hysteresis_loop(-1.0, b, x_start=-1.0, relax_steps=150)
        jumps = c.loop_jumps(b, xs, threshold=0.5)
        # Au moins un saut détecté (la fonctionnalité = localiser les plis).
        assert len(jumps) >= 1
        # Tous les indices dans la plage valide de xs.
        assert all(1 <= j < len(xs) for j in jumps)

    def test_loop_jumps_empty_on_monotone_stable_path(self):
        # Sur un chemin monostable (a>0, pas de pli), pas de saut > threshold.
        b = np.linspace(-0.5, 0.5, 40)
        xs = c.hysteresis_loop(1.0, b, x_start=0.0, relax_steps=100)
        assert c.loop_jumps(b, xs, threshold=0.5) == []


# --------------------------------------------------------------------------- #
#  Représentant interne p_hat et baselines adverses
# --------------------------------------------------------------------------- #


class TestInternalRepresentation:
    def test_constant_velocity_tracker_anticipates_ramp(self):
        # Rampe linéaire de pente 1 : la vitesse EMA converge vers 1, donc
        # p_hat[t] -> obs[t] + lead après warmup.
        obs = np.arange(60, dtype=float)
        ph = c.constant_velocity_tracker(obs, lead=2, alpha=0.3)
        # En queue (warmup terminé), p_hat ≈ obs + lead*1.
        assert ph[-1] == pytest.approx(obs[-1] + 2.0, abs=0.5)

    def test_constant_velocity_tracker_aligned_shape(self):
        obs = _rng(0).standard_normal(25)
        ph = c.constant_velocity_tracker(obs, lead=1, alpha=0.4)
        assert ph.shape == obs.shape

    def test_persistence_tracker_lags_by_one(self):
        obs = np.arange(10, dtype=float)
        pt = c.persistence_tracker(obs)
        # p_hat[t] = obs[t-1] ; p_hat[0] = obs[0] (initialisation causale).
        assert pt[0] == obs[0]
        assert np.array_equal(pt[1:], obs[:-1])

    def test_cross_correlation_returns_symmetric_lag_range(self):
        rng = _rng(1)
        p = rng.standard_normal(40)
        t = rng.standard_normal(40)
        lags, corr = c.cross_correlation(p, t, max_lag=5)
        assert lags.tolist() == list(range(-5, 6))
        assert corr.shape == lags.shape
        # Corrélations normalisées : amplitude bornée autour de [-1, 1].
        assert np.all(np.abs(corr) <= 1.0 + 1e-9)

    def test_cross_correlation_self_peak_at_zero(self):
        # Auto-corrélation d'un signal avec lui-même : pic au lag 0.
        sig = _rng(2).standard_normal(50)
        lags, corr = c.cross_correlation(sig, sig, max_lag=6)
        assert c.peak_lag(lags, corr) == 0
        # Et la valeur au lag 0 est ~1 (corrélation parfaite normalisée).
        assert corr[6] == pytest.approx(1.0, abs=1e-6)

    def test_peak_lag_is_int_in_range(self):
        lags = np.arange(-4, 5)
        corr = _rng(3).standard_normal(9)
        pl = c.peak_lag(lags, corr)
        assert isinstance(pl, int)
        assert -4 <= pl <= 4

    def test_lead_error_positive_and_decreases_with_good_forecast(self):
        # lead_error(p_hat, target, lead) : MSE de p_hat[t] vs target[t+lead].
        target = np.arange(30, dtype=float)
        # Un « forecast » parfait = target lui-même (décalé) : erreur faible.
        perfect = target.copy()
        good = c.lead_error(perfect, target, lead=1)
        # Un forecast bruité : erreur plus forte.
        noisy = target + _rng(4).standard_normal(30) * 5
        bad = c.lead_error(noisy, target, lead=1)
        assert good >= 0.0
        assert bad > good

    def test_lead_error_zero_lag_is_plain_mse(self):
        # lead<=0 : MSE directe p_hat vs target (pas de décalage).
        p = np.array([1.0, 2.0, 3.0])
        t = np.array([1.0, 0.0, 3.0])
        # MSE = (0 + 4 + 0)/3.
        assert c.lead_error(p, t, lead=0) == pytest.approx(4.0 / 3.0)

    def test_moving_average_tracker_causal_and_lagging_on_ramp(self):
        # MA causale : sur une rampe, elle est systématiquement en dessous
        # (retard) après le warmup — l'adversaire « lisse » que p_hat doit battre.
        obs = np.arange(20, dtype=float)
        ma = c.moving_average_tracker(obs, window=5)
        assert ma.shape == obs.shape
        assert ma[-1] < obs[-1]  # retard

    def test_moving_average_tracker_window_one_equals_obs(self):
        # window=1 : la MA est l'observation elle-même (pas de lissage).
        obs = _rng(5).standard_normal(15)
        ma = c.moving_average_tracker(obs, window=1)
        assert np.allclose(ma, obs)

    def test_ar1_coefficient_ramp_approaches_one(self):
        # Une rampe pure (tendance déterministe) : AR(1) -> phi ~ 1.
        obs = np.arange(100, dtype=float)
        assert c.ar1_coefficient(obs) == pytest.approx(1.0, abs=1e-2)

    def test_ar1_coefficient_white_noise_below_one(self):
        # Bruit blanc iid : phi ~ 0 (pas d'autocorrélation).
        obs = _rng(6).standard_normal(2000)
        phi = c.ar1_coefficient(obs)
        assert abs(phi) < 0.1


# --------------------------------------------------------------------------- #
#  Pont cusp <-> trèfle (#19333-G) : tore, nœuds (2, n), Alexander
# --------------------------------------------------------------------------- #


class TestTorusAndTrefoil:
    """Invariants **mesurés** du pont cusp/trèfle.

    L'identification « la cubique cuspidale se relève en trèfle en polaires » est
    *citée* (hidden-phenomena, Michael & Kenta, 2026-10-03,
    https://hidden-phenomena.com/articles/trefoil) et n'est donc pas testée ici.
    Ce qui est testé est ce que le module **calcule** : le plongement du tore,
    les nombres d'enroulement du nœud ``(2, n)``, et le polynôme d'Alexander que
    ``knot_lean`` prouve pour le trèfle (``alexander_trefoil`` : ``X^2 - X + 1``).
    """

    def test_torus_points_respects_the_implicit_equation(self):
        # Tout point du plongement appartient au tore :
        # (sqrt(x^2 + y^2) - R)^2 + z^2 = r^2.
        R, r = 2.0, 1.0
        th = _rng(0).uniform(-np.pi, np.pi, 50)
        ph = _rng(1).uniform(-np.pi, np.pi, 50)
        x, y, z = c.torus_points(th, ph, R=R, r=r)
        radial = np.sqrt(x ** 2 + y ** 2)
        assert np.allclose((radial - R) ** 2 + z ** 2, r ** 2)

    def test_torus_points_landmarks(self):
        # phi = 0 -> z = 0 et rayon R + r ; theta = 0 -> x = R + r cos phi.
        x, y, z = c.torus_points(0.0, 0.0, R=2.0, r=1.0)
        assert float(x) == pytest.approx(3.0)
        assert float(y) == pytest.approx(0.0)
        assert float(z) == pytest.approx(0.0)

    def test_torus_knot_winding_is_the_two_n_signature(self):
        # 2 phi = n theta : theta s'enroule 2 fois, phi n fois — mesuré, pas
        # déclaré. C'est la signature 2-3 que le trèfle doit porter.
        for n in (3, 5, 7):
            theta, phi = c.torus_knot(n)
            assert c.torus_knot_winding(theta, phi) == (2, n)

    def test_torus_knot_is_closed_on_the_torus(self):
        # theta in [0, 4 pi] est le plus petit domaine qui referme la courbe :
        # premier et dernier points confondus dans R^3.
        theta, phi = c.torus_knot(3, points=601)
        x, y, z = c.torus_points(theta, phi)
        assert np.allclose([x[0], y[0], z[0]], [x[-1], y[-1], z[-1]])

    def test_trefoil_and_cinquefoil_are_distinct_knots(self):
        # Témoin négatif : le rapport 2 phi = 5 theta ne donne PAS le trèfle.
        t3, p3 = c.torus_knot(3)
        t5, p5 = c.torus_knot(5)
        assert c.torus_knot_winding(t3, p3) != c.torus_knot_winding(t5, p5)

    def test_alexander_trefoil_matches_the_lean_theorem(self):
        # knot_lean, Knots/AlexanderTrivial.lean : alexander_trefoil = X^2 - X + 1.
        assert np.allclose(c.alexander_torus_knot(3), [1.0, -1.0, 1.0])

    def test_alexander_cinquefoil_is_the_degree_four_alternating_polynomial(self):
        assert np.allclose(c.alexander_torus_knot(5), [1.0, -1.0, 1.0, -1.0, 1.0])

    def test_alexander_roots_trefoil_are_primitive_sixth_roots_of_unity(self):
        # Les racines de X^2 - X + 1 sont exp(+/- i pi/3) : les racines 6-ièmes
        # primitives de l'unité (phi(6) = 2, pas 3), d'où l'ordre 6 revendiqué.
        roots = c.alexander_roots_torus_knot(3)
        expected = np.array([np.exp(1j * np.pi / 3), np.exp(-1j * np.pi / 3)])
        assert np.allclose(np.sort_complex(roots), np.sort_complex(expected))

    def test_alexander_roots_cinquefoil_are_primitive_tenth_roots(self):
        # Témoin négatif, volet algébrique : les racines du cinquefoil sont les
        # racines 10-ièmes primitives de l'unité, pas les 6-ièmes — les deux
        # nœuds sont distingués par l'invariant même que knot_lean calcule.
        roots = c.alexander_roots_torus_knot(5)
        expected = np.array([np.exp(1j * np.pi * k / 5) for k in (1, 3, 7, 9)])
        assert np.allclose(np.sort_complex(roots), np.sort_complex(expected))

    def test_alexander_rejects_degenerate_order(self):
        with pytest.raises(ValueError):
            c.alexander_torus_knot(0)

    def test_milnor_number_of_the_cusp_is_two(self):
        # f = y^2 - x^3 : la jacobienne est (x^2, y), d'où la base {1, x} du
        # quotient et mu = 2 -- le A_2 d'Arnold, que la fonction énumère au lieu
        # de le déclarer.
        assert c.milnor_number_torus_singularity(3) == 2

    def test_milnor_number_grows_by_one_per_cusp(self):
        # A_{n-1} : mu = n - 1, et mu = 2g pour une singularité de courbe plane
        # irréductible (g = genre du nœud (2, n)).
        for n in (3, 5, 7, 9):
            assert c.milnor_number_torus_singularity(n) == n - 1

    def test_milnor_number_rejects_the_smooth_case(self):
        # y^2 - x est lisse : pas de singularité dont mesurer le nombre de Milnor.
        for n in (1, 0, -3):
            with pytest.raises(ValueError):
                c.milnor_number_torus_singularity(n)

    def test_seifert_matrix_size_is_the_milnor_number(self):
        # La fibre de Milnor de y^2 = x^n est une surface de Seifert du nœud
        # (2, n) : sa matrice a pour taille le nombre de Milnor, mesuré par
        # l'énumérateur -- pas une seconde valeur déclarée à côté.
        for n in (3, 5, 7, 9):
            V = c.seifert_matrix_torus_knot(n)
            assert V.shape == (c.milnor_number_torus_singularity(n),) * 2

    def test_seifert_matrix_rejects_even_order(self):
        # (2, n) n'est un nœud que pour n impair : sinon c'est un entrelacs.
        with pytest.raises(ValueError):
            c.seifert_matrix_torus_knot(4)

    def test_seifert_intersection_form_gives_the_knot_determinant(self):
        # det(V + V^T) = Delta(-1) = n pour le nœud torique (2, n) : la forme
        # d'intersection et le polynôme d'Alexander disent le même déterminant.
        for n in (3, 5, 7, 9):
            V = c.seifert_matrix_torus_knot(n)
            delta = c.alexander_from_seifert(V)
            determinant = int(round(np.linalg.det((V + V.T).astype(float))))
            assert determinant == n == int(round(np.polyval(delta, -1)))

    def test_alexander_from_seifert_matches_the_independent_organ(self):
        # Deux chemins indépendants : le déterminant de la matrice de Seifert et
        # la formule du nœud torique. Le désaccord serait un bug, pas un choix.
        for n in (3, 5, 7, 9, 11, 15):
            V = c.seifert_matrix_torus_knot(n)
            assert np.array_equal(c.alexander_from_seifert(V), c.alexander_torus_knot(n))

    def test_alexander_from_seifert_interpolates_the_determinant(self):
        # Le résultat est bien det(V - t V^T) : réévalué hors des points
        # d'interpolation, il rend le déterminant calculé directement.
        V = c.seifert_matrix_torus_knot(9)
        delta = c.alexander_from_seifert(V)
        for t in (-4, 3, 6, 10):
            attendu = round(np.linalg.det(V - t * V.T))
            assert round(np.polyval(delta, t)) == attendu
        assert c.alexander_from_seifert(np.zeros((0, 0), dtype=int)).tolist() == [1.0]

    def test_alexander_from_seifert_rejects_malformed_matrices(self):
        with pytest.raises(ValueError):
            c.alexander_from_seifert(np.zeros((2, 3), dtype=int))
        with pytest.raises(ValueError):
            c.alexander_from_seifert(np.array([[1.0, 0.5], [0.0, 1.0]]))

    def test_bareiss_determinant_is_exact(self):
        # _det_entier contre un calcul en rationnels (référence indépendante),
        # y compris les matrices qui exigent un échange de lignes.
        from fractions import Fraction

        def determinant_rationnel(M):
            A = [[Fraction(x) for x in ligne] for ligne in M.tolist()]
            determinant = Fraction(1)
            for k in range(len(A)):
                pivot = next((i for i in range(k, len(A)) if A[i][k] != 0), None)
                if pivot is None:
                    return Fraction(0)
                if pivot != k:
                    A[k], A[pivot] = A[pivot], A[k]
                    determinant = -determinant
                determinant *= A[k][k]
                for i in range(k + 1, len(A)):
                    facteur = A[i][k] / A[k][k]
                    for j in range(k, len(A)):
                        A[i][j] -= facteur * A[k][j]
            return determinant

        assert c._det_entier([]) == 1
        assert c._det_entier([[0, 1], [1, 0]]) == -1
        assert c._det_entier([[0, 0, 1], [0, 1, 0], [1, 0, 0]]) == -1
        assert c._det_entier([[1, 2], [2, 4]]) == 0
        generateur = np.random.default_rng(19333)
        for taille in (1, 2, 3, 5, 8):
            for _ in range(5):
                M = generateur.integers(-9, 10, size=(taille, taille))
                assert c._det_entier(M) == determinant_rationnel(M)

    def test_monodromy_of_the_trefoil_is_the_companion_matrix(self):
        V = c.seifert_matrix_torus_knot(3)
        h = c.monodromy_matrix(V)
        assert np.array_equal(h, np.array([[0, 1], [-1, 1]]))
        # L'identité qui définit la monodromie : V h = V^T.
        assert np.array_equal(V @ h, V.T)

    def test_monodromy_preserves_the_intersection_form(self):
        # h^T (V - V^T) h = V - V^T : la monodromie est symplectique pour la
        # forme d'intersection, à coefficients entiers exacts.
        for n in (3, 5, 9):
            V = c.seifert_matrix_torus_knot(n)
            h = c.monodromy_matrix(V)
            forme = V - V.T
            assert np.array_equal(h.T @ forme @ h, forme)

    def test_monodromy_eigenvalues_are_the_alexander_roots(self):
        # Valeurs propres de h : sur le monome x^j (j = 0..n-2), l'action
        # ponderee (x, y) -> (exp(2 i pi / n) x, -y) donne exp(i pi (2j + 2 + n) / n).
        # Ce sont les racines de Delta -- racines 2n-iemes de l'unite, toutes
        # primitives quand n est premier -- : la quasi-unipotence est mesurée sur
        # la matrice, pas déclarée.
        for n in (3, 5, 7, 9):
            h = c.monodromy_matrix(c.seifert_matrix_torus_knot(n))
            valeurs_propres = np.linalg.eigvals(h)
            attendues = np.exp((2 * np.arange(n - 1) + 2 + n) * 1j * np.pi / n)
            for racine in attendues:
                assert float(np.min(np.abs(valeurs_propres - racine))) < 1e-9
            for racine in c.alexander_roots_torus_knot(n):
                assert float(np.min(np.abs(valeurs_propres - racine))) < 1e-6

    def test_monodromy_order_is_twice_n(self):
        # h^6 = Id pour le trèfle, h^10 pour le cinquefoil, et pas avant :
        # l'ordre mesuré vaut 2 n -- ni mu, ni 2 mu.
        for n in (3, 5, 7, 9):
            V = c.seifert_matrix_torus_knot(n)
            assert c.monodromy_order(V) == 2 * n

    def test_monodromy_order_respects_its_search_bound(self):
        V = c.seifert_matrix_torus_knot(5)
        with pytest.raises(ValueError, match="borne de recherche"):
            c.monodromy_order(V, max_power=5)
        with pytest.raises(ValueError):
            c.monodromy_order(V, max_power=0)

    def test_monodromy_rejects_matrices_without_an_integer_inverse(self):
        # det = -2 : l'inverse n'est pas entière ; matrice nulle : pas inversible ;
        # matrice non carrée ou vide : pas de monodromie.
        with pytest.raises(ValueError):
            c.monodromy_matrix(np.array([[1, 2], [3, 4]]))
        with pytest.raises(ValueError):
            c.monodromy_matrix(np.zeros((2, 2), dtype=int))
        with pytest.raises(ValueError):
            c.monodromy_matrix(np.zeros((2, 3), dtype=int))
        with pytest.raises(ValueError):
            c.monodromy_matrix(np.zeros((0, 0), dtype=int))


def test_importing_catastrophe_does_not_pull_matplotlib():
    """Le module documente « numpy uniquement » : le tracé s'importe *dans* la
    fonction, jamais en tête de module.

    Le garde se mesure dans un interpréteur neuf : dans le processus de test,
    matplotlib est déjà chargé par d'autres suites, et l'assertion y serait
    vraie sans rien prouver.
    """
    import subprocess

    # ``_ROOT`` est le paquet ``ict/`` lui-meme ; c'est son parent qui rend
    # ``import ict`` resolvable dans un interpreteur neuf.
    series_root = os.path.dirname(_ROOT)
    code = (
        f"import sys; sys.path.insert(0, {series_root!r}); import ict.catastrophe; "
        "assert 'matplotlib' not in sys.modules, 'matplotlib imported eagerly'"
    )
    proc = subprocess.run(
        [sys.executable, "-c", code],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert proc.returncode == 0, proc.stderr
