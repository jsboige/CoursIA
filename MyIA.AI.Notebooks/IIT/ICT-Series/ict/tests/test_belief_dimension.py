"""Temoins chiffres de :mod:`ict.belief_dimension` (issue #29820).

Trois familles de temoins, chacune avec la plage d'echelles ecrite :

- **positif exact** : processus de Sierpinski (Jurgens & Crutchfield 2021,
  App. D), dont l'ensemble des croyances est un gasket exact ;
- **positifs publies** : Mess3 de Marzen & Crutchfield 2017 (Fig. 1), et
  ``nond`` ;
- **negatifs et piege** : ``x = 1/3`` (ensemble fini), mesure de Dirac
  (emission qui revele l'etat), ``alpha = 1/3`` (recouvrement des
  applications, ou la formule de Lyapunov sature).

Deux protocoles de comptage de boites :

- par defaut : plongement isometrique, ``n`` dans :data:`DEFAULT_NS`
  (``32 * 2^(j/8)``, ``j = 0 .. 31``, soit ``[32, 512)``) ;
- Marzen : coordonnees barycentriques, ``n`` dans :data:`MARZEN_NS`
  (``1 .. 300``, lineaire).

Le 1,8 publie pour Mess3 ``x = 0,15`` n'est **pas** reproduit : les deux
protocoles rendent 1,42-1,43 pour la lecture du module ; la lecture
transposee donne environ 1,40 avec le protocole de Marzen.
Le test fige la valeur mesuree et l'ecart, il ne force pas le chiffre publie.

Les matrices de Marzen sont stochastiques en colonnes. ``mess3_marzen`` en est
la lecture en lignes (Jurgens, Eq. 16) ; sa transposee decrit l'automate
imprime, ou l'emission est portee par l'etat de depart. Meme processus observe,
croyances images affines par ``eta -> eta M``.

Compatible Python 3.9 et numpy < 2.
"""

from __future__ import annotations

import numpy as np
import pytest

from ict import belief_dimension as bd
from ict.bench_factorise import Mess3Canonical, Mess3Marzen, ProcessError

LOG3_LOG2 = np.log(3.0) / np.log(2.0)

# Profondeur 13 : arbre ternaire complet de 797 161 croyances, la valeur
# par defaut de ``belief_dimension_report`` (``max_points = 1e6``).
DEPTH = 13
# Protocole de Marzen (n <= 300) : la profondeur 12 (265 720 croyances) rend
# les memes valeurs a 0,005 pres, pour un tiers du temps.
MARZEN_DEPTH = 12
# Temoins degeneres : l'orbite est un point, la correlation la compte en
# paires (cout quadratique) ; 3000 pas suffisent.
SMALL_ORBIT = 3000


@pytest.fixture(scope="module")
def sierpinski_sym():
    return bd.belief_dimension_report(bd.sierpinski(1.0 / 6.0, 2.0))


@pytest.fixture(scope="module")
def sierpinski_asym():
    return bd.belief_dimension_report(bd.sierpinski(0.25, 2.0))


@pytest.fixture(scope="module")
def mess3_015():
    return bd.belief_dimension_report(bd.mess3_marzen(0.15, 0.6))


@pytest.fixture(scope="module")
def mess3_005_tree():
    return bd.belief_tree(bd.mess3_marzen(0.05, 0.6), MARZEN_DEPTH)


# --- Tenseurs d'aretes -------------------------------------------------------


@pytest.mark.parametrize(
    "w",
    [
        bd.mess3_marzen(0.15, 0.6),
        bd.mess3_marzen(0.05, 0.6),
        bd.nond(),
        bd.sierpinski(1.0 / 6.0, 2.0),
        bd.sierpinski(0.25, 2.0),
    ],
)
def test_edge_tensors_are_row_stochastic(w):
    bd.check_edge_tensor(w)
    np.testing.assert_allclose(w.sum(axis=(1, 2)), 1.0, atol=1e-12)


def test_check_edge_tensor_rejects_invalid():
    with pytest.raises(ProcessError):
        bd.check_edge_tensor(np.ones((3, 3, 2)))
    with pytest.raises(ProcessError):
        bd.check_edge_tensor(np.zeros((3, 2, 2)))
    bad = bd.nond().copy()
    bad[0, 2, 0] = -0.5
    bad[0, 0, 0] = 1.5
    with pytest.raises(ProcessError):
        bd.check_edge_tensor(bad)


def test_sierpinski_maps_are_homotheties():
    """Chaque T(y) a des sommes de lignes constantes p(y) : homothetie exacte."""
    w = bd.sierpinski(0.25, 2.0)
    for y, p in enumerate((0.5, 0.25, 0.25)):
        np.testing.assert_allclose(w[:, :, y].sum(axis=1), p, atol=1e-12)


def test_mess3_marzen_matches_bench_generator():
    """Le tenseur du module et la filtration du generateur concordent."""
    gen = Mess3Marzen(x=0.15, alpha=0.6)
    w = bd.mess3_marzen(0.15, 0.6)
    np.testing.assert_allclose(w, gen.edge_tensor(), atol=0.0)
    _, obs = gen.sample(200, seed=3)
    beliefs = gen.beliefs(obs)
    eta = gen.stationary()
    for k, y in enumerate(obs):
        v = eta @ w[:, :, y]
        eta = v / v.sum()
        np.testing.assert_allclose(eta, beliefs[k], atol=1e-10)


def _words_and_beliefs(w, depth):
    """Probabilites et croyances a posteriori des mots de longueur ``1 .. depth``.

    Rend deux tableaux dans un ordre commun a deux tenseurs de meme alphabet
    (mots enumeres par longueur, puis par symbole et par parent). La loi
    initiale est uniforme : elle est stationnaire pour le Mess3 symetrique.
    """
    level = np.full((1, w.shape[0]), 1.0 / w.shape[0])
    probs, beliefs = [], []
    parent_probs = np.ones(1)
    for _ in range(depth):
        lev = np.vstack([level @ w[:, :, y] for y in range(w.shape[2])])
        conditional = lev.sum(axis=1)
        parent_probs = np.tile(parent_probs, w.shape[2]) * conditional
        probs.append(parent_probs)
        level = lev / conditional[:, None]
        beliefs.append(level)
    return np.concatenate(probs), np.vstack(beliefs)


@pytest.mark.parametrize("x, band", [(0.15, (1.35, 1.48)), (0.05, (1.75, 2.05))])
def test_mess3_two_readings_same_process(x, band):
    """Deux lectures des matrices de Marzen, un seul processus observe.

    ``mess3_marzen`` est leur lecture en lignes ; la transposee est celle de
    leur automate (emission portee par l'etat de depart, comme pour ``nond``).
    Les 363 mots de longueur 1 a 5 ont les memes probabilites, les croyances
    sont images affines par ``eta -> eta M``, et le comptage de boites rend
    la meme dimension a 0,06 pres.
    """
    w = bd.mess3_marzen(x, 0.6)
    wt = np.ascontiguousarray(w.transpose(1, 0, 2))
    bd.check_edge_tensor(wt)
    m = w.sum(axis=2)
    np.testing.assert_allclose(wt.sum(axis=2), m, atol=1e-15)
    emission = wt.sum(axis=1)
    np.testing.assert_allclose(np.diag(emission), 0.6, atol=1e-15)
    np.testing.assert_allclose(
        emission.sum(axis=1) - np.diag(emission), 0.4, atol=1e-15
    )
    p1, b1 = _words_and_beliefs(w, 5)
    p2, b2 = _words_and_beliefs(wt, 5)
    assert p1.shape == (363,)
    np.testing.assert_allclose(p1, p2, atol=1e-14)
    aff = b1 @ m
    aff /= aff.sum(axis=1, keepdims=True)
    np.testing.assert_allclose(aff, b2, atol=1e-13)
    dims = []
    for tensor in (w, wt):
        pts = bd.belief_tree(tensor, MARZEN_DEPTH)
        result = bd.box_counting_dimension(
            pts, ns=bd.MARZEN_NS, embedding="barycentric"
        )
        dims.append(result.dimension)
    assert abs(dims[0] - dims[1]) < 0.06
    for d in dims:
        assert band[0] < d < band[1]


def test_mess3_dimension_decreases_with_x(mess3_005_tree):
    """A ``alpha = 0,6``, le 1,8 publie est approche vers ``x = 0,09``.

    Protocole de Marzen : la dimension decroit de 1,88 (``x = 0,05``) a 1,05
    (``x = 0,20``). Cela situe le chiffre publie dans la famille de processus ;
    cela n'en etablit pas la cause. Ce temoin utilise la lecture du module.
    """
    dims = {}
    for x in (0.05, 0.09, 0.15, 0.20):
        pts = (
            mess3_005_tree if x == 0.05
            else bd.belief_tree(bd.mess3_marzen(x, 0.6), MARZEN_DEPTH)
        )
        result = bd.box_counting_dimension(
            pts, ns=bd.MARZEN_NS, embedding="barycentric"
        )
        dims[x] = result.dimension
    d005, d009, d015, d020 = (dims[x] for x in (0.05, 0.09, 0.15, 0.20))
    assert d005 > d009 > d015 > d020
    assert 1.75 < d009 < 1.90
    assert 1.0 < d020 < 1.15


def test_mess3_canonical_no_longer_attributed_to_marzen():
    doc = " ".join((Mess3Canonical.__doc__ or "").split())
    assert "n'est **pas** le Mess3 de Marzen" in doc
    assert "Mess3Marzen" in doc


def test_belief_tree_has_same_points_as_msp():
    """``belief_tree`` (sans deduplication) et ``msp_points`` : memes croyances."""
    w = bd.mess3_marzen(0.15, 0.6)
    a = np.unique(np.round(bd.belief_tree(w, 6), 10), axis=0)
    b = np.unique(np.round(bd.msp_points(w, 6), 10), axis=0)
    assert a.shape == b.shape
    np.testing.assert_allclose(a, b, atol=1e-10)
    assert bd.belief_tree(w, 6).shape[0] == (3**6 - 1) // 2


def test_tree_depth_for():
    assert bd.tree_depth_for(3, 1_000_000) == 13
    assert bd.tree_depth_for(2, 1_000_000) == 19
    assert (3**13 - 1) // 2 <= 1_000_000 < (3**14 - 1) // 2


def test_occupied_boxes_matches_unique():
    rng = np.random.default_rng(0)
    coords = rng.random((5000, 2))
    for n in (7, 64, 300):
        idx = np.clip(np.floor(coords * n), 0, n - 1).astype(np.int64)
        ref = np.unique(idx, axis=0).shape[0]
        assert bd._occupied_boxes(coords, n) == ref


def test_simplex_coordinates_isometric():
    """Le plongement isometrique conserve les distances, a une homothetie pres."""
    rng = np.random.default_rng(1)
    pts = rng.dirichlet(np.ones(4), size=50)
    q = bd.simplex_coordinates(pts)
    assert q.shape == (50, 3)
    assert q.min() >= -1e-12 and q.max() <= 1.0 + 1e-12
    d_raw = np.linalg.norm(pts[:, None] - pts[None], axis=2)
    d_iso = np.linalg.norm(q[:, None] - q[None], axis=2)
    mask = d_raw > 0
    ratio = d_iso[mask] / d_raw[mask]
    np.testing.assert_allclose(ratio, ratio[0], rtol=1e-10)
    with pytest.raises(ProcessError):
        bd.simplex_coordinates(pts, embedding="polar")


def test_default_ns_is_semi_open_octave_grid():
    ns = np.array(bd.DEFAULT_NS)
    assert ns[0] == 32 and ns[-1] < 512
    assert len(ns) == 32
    np.testing.assert_allclose(np.diff(np.log2(ns)), 1.0 / 8.0, atol=0.04)


# --- Positif exact : Sierpinski ----------------------------------------------


def test_sierpinski_box_counting(sierpinski_sym):
    box = sierpinski_sym.box
    assert abs(box.dimension - LOG3_LOG2) < 0.05
    assert abs(box.drift) < 0.05
    assert box.resolved and not box.saturated


def test_sierpinski_lyapunov(sierpinski_sym):
    assert abs(sierpinski_sym.lyapunov - LOG3_LOG2) < 0.05
    # homotheties de rapport 1/2 : deux exposants egaux a -log 2
    np.testing.assert_allclose(sierpinski_sym.exponents, -np.log(2.0), atol=1e-9)
    np.testing.assert_allclose(sierpinski_sym.h_mu, np.log(3.0), atol=1e-2)


def test_sierpinski_correlation(sierpinski_sym):
    assert abs(sierpinski_sym.correlation.dimension - LOG3_LOG2) < 0.05
    assert sierpinski_sym.flags == ()


def test_sierpinski_asymmetric_separates_d0_d1_d2(sierpinski_asym):
    """Meme support (d0 = 1,585), mesure non uniforme : d1 = 1,5, d2 = 1,415."""
    r = sierpinski_asym
    assert abs(r.box.dimension - LOG3_LOG2) < 0.05
    assert abs(r.lyapunov - 1.5) < 0.05
    assert abs(r.correlation.dimension - np.log2(8.0 / 3.0)) < 0.07
    assert r.box.dimension > r.lyapunov > r.correlation.dimension


def test_marzen_protocol_overestimates_sierpinski():
    """Protocole de Marzen (barycentrique, n = 1..300) : 1,66 sur le gasket exact.

    Le plongement isometrique ramene la meme grille a 1,59 : le biais tient
    surtout au cisaillement barycentrique, sur lequel la grille s'aligne.
    """
    pts = bd.belief_tree(bd.sierpinski(1.0 / 6.0, 2.0), MARZEN_DEPTH)
    bary = bd.box_counting_dimension(pts, ns=bd.MARZEN_NS, embedding="barycentric")
    iso = bd.box_counting_dimension(pts, ns=bd.MARZEN_NS)
    assert 1.62 < bary.dimension < 1.70
    assert abs(iso.dimension - LOG3_LOG2) < 0.05


# --- Positifs publies : Marzen & Crutchfield 2017, Fig. 1 --------------------


def test_mess3_x005_reproduces_marzen(mess3_005_tree):
    """Fig. 1 droite : 1,9 publie. Plage : n = 1..300, barycentrique (App. A)."""
    box = bd.box_counting_dimension(
        mess3_005_tree, ns=bd.MARZEN_NS, embedding="barycentric"
    )
    assert abs(box.dimension - 1.9) < 0.15


def test_mess3_x005_default_protocol():
    """Protocole par defaut : 1,95 a la profondeur 13, resolution limitee."""
    pts = bd.belief_tree(bd.mess3_marzen(0.05, 0.6), DEPTH)
    box = bd.box_counting_dimension(pts)
    assert abs(box.dimension - 1.9) < 0.15
    assert not box.resolved


def test_mess3_x015_published_value_not_reproduced(mess3_015):
    """Fig. 1 milieu : 1,8 publie, 1,42-1,43 mesure par les deux protocoles.

    La valeur est stable entre les profondeurs 12 et 14 ; les pentes locales
    et la lecture transposee restent proches de 1,4. L'ecart au chiffre
    publie est documente, pas masque.
    """
    pts = bd.belief_tree(bd.mess3_marzen(0.15, 0.6), MARZEN_DEPTH)
    marzen = bd.box_counting_dimension(pts, ns=bd.MARZEN_NS, embedding="barycentric")
    for d in (mess3_015.box.dimension, marzen.dimension):
        assert 1.38 < d < 1.48
        assert abs(d - 1.8) > 0.3


def test_mess3_x015_dimension_hierarchy(mess3_015):
    """d0 >= dGamma >= d2 : comptage 1,43, Lyapunov 1,35, correlation 1,23."""
    r = mess3_015
    assert r.box.dimension >= r.lyapunov >= r.correlation.dimension
    assert r.flags == ()


def test_nond_is_countable():
    """``nond`` : 0,3 publie, mais l'ensemble est denombrable (dimension 0).

    Quelques dizaines de croyances distinctes : le comptage rend 0,3 sur
    une plage finie et se signale sature, non resolu ; Lyapunov vaut 0.
    """
    r = bd.belief_dimension_report(bd.nond())
    assert r.box.n_distinct < 100
    assert 0.2 < r.box.dimension < 0.45
    assert r.lyapunov == 0.0
    assert "box-saturated" in r.flags
    assert "box-unresolved" in r.flags
    assert "disagreement" in r.flags


# --- Negatifs et piege -------------------------------------------------------


def test_mess3_x_one_third_is_finite():
    """``x = 1/3`` : applications constantes, ensemble fini, dimension 0."""
    r = bd.belief_dimension_report(
        bd.mess3_marzen(1.0 / 3.0, 0.6), depth=8, n_orbit=SMALL_ORBIT
    )
    assert r.box.n_distinct <= 4
    assert r.box.dimension < 0.1
    assert r.lyapunov == 0.0
    assert "box-saturated" in r.flags


def test_dirac_measure_is_zero():
    """Emission qui revele l'etat d'arrivee : chaque croyance est un Dirac."""
    w = Mess3Marzen(x=0.15, alpha=1.0).edge_tensor()
    r = bd.belief_dimension_report(w, depth=8, n_orbit=SMALL_ORBIT)
    assert r.box.n_distinct <= 4
    assert r.box.dimension < 0.1
    assert r.lyapunov == 0.0


@pytest.mark.parametrize("x, saturates", [(0.10, True), (0.15, False)])
def test_alpha_one_third_overlap_is_flagged(x, saturates):
    """``alpha = 1/3`` : point fixe unique, Lyapunov majore (Jurgens §V).

    Le test exige que le desaccord soit detecte, pas masque.
    """
    r = bd.belief_dimension_report(
        bd.mess3_marzen(x, 1.0 / 3.0), depth=8, n_orbit=SMALL_ORBIT
    )
    assert r.box.dimension < 0.1
    assert r.lyapunov > 1.5
    assert "disagreement" in r.flags
    assert ("lyapunov-saturated" in r.flags) is saturates
