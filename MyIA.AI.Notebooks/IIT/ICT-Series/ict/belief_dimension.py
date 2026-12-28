"""Dimension de l'ensemble des croyances d'un processus cache (issue #29820).

L'axe F-Lens affirme que l'ensemble des croyances d'un processus cache --
l'attracteur de sa *mixed-state presentation* (MSP) -- peut avoir une
dimension fractionnaire. Ce module la **mesure**, par trois estimateurs dont
les desaccords sont eux-memes un diagnostic :

1. **Comptage de boites** (dimension de support, d0) sur l'arbre complet des
   croyances, sans deduplication (:func:`belief_tree`, comme Marzen &
   Crutchfield 2017, App. A) : boites de cote ``eps = 1/n``, regression
   lineaire de ``log N_eps`` sur ``log 1/eps``. Deux protocoles :

   - **par defaut** : plongement isometrique du simplexe
     (:func:`simplex_coordinates`) et grille :data:`DEFAULT_NS`, quatre
     octaves semi-ouvertes a phase uniforme. Rend 1,581 sur le Sierpinski
     exact (``log 3 / log 2 = 1,585``), derive nulle ;
   - **Marzen** : coordonnees barycentriques et :data:`MARZEN_NS`
     (``n = 1 .. 300``), pour reproduire leurs chiffres. Rend 1,66 sur le
     meme Sierpinski : la grille s'aligne sur les cotes du triangle cisaille
     et les grosses boites portent une correction de taille finie, deux
     effets qui majorent la pente.
2. **Dimension de Lyapunov** de l'IFS des mises a jour bayesiennes (Jurgens &
   Crutchfield 2021, Eq. 13) : taux d'entropie ``h_mu`` et spectre de
   Lyapunov (methode de pull-back avec reorthonormalisation QR, App. E),
   tous deux le long d'une orbite du jeu du chaos. Elle estime la dimension
   d'information d1, et la **majore** des que les applications de mise a jour
   se recouvrent (Jurgens, Eq. 14).
3. **Dimension de correlation** (d2) sur la meme orbite, donc ponderee par la
   mesure invariante (la mesure de Blackwell).

Pour une mesure auto-similaire sous condition d'ouvert, ``d0 >= d1 >= d2``,
avec egalite quand la mesure est uniforme sur l'attracteur. Le processus de
Sierpinski asymetrique (``a = 1/4``) separe les trois ; le symetrique
(``a = 1/6``) les confond a ``log 3 / log 2``.

Conventions (identiques a ``build_msp`` en mode Mealy) :

- tenseur d'aretes ``W[s, s', y] = P(s_{t+1} = s', y_t = y | s_t = s)``,
  stochastique en lignes : ``W.sum(axis=(1, 2)) == 1`` ;
- croyance = vecteur ligne ``eta`` du simplexe ; mise a jour
  ``f_y(eta) = eta W[:, :, y] / (eta W[:, :, y] 1)``, de probabilite
  ``p_y(eta) = eta W[:, :, y] 1`` (Jurgens, Eq. 4-5).

Sources (gisement bibliographique, lues) :

- Marzen & Crutchfield 2017, *Nearly maximally predictive features and their
  dimensions*, arXiv:1702.08565 -- Fig. 1, App. A (matrices de ``nond`` et de
  Mess3, protocole de comptage de boites, dimensions publiees 0,3 ; 1,8 ;
  1,9). Etat de la reproduction :

  - Mess3 ``x = 0,05``, ``alpha = 0,6`` : 1,88 avec leur protocole (1,9
    publie), 1,95 avec le protocole par defaut. **Reproduit.**
  - Mess3 ``x = 0,15``, ``alpha = 0,6`` : 1,42-1,43 avec les deux protocoles,
    stable entre les profondeurs 12 et 14 de l'arbre, cette derniere
    correspondant au nombre de points dessines sur la figure ; les pentes
    locales aux echelles testees restent proches de 1,4 (1,8 publie).
    **Non reproduit.** La hierarchie
    ``d0 >= d1 >= d2`` est respectee (Lyapunov 1,35, correlation 1,23).
  - ``nond`` : 0,42 avec leur protocole, 0,30 avec le protocole par defaut
    (0,3 publie). Ce chiffre n'est pas une dimension : voir les pieges.
  - Les profondeurs et lectures testees ne suffisent pas a expliquer l'ecart. Les
    matrices de Mess3 sont stochastiques en colonnes chez Marzen : le tenseur
    de :func:`mess3_marzen` en est la lecture en lignes (Jurgens, Eq. 16), sa
    transposee decrit l'automate imprime. Meme processus observe, nuages
    images affines par ``eta -> eta M``, ou ``M`` est la matrice de
    transition ; avec leur protocole, 1,43 et 1,40
    pour ``x = 0,15``, 1,88 et 1,85 pour ``x = 0,05``. A ``alpha = 0,6``, la
    valeur 1,8 est atteinte pour ``x`` voisin de 0,09 : cela situe le chiffre
    publie dans la famille, sans en etablir la cause.
- Jurgens & Crutchfield 2021, *Divergent predictive states*, arXiv:2102.10487
  -- Eq. 12-14 (dimension de Lyapunov), Eq. 16 (Mess3), App. D (processus de
  Sierpinski), App. E (spectre de Lyapunov d'un IFS).

Pieges documentes, que les temoins de ``tests/test_belief_dimension.py``
rendent visibles au lieu de les masquer :

- ``nond`` : son ensemble de croyances est denombrable (une suite qui
  converge geometriquement), sa vraie dimension est 0. Il n'a que quelques
  dizaines de croyances distinctes : le comptage de boites sur une plage
  finie rend 0,3-0,4 selon la plage, et il est signale sature et non resolu ;
  la dimension de Lyapunov vaut 0. Le desaccord est signale.
- Mess3 a ``alpha = 1/3`` : les trois applications sont identiques, l'orbite
  converge vers un point fixe (dimension 0), mais la formule de Lyapunov
  sature a 2 pour ``x`` petit (Jurgens §V). Le desaccord est signale.
- Mess3 a ``x = 1/3`` : les applications sont constantes, l'ensemble des
  croyances est fini (dimension 0) ; les deux estimateurs rendent 0.

Compatible Python 3.9 et numpy < 2 (contrainte de la CI ``ict``).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Optional, Sequence, Tuple

import numpy as np
from scipy.spatial import cKDTree

from .bench_factorise import Mess3Marzen, ProcessError
from .mixed_state import build_msp

Array = np.ndarray

__all__ = [
    "check_edge_tensor",
    "mess3_marzen",
    "nond",
    "sierpinski",
    "stationary_distribution",
    "msp_points",
    "belief_tree",
    "DEFAULT_NS",
    "MARZEN_NS",
    "EMBEDDINGS",
    "simplex_coordinates",
    "BoxCountResult",
    "box_counting_dimension",
    "CorrelationResult",
    "correlation_dimension",
    "IFSOrbit",
    "ifs_orbit",
    "entropy_rate",
    "lyapunov_spectrum",
    "lyapunov_dimension",
    "BeliefDimensionReport",
    "tree_depth_for",
    "belief_dimension_report",
]


# --- Tenseurs d'aretes -------------------------------------------------------


def check_edge_tensor(w: Array, atol: float = 1e-10) -> None:
    """Verifie qu'un tenseur d'aretes ``W[s, s', y]`` est une chaine cachee valide.

    Entrees positives ou nulles, et chaque ligne ``s`` somme a 1 sur
    ``(s', y)``. Leve :class:`ProcessError` sinon.
    """
    w = np.asarray(w, dtype=float)
    if w.ndim != 3 or w.shape[0] != w.shape[1]:
        raise ProcessError(
            f"tenseur d'aretes attendu de forme (N, N, k), recu {w.shape}"
        )
    if np.any(w < -atol):
        raise ProcessError("tenseur d'aretes : entree negative")
    rows = w.sum(axis=(1, 2))
    if not np.allclose(rows, 1.0, atol=atol):
        raise ProcessError(
            f"tenseur d'aretes : sommes de lignes {rows}, attendu 1"
        )


def mess3_marzen(x: float = 0.15, alpha: float = 0.6) -> Array:
    """Tenseur d'aretes du Mess3 de Marzen & Crutchfield 2017 (App. A).

    Delegue a :class:`ict.bench_factorise.Mess3Marzen`, source unique des
    matrices. Fig. 1 (milieu) : ``x = 0.15, alpha = 0.6`` ; Fig. 1 (droite) :
    ``x = 0.05, alpha = 0.6``.
    """
    w = Mess3Marzen(x=x, alpha=alpha).edge_tensor()
    check_edge_tensor(w)
    return w


def nond() -> Array:
    """Tenseur d'aretes du processus ``nond`` (Marzen & Crutchfield 2017, App. A).

    Marzen imprime ``T(0)`` et ``T(1)`` dans la convention ou les **colonnes**
    somment a 1 ; on les transpose pour la convention en lignes de ce module.
    Etats A, B, C : A emet 0 et va en C ; B emet 1 et va en A ou B (1/2
    chacun) ; C emet 1 et va en A, B ou C (1/3 chacun).
    """
    t0 = np.array([[0.0, 0.0, 1.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]])
    t1 = np.array(
        [
            [0.0, 0.0, 0.0],
            [0.5, 0.5, 0.0],
            [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0],
        ]
    )
    w = np.stack([t0, t1], axis=2)
    check_edge_tensor(w)
    return w


def sierpinski(a: float = 1.0 / 6.0, s: float = 2.0) -> Array:
    """Tenseur d'aretes du processus de Sierpinski (Jurgens & Crutchfield 2021, App. D).

    Chaque ``T(y)`` a des sommes de lignes constantes ``p(y)``, donc chaque
    application de mise a jour est affine sur le simplexe : une contraction de
    rapport ``1/s`` vers un sommet. ``p(0) = a s`` et
    ``p(1) = p(2) = (1 - a s) / 2``.

    - ``s = 2, a = 1/6`` : probabilites egales, dimension ``log 3 / log 2``
      (d0 = d1 = d2 = 1,585).
    - ``s = 2, a = 1/4`` : ``p = (1/2, 1/4, 1/4)``, d0 = 1,585, d1 = 1,5,
      d2 = 1,415.

    La troisieme ligne de ``T(2)`` est reconstruite par la contrainte de
    sommes de lignes constantes (le texte extrait du papier la tronque).
    """
    if s < 1.0:
        raise ProcessError(f"sierpinski : s doit etre >= 1, recu {s}")
    if not 0.0 < a * s < 1.0:
        raise ProcessError(f"sierpinski : a*s doit etre dans (0, 1), recu {a * s}")
    q = 1.0 - a * s
    t0 = np.array(
        [
            [a, 0.0, a * (s - 1.0)],
            [0.0, a, a * (s - 1.0)],
            [0.0, 0.0, a * s],
        ]
    )
    t1 = np.array(
        [
            [q / 2.0, 0.0, 0.0],
            [q * (s - 1.0) / (2.0 * s), q / (2.0 * s), 0.0],
            [q * (s - 1.0) / (2.0 * s), 0.0, q / (2.0 * s)],
        ]
    )
    t2 = np.array(
        [
            [q / (2.0 * s), q * (s - 1.0) / (2.0 * s), 0.0],
            [0.0, q / 2.0, 0.0],
            [0.0, q * (s - 1.0) / (2.0 * s), q / (2.0 * s)],
        ]
    )
    w = np.stack([t0, t1, t2], axis=2)
    check_edge_tensor(w)
    return w


def stationary_distribution(w: Array) -> Array:
    """Distribution stationnaire de la chaine des etats ``M = sum_y W[:, :, y]``."""
    m = np.asarray(w, dtype=float).sum(axis=2)
    vals, vecs = np.linalg.eig(m.T)
    i = int(np.argmin(np.abs(vals - 1.0)))
    pi = np.real(vecs[:, i])
    pi = np.abs(pi) / np.abs(pi).sum()
    return pi


def msp_points(w: Array, depth: int, prior: Optional[Array] = None) -> Array:
    """Toutes les croyances de la MSP en arbre jusqu'a ``depth`` niveaux.

    Reutilise :func:`ict.mixed_state.build_msp` (mode Mealy). ``depth`` est le
    nombre de niveaux (profondeurs 0 a ``depth - 1``) ; le prior par defaut est
    la distribution stationnaire. Rend un tableau ``(n_points, N)``.
    """
    check_edge_tensor(w)
    if prior is None:
        prior = stationary_distribution(w)
    msp = build_msp(
        generator=None,
        max_depth=depth,
        obs_alphabet=range(w.shape[2]),
        prior=np.asarray(prior, dtype=float),
        edge_tensor=w,
    )
    return np.vstack([b for level in msp.nodes for b in level])


def belief_tree(w: Array, depth: int, prior: Optional[Array] = None) -> Array:
    """Arbre complet des croyances, sans deduplication, calcule par niveaux.

    C'est l'objet que compte Marzen & Crutchfield 2017 : les 2 391 484 etats
    de la Fig. 1 (milieu) sont ``(3^14 - 1) / 2``, l'arbre ternaire complet
    de 14 niveaux. Les branches de probabilite nulle sont coupees. Les points
    distincts sont ceux de :func:`msp_points` (meme arbre, deduplique par
    niveau par ``build_msp``) ; le comptage de boites ne depend pas des
    doublons. Cette version vectorisee permet les profondeurs 12 a 14, que la
    convergence exige pour les attracteurs qui remplissent le simplexe.

    Taille : jusqu'a ``(k^depth - 1) / (k - 1)`` points de dimension ``N``.
    """
    check_edge_tensor(w)
    if depth < 1:
        raise ProcessError(f"belief_tree : depth doit etre >= 1, recu {depth}")
    eta = stationary_distribution(w) if prior is None else np.asarray(prior, float)
    level = eta[None, :]
    levels = [level]
    for _ in range(int(depth) - 1):
        children = []
        for y in range(w.shape[2]):
            v = level @ w[:, :, y]
            z = v.sum(axis=1)
            keep = z > 0.0
            children.append(v[keep] / z[keep, None])
        level = np.vstack(children)
        levels.append(level)
    return np.vstack(levels)


# --- Comptage de boites ------------------------------------------------------


#: Plage par defaut : ``n = 32 * 2^(j/8)``, ``j = 0 .. 31``, soit quatre
#: octaves entieres **semi-ouvertes** (``[32, 512)``), huit valeurs par
#: octave a phase uniforme. Un ensemble auto-similaire de rapport 1/2
#: (Sierpinski) fait osciller ``log N_eps`` avec une periode d'une octave ;
#: une grille qui couvre chaque phase une fois, et une seule, annule cette
#: oscillation dans la pente. Une grille fermee ``[32, 512]`` compte deux fois
#: la meme phase (32 et 512 sont deux creux) et rend une derive de -0,27 sur
#: le Sierpinski exact. Partir de 32 ecarte la correction de taille finie des
#: grosses boites (mesures dans :func:`box_counting_dimension`).
DEFAULT_NS: Tuple[int, ...] = tuple(
    int(n) for n in np.unique(np.round(32.0 * 2.0 ** (np.arange(32) / 8.0)).astype(int))
)

#: Plage de Marzen & Crutchfield 2017 (App. A) : ``n = 1 .. 300``, lineaire.
#: A garder pour reproduire leurs chiffres, pas comme mesure par defaut.
MARZEN_NS: Tuple[int, ...] = tuple(range(1, 301))


@dataclass(frozen=True)
class BoxCountResult:
    """Resultat du comptage de boites.

    - ``dimension`` : pente de la regression de ``log N_eps`` sur ``log 1/eps``.
    - ``log_inv_eps``, ``log_counts`` : les donnees de la regression.
    - ``n_distinct`` : nombre de points distincts (a ``1e-12`` pres).
    - ``saturated`` : ``N_eps`` a l'echelle la plus fine atteint au moins la
      moitie des points distincts. La pente mesure alors le nombre de points,
      plus la geometrie.
    - ``points_per_box`` : points distincts par boite occupee a l'echelle la
      plus fine. En dessous de ``min_per_box``, des boites de l'ensemble
      restent vides faute de points et la pente fine est sous-estimee
      (``resolved`` est faux) : augmenter la profondeur.
    - ``drift`` : pente sur la moitie fine de la plage moins pente sur la
      moitie grossiere. Un fractal a une pente stable ; un ensemble
      denombrable ou sature la voit chuter.
    """

    dimension: float
    log_inv_eps: Array = field(repr=False)
    log_counts: Array = field(repr=False)
    n_points: int
    n_distinct: int
    saturated: bool
    points_per_box: float
    resolved: bool
    drift: float


def _slope(x: Array, y: Array) -> float:
    if len(x) < 2 or np.ptp(x) == 0.0:
        return 0.0
    return float(np.polyfit(x, y, 1)[0])


def _count_distinct_rows(a: Array) -> int:
    """Nombre de lignes distinctes (tri lexicographique, plus rapide que
    ``np.unique(axis=0)`` sur des millions de lignes)."""
    if a.shape[0] == 0:
        return 0
    order = np.lexsort(a.T[::-1])
    s = a[order]
    return int(np.count_nonzero(np.any(np.diff(s, axis=0) != 0, axis=1)) + 1)


_OCCUPANCY_MAX = 1 << 24


def _occupied_boxes(coords: Array, n: int) -> int:
    """Nombre de boites de cote ``1/n`` occupees par ``coords`` (dans ``[0, 1]^d``)."""
    dim = coords.shape[1]
    # clip : une coordonnee a -1e-17 ou a 1 exactement reste dans la grille
    idx = np.clip(np.floor(coords * n), 0, n - 1).astype(np.int64)
    if float(n) ** dim <= _OCCUPANCY_MAX:
        key = np.ravel_multi_index(tuple(idx.T), (n,) * dim)
        occupied = np.zeros(n**dim, dtype=bool)
        occupied[key] = True
        return int(np.count_nonzero(occupied))
    if float(n) ** dim < 2.0**62:
        return int(np.unique(np.ravel_multi_index(tuple(idx.T), (n,) * dim)).size)
    return _count_distinct_rows(idx)


EMBEDDINGS: Tuple[str, ...] = ("isometric", "barycentric")


def _helmert(n: int) -> Array:
    """Base orthonormee ``(n - 1, n)`` de l'hyperplan ``sum(eta) = 0``."""
    h = np.zeros((n - 1, n))
    for i in range(1, n):
        h[i - 1, :i] = 1.0
        h[i - 1, i] = -float(i)
        h[i - 1] /= np.sqrt(i * (i + 1.0))
    return h


def simplex_coordinates(points: Array, embedding: str = "isometric") -> Array:
    """Coordonnees dans ``[0, 1]^(N-1)`` d'un nuage de croyances du simplexe.

    - ``"isometric"`` : projection sur une base orthonormee de l'hyperplan du
      simplexe (base de Helmert), puis une **seule** homothetie qui met les
      sommets dans le cube unite. Le simplexe garde sa forme reguliere et
      aucun etat n'est privilegie.
    - ``"barycentric"`` : les ``N - 1`` premieres coordonnees. Image affine
      du simplexe, qui conserve la dimension mais **cisaille** le simplexe et
      privilegie le dernier etat. Sur le Sierpinski exact, les cotes du
      triangle rectangle obtenu s'alignent sur la grille et le comptage de
      boites majore de +0,04 (mesures dans :func:`box_counting_dimension`).
    """
    pts = np.asarray(points, dtype=float)
    if embedding not in EMBEDDINGS:
        raise ProcessError(f"plongement inconnu {embedding!r}, attendu un de {EMBEDDINGS}")
    n = pts.shape[1]
    if n < 2:
        return pts.copy()
    if embedding == "barycentric":
        return pts[:, : n - 1]
    h = _helmert(n)
    vertices = h.T  # ligne s = sommet e_s projete
    lo = vertices.min(axis=0)
    span = float(np.max(vertices.max(axis=0) - lo))
    return (pts @ h.T - lo) / span


def box_counting_dimension(
    points: Array,
    ns: Optional[Iterable[int]] = None,
    saturation_ratio: float = 0.5,
    min_per_box: float = 20.0,
    embedding: str = "isometric",
) -> BoxCountResult:
    """Dimension de comptage de boites d'un nuage de croyances du simplexe.

    Boites de cote ``eps = 1/n`` pour chaque ``n`` de ``ns``, dans les
    coordonnees de :func:`simplex_coordinates` ; regression lineaire de
    ``log N_eps`` sur ``log n``.

    ``ns`` vaut par defaut :data:`DEFAULT_NS` (``[32, 512)``, huit valeurs
    par octave). :data:`MARZEN_NS` reproduit le protocole de Marzen &
    Crutchfield 2017 (App. A), ``n = 1 .. 300`` lineaire, avec
    ``embedding="barycentric"``.

    Mesures sur le Sierpinski exact (``log 3 / log 2 = 1,585``), arbre de
    profondeur 13 :

    - protocole par defaut (isometrique, ``[32, 512)``) : 1,581, derive
      nulle ; 1,579 pour ``a = 1/4`` (meme support). La moyenne sur huit
      rotations aleatoires de la grille rend 1,577 : le chiffre ne tient pas
      a une orientation particuliere ;
    - barycentrique, meme grille : 1,628 ;
    - barycentrique, grille fermee ``[32, 512]`` a 20 valeurs : 1,614 et une
      derive de -0,27 (les deux bouts tombent sur des creux log-periodiques) ;
    - protocole de Marzen : 1,66. Les grosses boites portent une correction
      de taille finie qui fait monter la pente, et la grille lineaire
      surpondere les ``n`` voisins.

    Le comptage de boites peut donc majorer la dimension d'un ensemble
    auto-similaire quand la grille s'aligne sur lui ; la dimension de
    Lyapunov, elle, y est exacte.
    """
    pts = np.asarray(points, dtype=float)
    if pts.ndim != 2 or pts.shape[0] == 0:
        raise ProcessError("box_counting_dimension : nuage de points vide")
    coords = simplex_coordinates(pts, embedding)
    ns_arr = np.array(sorted(set(int(n) for n in (DEFAULT_NS if ns is None else ns))), dtype=int)
    if ns_arr.size < 2 or ns_arr[0] < 1:
        raise ProcessError("box_counting_dimension : au moins deux n >= 1")
    n_distinct = _count_distinct_rows(np.round(pts, 12))
    counts = np.array([_occupied_boxes(coords, int(n)) for n in ns_arr], dtype=float)
    x = np.log(ns_arr.astype(float))
    y = np.log(counts)
    dim = _slope(x, y)
    mid = 0.5 * (x[0] + x[-1])
    coarse = x <= mid
    fine = x >= mid
    drift = _slope(x[fine], y[fine]) - _slope(x[coarse], y[coarse])
    saturated = bool(counts[-1] >= saturation_ratio * n_distinct)
    per_box = float(n_distinct / counts[-1])
    return BoxCountResult(
        dimension=dim,
        log_inv_eps=x,
        log_counts=y,
        n_points=int(pts.shape[0]),
        n_distinct=n_distinct,
        saturated=saturated,
        points_per_box=per_box,
        resolved=bool(per_box >= min_per_box),
        drift=float(drift),
    )


# --- Orbite de l'IFS (jeu du chaos) ------------------------------------------


@dataclass(frozen=True)
class IFSOrbit:
    """Orbite de l'IFS des mises a jour bayesiennes, transitoire ecarte.

    ``etas[t]`` est la croyance avant le pas ``t``, ``symbols[t]`` le symbole
    tire au pas ``t`` avec la probabilite ``p_y(etas[t])``.
    """

    etas: Array = field(repr=False)
    symbols: Array = field(repr=False)


def ifs_orbit(
    w: Array,
    n_steps: int,
    seed: int = 0,
    burn_in: int = 1000,
    eta0: Optional[Array] = None,
) -> IFSOrbit:
    """Echantillonne l'orbite ``eta_{t+1} = f_{y_t}(eta_t)``, ``y_t ~ p_y(eta_t)``.

    La loi des ``eta_t`` converge vers la mesure invariante de l'IFS (mesure
    de Blackwell) ; les ``burn_in`` premiers pas sont ecartes.
    """
    check_edge_tensor(w)
    n, _, k = w.shape
    rng = np.random.default_rng(seed)
    flat = w.reshape(n, n * k)
    eta = stationary_distribution(w) if eta0 is None else np.asarray(eta0, float)
    total = int(burn_in) + int(n_steps)
    etas = np.empty((int(n_steps), n))
    symbols = np.empty(int(n_steps), dtype=np.int64)
    u = rng.random(total)
    for t in range(total):
        v = (eta @ flat).reshape(n, k)
        p = v.sum(axis=0)
        cdf = np.cumsum(p / p.sum())
        y = min(int(np.searchsorted(cdf, u[t], side="right")), k - 1)
        if p[y] <= 0.0:  # arrondi en bout de cdf : dernier symbole possible
            y = int(np.flatnonzero(p > 0.0)[-1])
        if t >= burn_in:
            etas[t - burn_in] = eta
            symbols[t - burn_in] = y
        eta = v[:, y] / v[:, y].sum()
    return IFSOrbit(etas=etas, symbols=symbols)


def entropy_rate(w: Array, orbit: IFSOrbit) -> float:
    """Taux d'entropie ``h_mu`` en nats par symbole (limite de Blackwell).

    Moyenne, sur l'orbite, de l'entropie de la loi du symbole suivant
    ``H[p_.(eta_t)]`` -- estimateur de plus faible variance que la moyenne
    de ``-log p_{y_t}(eta_t)``, de meme esperance.
    """
    n, _, k = w.shape
    p = orbit.etas @ w.sum(axis=1)
    p = p / p.sum(axis=1, keepdims=True)
    with np.errstate(divide="ignore", invalid="ignore"):
        terms = np.where(p > 0.0, -p * np.log(p), 0.0)
    return float(terms.sum(axis=1).mean())


_RANK_TOL = 1e-12


def _tangent_basis(n: int) -> Array:
    """Base orthonormee (lignes) du plan tangent du simplexe : vecteurs de somme nulle."""
    a = np.eye(n) - np.full((n, n), 1.0 / n)
    q, _ = np.linalg.qr(a[:, : n - 1])
    return q.T


def lyapunov_spectrum(w: Array, orbit: IFSOrbit) -> Array:
    """Spectre de Lyapunov de l'IFS le long d'une orbite (Jurgens, App. E).

    Methode de pull-back : un repere de ``N - 1`` vecteurs tangents (lignes
    de somme nulle) est transporte par le jacobien de l'application tiree,
    puis reorthonormalise par QR a chaque pas. Pour
    ``f(eta) = eta T / (eta T 1)``, avec ``v = eta T`` et ``z = v 1`` :
    ``J[i, j] = T[i, j] / z - v_j (T 1)_i / z^2``.

    Rend les ``N - 1`` exposants en nats par pas, tries par ordre
    decroissant. Un jacobien de rang deficient (application constante dans
    une direction) donne ``-inf``.
    """
    n, _, k = w.shape
    basis = _tangent_basis(n)
    row_sums = w.sum(axis=1)  # (n, k) : (T(y) 1)_i
    acc = np.zeros(n - 1)
    neg_inf = np.zeros(n - 1, dtype=bool)
    for eta, y in zip(orbit.etas, orbit.symbols):
        t = w[:, :, y]
        v = eta @ t
        z = v.sum()
        jac = t / z - np.outer(row_sums[:, y], v) / (z * z)
        moved = basis @ jac  # lignes transportees
        q, r = np.linalg.qr(moved.T)
        d = np.abs(np.diag(r))
        # Une application constante donne un jacobien nul a l'arrondi pres
        # (~1e-16), pas exactement nul : seuil absolu, loin de toute
        # contraction reelle en un pas.
        zero = d <= _RANK_TOL
        neg_inf |= zero
        acc[~zero] += np.log(d[~zero])
        basis = q.T
    lam = acc / len(orbit.symbols)
    lam[neg_inf] = -np.inf
    return np.sort(lam)[::-1]


def lyapunov_dimension(h_mu: float, exponents: Sequence[float]) -> float:
    """Dimension de Lyapunov de l'IFS (Jurgens & Crutchfield 2021, Eq. 13).

    Le taux d'entropie joue le role du plus grand exposant (Eq. 12 ou ``h_mu``
    precede les exposants negatifs ``lambda_1 >= ... >= lambda_{N-1}``). Soit
    ``m`` le plus grand entier de ``[0, N-1]`` tel que
    ``h_mu + sum_{i <= m} lambda_i >= 0`` :

    - si ``m = N - 1``, la dimension sature a ``N - 1`` ;
    - sinon ``d = m + (h_mu + sum_{i <= m} lambda_i) / |lambda_{m+1}|``.
    """
    lam = np.sort(np.asarray(exponents, dtype=float))[::-1]
    dim_max = lam.size
    partial = float(h_mu)
    m = 0
    while m < dim_max and partial + lam[m] >= 0.0:
        partial += lam[m]
        m += 1
    if m == dim_max:
        return float(dim_max)
    if not np.isfinite(lam[m]):
        return float(m)
    return float(m + partial / abs(lam[m]))


# --- Dimension de correlation ------------------------------------------------


@dataclass(frozen=True)
class CorrelationResult:
    """Dimension de correlation : pente de ``log C(r)`` sur ``log r``."""

    dimension: float
    log_r: Array = field(repr=False)
    log_c: Array = field(repr=False)


def correlation_dimension(
    points: Array,
    radii: Optional[Array] = None,
) -> CorrelationResult:
    """Dimension de correlation (Grassberger-Procaccia) d'un nuage de points.

    ``C(r)`` est la fraction des paires distinctes a distance ``< r``. A
    appliquer a une **orbite** (points distribues selon la mesure), pas a la
    MSP en arbre (qui pondere chaque mot egalement). Rayons par defaut :
    ``10^-2,5`` a ``10^-1``, en distance euclidienne dans le simplexe.
    """
    pts = np.asarray(points, dtype=float)
    npts = pts.shape[0]
    if npts < 10:
        raise ProcessError("correlation_dimension : au moins 10 points")
    if radii is None:
        radii = np.logspace(-2.5, -1.0, 16)
    radii = np.asarray(radii, dtype=float)
    tree = cKDTree(pts)
    counts = np.asarray(tree.count_neighbors(tree, radii), dtype=float)
    pairs = (counts - npts) / (npts * (npts - 1.0))
    keep = pairs > 0.0
    log_r = np.log(radii[keep])
    log_c = np.log(pairs[keep])
    return CorrelationResult(dimension=_slope(log_r, log_c), log_r=log_r, log_c=log_c)


# --- Rapport ----------------------------------------------------------------


@dataclass(frozen=True)
class BeliefDimensionReport:
    """Les trois estimateurs sur un meme processus, et leurs diagnostics.

    ``flags`` nomme ce qui empeche de lire une dimension unique :

    - ``box-saturated`` : le comptage de boites compte des points, plus une
      geometrie ;
    - ``box-unresolved`` : trop peu de points par boite a l'echelle la plus
      fine, la pente est sous-estimee ; augmenter ``depth`` ou ``max_points`` ;
    - ``box-drift`` : la pente locale n'est pas stable sur la plage d'echelles
      (ensemble denombrable, ou plage trop courte) ;
    - ``lyapunov-saturated`` : la formule de Lyapunov atteint ``N - 1`` ; elle
      ne borne plus rien si les applications se recouvrent ;
    - ``disagreement`` : comptage de boites et Lyapunov different de plus de
      la tolerance. Recouvrement des applications (Lyapunov majore, Jurgens
      Eq. 14), ensemble denombrable mesure sur une plage finie (le comptage
      majore), ou mesure tres inhomogene (``d0 >> d1``) : le desaccord se
      lit avec les autres drapeaux, il ne se moyenne pas.
    """

    box: BoxCountResult
    correlation: CorrelationResult
    h_mu: float
    exponents: Array = field(repr=False)
    lyapunov: float
    flags: Tuple[str, ...]


def tree_depth_for(k: int, max_points: int) -> int:
    """Plus grande profondeur dont l'arbre complet a ``k`` symboles tient en
    ``max_points`` points : ``(k^depth - 1) / (k - 1) <= max_points``."""
    if k < 2:
        return 2
    depth, size = 1, 1
    while size * k + 1 <= max_points:
        size = size * k + 1
        depth += 1
    return max(depth, 2)


def belief_dimension_report(
    w: Array,
    depth: Optional[int] = None,
    max_points: int = 1_000_000,
    n_orbit: int = 20000,
    seed: int = 0,
    ns: Optional[Iterable[int]] = None,
    disagreement_tol: float = 0.25,
    drift_tol: float = 0.3,
    prior: Optional[Array] = None,
    embedding: str = "isometric",
) -> BeliefDimensionReport:
    """Mesure la dimension de l'ensemble des croyances par les trois estimateurs.

    Le comptage de boites porte sur :func:`belief_tree` a ``depth`` niveaux
    (par defaut la plus grande profondeur tenant en ``max_points`` points,
    13 pour un alphabet de 3 symboles), sur la plage ``ns`` et dans le
    plongement ``embedding`` (:data:`DEFAULT_NS` et ``"isometric"`` par
    defaut ; :data:`MARZEN_NS` et ``"barycentric"`` pour reproduire Marzen &
    Crutchfield 2017). ``box-saturated`` et ``box-unresolved`` signalent une
    profondeur insuffisante, a augmenter avant de lire la valeur.
    """
    check_edge_tensor(w)
    if depth is None:
        depth = tree_depth_for(w.shape[2], max_points)
    box = box_counting_dimension(belief_tree(w, depth, prior=prior), ns=ns, embedding=embedding)
    orbit = ifs_orbit(w, n_orbit, seed=seed)
    h = entropy_rate(w, orbit)
    lam = lyapunov_spectrum(w, orbit)
    d_lyap = lyapunov_dimension(h, lam)
    corr = correlation_dimension(orbit.etas)
    flags = []
    if box.saturated:
        flags.append("box-saturated")
    if not box.resolved:
        flags.append("box-unresolved")
    if abs(box.drift) > drift_tol:
        flags.append("box-drift")
    if np.all(np.isfinite(lam)) and d_lyap >= lam.size:
        flags.append("lyapunov-saturated")
    if abs(d_lyap - box.dimension) > disagreement_tol:
        flags.append("disagreement")
    return BeliefDimensionReport(
        box=box,
        correlation=corr,
        h_mu=h,
        exponents=lam,
        lyapunov=d_lyap,
        flags=tuple(flags),
    )
