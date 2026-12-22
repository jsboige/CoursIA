"""Lois exactes de trajectoires binaires avec mémoire d'un coup.

Ce témoin fini distingue une loi sur les suites de sa projection sur le
nombre de coups 1. Il ne modélise ni l'apprentissage ni les agents d'ICT.
La taille du support est exponentielle : réserver aux horizons courts.
"""

from collections import defaultdict
from itertools import product
from math import inf, isfinite, log2
from typing import Mapping

Trajectory = tuple[int, ...]


def trajectory_law(
    horizon: int, initial: float, after_zero: float, after_one: float
) -> dict[Trajectory, float]:
    """Loi de Markov : paramètres = probabilités du prochain coup 1.

    ``initial`` gouverne le premier coup ; ensuite ``after_zero`` ou
    ``after_one`` s'applique selon le coup précédent. Les valeurs nulles
    restent dans le support énuméré pour rendre les zéros explicites.
    """
    if not isinstance(horizon, int) or isinstance(horizon, bool) or horizon < 1:
        raise ValueError("horizon doit être un entier positif")
    for value in (initial, after_zero, after_one):
        if not isfinite(value) or not 0 <= value <= 1:
            raise ValueError("les probabilités doivent appartenir à [0, 1]")
    result = {}
    for path in product((0, 1), repeat=horizon):
        probability = initial if path[0] else 1 - initial
        for previous, action in zip(path, path[1:]):
            p_one = after_one if previous else after_zero
            probability *= p_one if action else 1 - p_one
        result[path] = probability
    return result


def histogram_law(law: Mapping[Trajectory, float]) -> dict[int, float]:
    """Projette les trajectoires sur le nombre de coups 1, sans lissage."""
    result: dict[int, float] = defaultdict(float)
    for path, probability in law.items():
        result[sum(path)] += probability
    return dict(result)


def kl_bits(p: Mapping, q: Mapping) -> float:
    """KL exacte en bits sur l'union des supports ; positive sur zéro = infini.

    Les arguments sont des lois finies normalisées ; aucune pseudo-observation
    n'est ajoutée. Les zéros de la première loi ne contribuent pas.
    """
    for law in (p, q):
        if any(not isfinite(v) or v < 0 for v in law.values()):
            raise ValueError("masse invalide")
        if abs(sum(law.values()) - 1.0) > 1e-10:
            raise ValueError("la loi doit être normalisée")
    result = 0.0
    for key, value in p.items():
        if value == 0:
            continue
        reference = q.get(key, 0.0)
        if reference == 0:
            return inf
        result += value * log2(value / reference)
    return result
