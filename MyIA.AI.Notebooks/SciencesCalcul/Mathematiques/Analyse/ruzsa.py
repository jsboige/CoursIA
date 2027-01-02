"""Distance de Ruzsa entre deux lois discrètes, loi de groupe déclarée.

Source de la formule : ``ANALYSE-04-PFR-Primitives-Python.ipynb``, cellule 2
(``entropy_bits`` et ``d_ruzsa`` sur Z/nZ, PR #12252). Ce module en fait un
organe importable (Epic #32077, pli 3.1) : la loi de groupe, fixée à Z/nZ dans
le carnet, devient un argument obligatoire.

Contrat
-------
Préconditions
    * une loi est un ``dict`` {élément: probabilité}, probabilités positives ou
      nulles, de somme 1 ;
    * l'appelant déclare la loi de groupe par une fonction ``difference(x, y)``
      qui rend ``x - y`` dans un groupe abélien fini contenant les supports. Il
      n'y a pas de valeur par défaut : la distance change avec le groupe.

Garanties
    ``d[X;Y] = H(X' - Y') - H(X)/2 - H(Y)/2``, où ``X'`` et ``Y'`` sont des
    copies indépendantes de ``X`` et ``Y``. La distance est positive ou nulle,
    symétrique, inchangée quand on translate l'une des deux lois, et nulle entre
    deux lois uniformes sur des translatés d'un même sous-groupe. Elle vérifie
    l'inégalité triangulaire mais ``d[X;X]`` peut être non nul : ce n'est pas
    une métrique.

Limite de validité
    La distance lit la structure additive de la loi déclarée, et elle seule.
    Elle ne reçoit que des lois marginales : ni couplage, ni dynamique. Deux
    partitions qui ont les mêmes lois de différence ont les mêmes distances,
    quelle que soit la façon dont une transition les respecte
    (``ICT-Series/ict/etalon_tore_ruzsa.py`` en donne un cas à 512 états).

Témoin d'échec
    Sous XOR, l'uniforme sur {0, 1, 2, 4} est à 0,75 bit d'elle-même : quatre
    points qui ne forment pas un sous-espace affine. Sur {0, 1, 2, 3} la même
    mesure vaut 0.
"""

from __future__ import annotations

import math
from collections import Counter
from typing import Callable, Hashable, Iterable, Mapping

Difference = Callable[[Hashable, Hashable], Hashable]


def entropy_bits(dist: Mapping[Hashable, float]) -> float:
    """Entropie de Shannon en bits à partir d'un dict {symbole: proba}."""
    return -sum(p * math.log2(p) for p in dist.values() if p > 0)


def difference_mod(n: int) -> Difference:
    """Loi de Z/nZ : ``x - y`` modulo ``n``."""
    return lambda x, y: (x - y) % n


def difference_xor(x: int, y: int) -> int:
    """Loi de F_2^k, les éléments étant codés sur les bits d'un entier.

    Chaque élément est son propre opposé : ``x - y = x XOR y``.
    """
    return x ^ y


def loi_uniforme(elements: Iterable[Hashable]) -> dict:
    """Loi uniforme sur une liste d'éléments distincts et non vide."""
    support = list(elements)
    if not support or len(set(support)) != len(support):
        raise ValueError("loi_uniforme attend des éléments distincts, au moins un")
    return {x: 1.0 / len(support) for x in support}


def _verifier_loi(dist: Mapping[Hashable, float]) -> None:
    if any(p < 0 for p in dist.values()) or not math.isclose(
        sum(dist.values()), 1.0, abs_tol=1e-9
    ):
        raise ValueError("une loi a des probabilités positives de somme 1")


def d_ruzsa(
    x_dist: Mapping[Hashable, float],
    y_dist: Mapping[Hashable, float],
    difference: Difference,
) -> float:
    """Distance de Ruzsa entre deux lois sous la loi de groupe ``difference``."""
    _verifier_loi(x_dist)
    _verifier_loi(y_dist)
    ecart: Counter = Counter()
    for x, px in x_dist.items():
        for y, py in y_dist.items():
            ecart[difference(x, y)] += px * py
    return entropy_bits(ecart) - 0.5 * entropy_bits(x_dist) - 0.5 * entropy_bits(y_dist)
