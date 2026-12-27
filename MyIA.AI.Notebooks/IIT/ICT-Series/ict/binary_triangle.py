"""Recollement probabiliste exact de trois contextes binaires AB, AC et BC.

Les tables sont des lois locales données, pas des estimateurs assortis d'un
seuil statistique. Si elles proviennent de trois colonnes observées ensemble
sur les mêmes lignes, leur histogramme joint est déjà un témoin. Le problème
n'est discriminant que si les contextes peuvent varier. Ce n'est ni un test
de contextualité des seuls supports, ni le calcul d'une classe de Čech.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from numbers import Integral


@dataclass(frozen=True)
class Extension:
    """Loi en ordre 000, 001, ..., 111, ou certificat d'incompatibilité.

    Les bornes portent sur P(111). Si les marginales simples divergent,
    le certificat donne la variable et ses deux probabilités de valoir 1.
    Si elles s'accordent sans loi jointe, joint vaut None et bounds garde
    les deux contraintes contradictoires, avec une borne basse au-dessus
    de la borne haute : c'est le certificat d'impossibilité.
    """

    joint: tuple[Fraction, ...] | None = None
    bounds: tuple[Fraction, Fraction] | None = None
    mismatch: tuple[str, Fraction, Fraction] | None = None

    def event_bounds(self, atoms: set[int]) -> tuple[Fraction, Fraction]:
        """Bornes atteintes pour un événement (indices binaires de 0 à 7).

        Bornes égales : la probabilité est identifiée, même si la loi ne
        l'est pas. Sinon les deux extrémités témoignent de l'ambiguïté.
        """
        if self.joint is None or self.bounds is None:
            raise ValueError("Aucune extension compatible")
        atoms = set(atoms)
        if not atoms <= set(range(8)) or any(type(i) is not int for i in atoms):
            raise ValueError("Indices entiers de 0 à 7 requis")
        left = sum((self.joint[i] for i in atoms), Fraction(0))
        slope = sum(_SIGNS[i] for i in atoms)
        right = left + slope * (self.bounds[1] - self.bounds[0])
        return min(left, right), max(left, right)


    def with_probe(self, atoms: set[int], probability: Fraction) -> "Extension":
        """Restreindre les lois par une probabilité exacte, pas un tirage.

        Une sonde constante et cohérente ne change rien. Toute autre sonde
        compatible fixe t : la famille a un seul paramètre. Une valeur
        contradictoire ne correspond à aucune loi et lève ValueError.
        """
        if not isinstance(probability, Fraction):
            raise TypeError("Probabilité rationnelle (Fraction) requise")
        atoms = set(atoms)
        low, high = self.event_bounds(atoms)
        if not low <= probability <= high:
            raise ValueError("Probabilité incompatible avec les lois locales")
        if low == high:
            return self
        assert self.joint is not None
        slope = sum(_SIGNS[i] for i in atoms)
        left = low if slope > 0 else high
        delta = (probability - left) / slope
        law = tuple(p + delta * sign for p, sign in zip(self.joint, _SIGNS))
        return Extension(joint=law, bounds=(law[7], law[7]))


_SIGNS = (-1, 1, 1, -1, 1, -1, -1, 1)


def _law(counts: Sequence[int]) -> tuple[Fraction, ...]:
    if len(counts) != 4 or any(
        isinstance(n, bool) or not isinstance(n, Integral) or n < 0 for n in counts
    ):
        raise ValueError("Quatre effectifs entiers positifs ou nuls : 00, 01, 10, 11")
    total = sum(map(int, counts))
    if not total:
        raise ValueError("Une table vide ne définit pas de loi")
    return tuple(Fraction(int(n), total) for n in counts)


def extend_binary_triangle(
    ab: Sequence[int], ac: Sequence[int], bc: Sequence[int]
) -> Extension:
    """Décider l'existence d'une loi jointe, sans optimisation numérique.

    Chaque table est normalisée séparément (ordre 00, 01, 10, 11).
    Après accord sur A, B et C, toutes les masses dépendent d'un seul
    paramètre t = P(111) : P(110) = P(AB=11) - t, etc. Les quatre masses
    à coefficient +1 imposent un minimum et les quatre autres un maximum.
    Leur intersection est donc nécessaire ET suffisante. On rend le témoin
    de gauche, sans prétendre à l'unicité si l'intervalle a une longueur.
    """
    x, y, z = map(_law, (ab, ac, bc))
    a, b, c = x[2] + x[3], x[1] + x[3], y[1] + y[3]
    for name, left, right in (
        ("A", a, y[2] + y[3]),
        ("B", b, z[2] + z[3]),
        ("C", c, z[1] + z[3]),
    ):
        if left != right:
            return Extension(mismatch=(name, left, right))

    u, v, w = x[3], y[3], z[3]
    base = (1 - a - b - c + u + v + w, c - v - w, b - u - w, w,
            a - u - v, v, u, Fraction(0))
    lower = max(-p for p, sign in zip(base, _SIGNS) if sign > 0)
    upper = min(p for p, sign in zip(base, _SIGNS) if sign < 0)
    if lower > upper:
        return Extension(bounds=(lower, upper))
    witness = tuple(p + sign * lower for p, sign in zip(base, _SIGNS))
    return Extension(joint=witness, bounds=(lower, upper))
