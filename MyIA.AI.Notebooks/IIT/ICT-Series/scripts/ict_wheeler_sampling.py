"""Bornes descriptives pour les reprises Wheeler, sans hypothèse sur les manquants.

Les catégories portent sur des essais complets et sont mutuellement exclusives.
Les bornes ne sont ni des intervalles de confiance ni un test sur un modèle.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class Bornes:
    """Effectifs et bornes sur deux dénominateurs distincts."""

    completes: int
    invalides: int
    inter_branches: int
    eligible: int
    proportion_totale_valide: float
    proportion_conditionnelle_valide: float | None
    bornes_totales: tuple[float, float]
    bornes_conditionnelles: tuple[float, float] | None
    conditionnelle_peut_etre_indefinie: bool


def calculer_bornes(
    prefixe: int,
    branche_a: int,
    branche_b: int,
    deux_branches: int,
    inter_branches: int,
    compatible: int,
    invalides: int,
) -> Bornes:
    """Borne la fréquence parmi tous les essais et parmi les essais éligibles.

    Pour le dénominateur conditionnel, sont éligibles les essais dont chaque
    branche est individuellement compatible avec le préfixe. Chaque essai
    invalide peut être éligible ou non et, s'il l'est, contradictoire ou non.
    Les extrêmes sont donc atteints en affectant tous les invalides à l'une des
    deux catégories éligibles. Les bornes conditionnelles décrivent seulement
    les affectations à dénominateur non nul. Sans éligible observé, certaines
    affectations rendent la proportion indéfinie, même si les bornes existent.
    Les effectifs fournis doivent former une partition exclusive ; ce calculateur
    ne classe pas les essais et ne vérifie pas le protocole expérimental.
    """
    comptes = (prefixe, branche_a, branche_b, deux_branches,
               inter_branches, compatible, invalides)
    if any(type(n) is not int or n < 0 for n in comptes):
        raise ValueError("Les effectifs doivent être des entiers non négatifs")
    completes = sum(comptes[:-1])
    if completes == 0:
        raise ValueError("Au moins un essai complet est nécessaire")
    total = completes + invalides
    eligible = inter_branches + compatible
    total_conditionnel = eligible + invalides
    conditionnelle = inter_branches / eligible if eligible else None
    bornes_conditionnelles = (
        (inter_branches / total_conditionnel,
         (inter_branches + invalides) / total_conditionnel)
        if total_conditionnel else None
    )
    return Bornes(
        completes=completes,
        invalides=invalides,
        inter_branches=inter_branches,
        eligible=eligible,
        proportion_totale_valide=inter_branches / completes,
        proportion_conditionnelle_valide=conditionnelle,
        bornes_totales=(inter_branches / total,
                        (inter_branches + invalides) / total),
        bornes_conditionnelles=bornes_conditionnelles,
        conditionnelle_peut_etre_indefinie=(eligible == 0),
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for nom in ("prefixe", "branche-a", "branche-b", "deux-branches",
                "inter-branches", "compatible", "invalides"):
        parser.add_argument("--" + nom, type=int, required=True)
    args = parser.parse_args()
    print(json.dumps(asdict(calculer_bornes(**vars(args))), indent=2))


if __name__ == "__main__":
    main()
