"""Étalonnage de reprises à vocabulaire fini, sans appel à un modèle.

Prédictions avant calcul : le joueur à mot fixe et sans erreur ne produit aucune
contradiction ; un joueur cohérent sans mot peut en produire après deux reprises ;
des erreurs peuvent également rendre contradictoire le joueur à mot fixe. Le joueur
qui tire un mot compatible au début de chaque reprise suit la même loi observable
que le joueur cohérent : seul le texte commun, pas le mot latent, est sauvegardé.
La table, les questions et les générateurs sont synthétiques. Le résultat dépend
de la politique du joueur et ne prouve rien sur un modèle de langage.
"""

from __future__ import annotations

import argparse
import json
import random
from collections import Counter
from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class Resultat:
    parties: int
    contradictions: int
    proportion: float


def compatibles(table: list[list[int]], observations: list[tuple[int, int]]) -> list[int]:
    """Retourne les indices des mots qui satisfont toutes les réponses."""
    return [i for i, mot in enumerate(table)
            if all(mot[question] == reponse for question, reponse in observations)]


def intersection_globale(table: list[list[int]], commun: list[tuple[int, int]],
                         branches: list[list[tuple[int, int]]]) -> set[int]:
    """Retourne les mots compatibles avec toutes les reprises à la fois."""
    result = set(compatibles(table, commun))
    for branche in branches:
        result.intersection_update(compatibles(table, commun + branche))
    return result


def classer(table: list[list[int]], commun: list[tuple[int, int]],
            branche_a: list[tuple[int, int]], branche_b: list[tuple[int, int]]) -> str:
    """Classe les incompatibilités observées, sans inférer leur cause."""
    if not compatibles(table, commun):
        return "prefixe"
    a = bool(compatibles(table, commun + branche_a))
    b = bool(compatibles(table, commun + branche_b))
    if not a and not b:
        return "deux_branches"
    if not a:
        return "branche_a"
    if not b:
        return "branche_b"
    if not compatibles(table, commun + branche_a + branche_b):
        return "inter_branches"
    return "compatible"


def partie_detail(rng: random.Random, n_mots: int, n_questions: int, prefixe: int,
                  reprise: int, joueur: str, erreur: float) -> str:
    """Simule deux reprises puis classe leur compatibilité."""
    table = [[rng.randrange(2) for _ in range(n_questions)] for _ in range(n_mots)]
    questions = rng.sample(range(n_questions), prefixe + 2 * reprise)
    mot = rng.randrange(n_mots)
    commun: list[tuple[int, int]] = []

    def repondre(question: int, historique: list[tuple[int, int]]) -> int:
        if joueur == "fixe":
            reponse = table[mot][question]
            return reponse ^ (rng.random() < erreur)
        candidats = compatibles(table, historique)
        # Tirer un candidat à chaque réponse ne fixe aucun mot entre les tours.
        return table[rng.choice(candidats)][question]

    for question in questions[:prefixe]:
        commun.append((question, repondre(question, commun)))
    branches = []
    for debut in (prefixe, prefixe + reprise):
        historique = commun.copy()
        # Seul le texte commun est sauvegardé : aucun mot latent ne traverse.
        mot_branche = rng.choice(compatibles(table, commun)) if joueur == "fixe_reprise" else None
        for question in questions[debut:debut + reprise]:
            reponse = table[mot_branche][question] if mot_branche is not None else repondre(question, historique)
            historique.append((question, reponse))
        branches.append(historique[len(commun):])
    return classer(table, commun, branches[0], branches[1])


def partie(rng: random.Random, n_mots: int, n_questions: int, prefixe: int,
           reprise: int, joueur: str, erreur: float) -> bool:
    """Retourne si la réunion des réponses est contradictoire."""
    return partie_detail(rng, n_mots, n_questions, prefixe, reprise, joueur, erreur) != "compatible"


def mesurer(parties: int, graine: int, prefixe: int, reprise: int,
            joueur: str, erreur: float = 0.0, n_mots: int = 64,
            n_questions: int = 24) -> Resultat:
    """Mesure une proportion pour un protocole et une graine explicites."""
    if parties < 1 or n_mots < 1 or prefixe < 0 or reprise < 1:
        raise ValueError("Paramètres de taille invalides")
    if prefixe + 2 * reprise > n_questions:
        raise ValueError("Pas assez de questions distinctes pour les deux reprises")
    if joueur not in ("fixe", "coherent", "fixe_reprise") or not 0 <= erreur <= 1:
        raise ValueError("Joueur ou taux d'erreur invalide")
    if joueur != "fixe" and erreur:
        raise ValueError("Seul le joueur fixe admet des erreurs")
    rng = random.Random(graine)
    nombre = sum(partie(rng, n_mots, n_questions, prefixe, reprise, joueur, erreur)
                 for _ in range(parties))
    return Resultat(parties, nombre, nombre / parties)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parties", type=int, default=4000)
    parser.add_argument("--graine", type=int, default=35183)
    parser.add_argument("--decomposition", action="store_true",
                        help="Distinguer préfixe, branches et incompatibilité entre branches")
    args = parser.parse_args()
    sortie = []
    for prefixe, reprise in ((0, 5), (0, 8), (2, 8), (4, 8), (6, 8)):
        for joueur, erreur in (("fixe", 0.0), ("coherent", 0.0),
                               ("fixe_reprise", 0.0), ("fixe", 0.02)):
            mesure = mesurer(args.parties, args.graine, prefixe, reprise, joueur, erreur)
            ligne = {"prefixe": prefixe, "reprise": reprise, "joueur": joueur,
                     "erreur": erreur, **asdict(mesure)}
            if args.decomposition:
                rng = random.Random(args.graine)
                comptes = Counter(partie_detail(rng, 64, 24, prefixe, reprise, joueur, erreur)
                                  for _ in range(args.parties))
                ligne["categories"] = {nom: comptes[nom] for nom in (
                    "prefixe", "branche_a", "branche_b", "deux_branches",
                    "inter_branches", "compatible")}
            sortie.append(ligne)
    print(json.dumps({"graine": args.graine, "resultats": sortie}, indent=2))


if __name__ == "__main__":
    main()
