#!/usr/bin/env python3
"""L'entretien automatique de git a-t-il encore un effet ? (#25510)

Module PUR, voisin de `session_hygiene.py` : l'organe mesure (le disque,
l'horloge), ce module decide de la forme du constat. Il ne lit aucun fichier
et ne rend aucun code de sortie.
"""

from __future__ import annotations

from dataclasses import dataclass

from session_hygiene_checks import AMBER, GREEN, Check

# Mesure du 2026-12-22 sur le clone principal d'ai-01 : un `maintenance.lock`
# vide, date du 19 aout, etait encore la (sans doute un entretien tue en route :
# sous Windows git le fait au premier plan). Tant qu'il existe, l'entretien que
# git lance apres chaque fetch (`git maintenance run --auto`) sort en rc 0 SANS
# RIEN DIRE. Quatre mois plus tard : 34 700 packs, 36 Go, 18 minutes par push.
# Rien ne rougissait, puisque chaque geste rendait 0.
#
# Un entretien reel dure des minutes ; un verrou d'un jour est un residu.
VERROU_ENTRETIEN_PERIME_H = 24.0
# Le seuil par defaut de git est 50 packs. A 2 000, il n'a manifestement plus
# aucun effet, quelle qu'en soit la cause (verrou, `gc.auto=0`, gc en echec).
PACKS_TROP_NOMBREUX = 2000


@dataclass
class EntretienGitMesure:
    """L'etat mesure de l'entretien : l'organe lit le disque, le module decide."""

    packs: int
    verrou: str = ""
    verrou_age_h: float | None = None


def entretien_git_findings(mesure: EntretienGitMesure) -> list[Check]:
    """Le verrou perime d'abord : il est la cause, le nombre de packs l'effet."""
    data = {"packs": mesure.packs, "verrou_age_h": mesure.verrou_age_h}
    if (mesure.verrou_age_h is not None
            and mesure.verrou_age_h >= VERROU_ENTRETIEN_PERIME_H):
        return [Check(
            "entretien-git", AMBER,
            f"verrou d'entretien vieux de {mesure.verrou_age_h / 24:.0f} jour(s) "
            f"({mesure.verrou}) : git n'entretient plus ce depot et ne le dit pas "
            f"-- {mesure.packs} pack(s) accumules",
            "verifier qu'aucun `git maintenance` / `git gc` ne tourne, deplacer ce "
            "fichier hors de `objects/`, puis `git gc --auto`",
            data,
        )]
    if mesure.packs >= PACKS_TROP_NOMBREUX:
        return [Check(
            "entretien-git", AMBER,
            f"{mesure.packs} packs : l'entretien automatique n'a plus d'effet "
            "(chaque lecture d'objet et chaque push en paient le parcours)",
            "`git config --get-regexp '^gc'` et `.git/gc.log` pour la cause, puis "
            "`git repack -a -d -k`",
            data,
        )]
    return [Check("entretien-git", GREEN, f"{mesure.packs} pack(s)", data=data)]
