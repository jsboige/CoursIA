#!/usr/bin/env python3
"""L'ARTEFACT : l'etat MESURE d'un perimetre sur le depot (#29540).

Le motif de la preuve de livraison qui dit « manque ... » nomme un **ecart de
perimetre entre marqueurs** -- le marqueur de livraison est plus etroit que
le perimetre que l'issue porte. Il se lisait comme une **absence de
fichier** dans le depot, et il n'y en avait pas.

**Mesure du 31/12 (lane `myia-ai-01:CoursIA-2`, `origin/main`
549b6f37f46)** : les entrees ainsi nommees sont **presentes** sur l'artefact.

| Issue | Entrees nommees « manquantes » | Etat mesure |
|---|---|---|
| #29540 | 8 (modules du tapis, doc, plafond de taille) | presentes |
| #17437 | 3 (`gh_identity.py`, `gh_bulk.py`, `test_check_run_state.py`) | presentes |
| #16638 | 4 (carnets WordPress, `m4_dlinear`, `06-Aspire`) | presentes **sous leur nom courant** |

Pour #16638, les quatre chemins sont des **noms anterieurs** : le registre
des renommages (`docs/reference/rename-ledger.d/`) porte
`auditer-un-serveur-mcp.ipynb` ->
`AIEngine-04b-Auditer-un-serveur-MCP-Python.ipynb`, et le carnet est sur
`main` sous ce nom. La resolution se fait donc **dans les deux sens**, par
`coordination.tapis_renommages` (#34962).

Ce module **mesure** ; il ne decide rien. Le verdict reste celui de
`coordination.tapis_diff` : l'ecart reste une tranche, l'issue reste dans la
rotation (fail-CLOSED intact). Ce qui change, c'est le **motif** : il ne
dit plus une absence la ou il n'y en a pas.

**La mesure est injectee** : `artefact` est la liste des fichiers suivis du
depot. `None` ou vide : **aucune mesure** -- on ne pretend rien mesure
qu'on n'a pas mesure, et le motif reste muet sur l'artefact. La lecture
elle-meme (`artefact_depot`) est **memoisee** par `check_lane_claim` : un
`git ls-files` par passe, pas par issue.

Usage : `from coordination import tapis_artefact` -- `etat_phrase(etroits,
artefact)` rend la phrase du motif ; `presence_artefact` rend l'etat par
entree.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_lane_claim
from coordination import tapis_joker, tapis_renommages


def artefact_depot() -> list[str] | None:
    """Les fichiers **suivis** du depot : la mesure de presence.

    La lecture est memoisee par `check_lane_claim` (un `git ls-files` par
    passe). `None` si la lecture echoue -- alors aucune mesure n'est prise
    et le motif reste muet sur l'artefact.
    """
    return tapis_joker.suivis()


def presence_artefact(entrees: list[str], artefact: list[str] | None,
                      root: str | None = None) -> dict[str, bool]:
    """L'etat de chaque entree sur l'**artefact** suivi du depot.

    Une entree est **presente** si un fichier suivi porte son nom, ou le nom
    courant qu'elle a pris depuis (registre des renommages, resolu dans les
    DEUX sens). Une entree en glob est presente si elle touche au moins un
    fichier suivi.

    `artefact` est la liste des fichiers suivis ; `None` ou vide : **aucune
    mesure** (dict vide).
    """
    if not artefact:
        return {}
    norm = {check_lane_claim._normcase_path(f) for f in artefact}
    etat: dict[str, bool] = {}
    for entree in entrees:
        trouve = False
        for version in tapis_renommages.versions(entree, root):
            if check_lane_claim._normcase_path(version) in norm:
                trouve = True
                break
            if tapis_joker.est_glob(version) and any(
                    check_lane_claim._full_path_matches(f, version) for f in artefact):
                trouve = True
                break
        etat[entree] = trouve
    return etat


def etat_phrase(etroits: list[str], artefact: list[str] | None) -> str:
    """L'etat mesure sur l'artefact, en une phrase -- vide si aucune mesure.

    La phrase dit ce que la mesure dit : combien d'entrees du perimetre non
    couvert sont presentes dans l'arbre suivi du depot, et lesquelles sont
    absentes. Elle ne conclut pas sur la **qualite** du contenu : un
    fichier present porte le contenu livre ; c'est la presence qui est
    mesuree.
    """
    etat = presence_artefact(etroits, artefact)
    if not etat:
        return ""
    presents = [e for e in etroits if etat[e]]
    absents = [e for e in etroits if not etat[e]]
    phrase = (f" -- {len(presents)}/{len(etroits)} de ces entrees sont presentes "
              "dans l'arbre suivi du depot (renommages resolus) : le manque est "
              "un ecart de perimetre entre marqueurs, pas une absence de "
              "fichier")
    if absents:
        phrase += f" -- absentes de l'arbre suivi : {', '.join(absents)}"
    return phrase
