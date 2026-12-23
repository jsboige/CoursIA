#!/usr/bin/env python3
"""La PREUVE d'une livraison : le diff de la PR **et l'etat de la PR`.

`/files` ne dit pas si la PR a ete **integree** : une PR **fermee sans
fusion** porte un diff, mais le travail n'est jamais arrive sur `main`. La
preuve porte donc les deux choses -- les fichiers modifies, et l'etat de la
PR (revue du 19/11, DM `night-27242-unknown-scope-stays-in-rotation`).

Un etat **inconnu** rend la preuve **incomplete** : fail-CLOSED, elle
n'atteste pas une livraison complete.

**La sonde se paie** : une qualification qui applique la preuve doit rester
dans son budget, sinon des grains sortent de la fenetre par **echeance** et
rien ne les a ecarte. La preuve est donc lue en **un appel par PR**
(`gh pr view --json state,mergedAt,files`) et **memoisee** par numero --
mesure du 23/12 : dix appels pour trois PR avant, trois apres.

Ce module est extrait de `coordination.tapis_diff` (le verdict) pour tenir
le plafond de lignes de la serie.
"""
from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination import gh_bulk

#: Les etats de PR que GitHub rend (`state`).
ETATS = ("OPEN", "CLOSED", "MERGED")


@dataclass(frozen=True)
class Preuve:
    """Les fichiers modifies par la PR, et l'etat de la PR.

    `etat` vide = **inconnu** : la preuve est incomplete, et fail-CLOSED
    elle vaut le maintien dans la rotation, jamais l'exclusion.
    """

    fichiers: tuple[str, ...]
    etat: str = ""
    fusionne: bool = False

    @property
    def etat_known(self) -> bool:
        return self.etat in ETATS

    @property
    def integree(self) -> bool:
        """La PR est-elle integree (fusionnee) ou en cours (ouverte) ?

        Une PR **fermee sans fusion** n'est integree par rien : le travail
        qu'elle porte n'est jamais arrive sur `main`.
        """
        return self.fusionne or self.etat == "OPEN"


def comme_preuve(preuve) -> Preuve:
    """Normalise une preuve : une liste de fichiers seule n'en est pas une.

    Sans l'etat de la PR, la preuve est **incomplete** -- fail-CLOSED, elle
    ne peut pas attester une livraison complete.
    """
    if isinstance(preuve, Preuve):
        return preuve
    return Preuve(tuple(preuve or ()))


def _pr_une_lecture(depot: str, numero: int, run) -> Preuve | None:
    """L'etat ET les fichiers d'une PR, en **un seul** appel.

    La sonde coutait DEUX appels REST par PR (`/pulls/N/files` puis
    `/pulls/N`). Mesure du 23/12, sur un tirage leger reel : **dix appels
    pour trois PR**, soit 7,6 s -- de quoi faire sortir des grains de la
    fenetre par **echeance** (le mur de qualification), alors que rien ne
    les avait ecarte. `gh pr view --json state,mergedAt,files` rend les deux
    en un appel (motif de la maison : `scripts/audit/check_orphan_merged_pr.py`).

    None quand la lecture echoue : une preuve absente ne vaut jamais
    exclusion, l'issue reste dans la rotation.
    """
    argv = ["gh", "pr", "view", str(numero), "--repo", depot,
            "--json", "state,mergedAt,files"]
    try:
        texte = gh_bulk._appel(run, argv, "pr_view", numero)
        donnees = json.loads(texte or "{}")
    except Exception:  # noqa: BLE001 - une preuve absente ne vaut jamais exclusion
        return None
    if not isinstance(donnees, dict):
        return None
    fichiers = tuple(f.get("path") for f in (donnees.get("files") or [])
                     if isinstance(f, dict) and f.get("path"))
    etat = str(donnees.get("state") or "").upper()
    return Preuve(fichiers, etat, bool(donnees.get("mergedAt")))


def preuve_gh(run, depot: str = gh_bulk.DEPOT_GH):
    """Le callable de preuve : le diff ET l'etat de la PR, lus sur GitHub.

    Rend `None` quand la lecture echoue (preuve absente) : fail-CLOSED vers
    l'exclusion, l'issue reste alors dans la rotation.

    **Une PR designee est lue UNE fois** (memoisation par numero) : la meme
    qualification relit le fil d'un grain deux fois (fenetre, puis fil
    complet), et la meme PR peut etre designee par plusieurs grains. Sans
    memo, la mesure du 23/12 comptait dix appels pour trois PR.
    """
    cache: dict[int, Preuve | None] = {}

    def preuve(numero: int | None) -> Preuve | None:
        if not numero:
            return None
        if numero not in cache:
            cache[numero] = _pr_une_lecture(depot, numero, run)
        return cache[numero]
    return preuve
