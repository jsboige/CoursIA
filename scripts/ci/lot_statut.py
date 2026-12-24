#!/usr/bin/env python3
"""Ce que dit le statut `Lot (tests mutualises)`, et ce qu'il prouve (#33864).

`lot_reel` pose un statut de commit sur chaque tete que son lot a jugee verte.
Ce statut dit quel lot l'a pose : la base (`main` au depart du lot) et l'empreinte
de la liste des tetes jouees. Le 22/12, un statut vert pose a la main sur 137 PRs,
sans qu'aucun lot ne les ait testees, a ete cru par la porte de fusion (#33539).

Il prouve une chose precise : la tete a passe les tests lourds sur l'arbre du lot,
c'est-a-dire sur `main` AU MOMENT DU LOT -- pas sur `main` au moment de la fusion.

Ce module est PUR : il ecrit et lit la description, et tient la forme du registre
des lots lances, sans fichier ni reseau. Savoir si un statut ressemble a un lot que
l'organe a reellement lance est l'affaire de `lot_reel.statut_valable`.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Iterable

#: GitHub coupe la description d'un statut a 140 caracteres.
LONGUEUR = 140
#: Un oid, une empreinte : 10 caracteres suffisent a les nommer dans une description.
COURT = 10

_DESCRIPTION = re.compile(
    r"verte dans un lot de (?P<taille>\d+) PRs"
    r", base (?P<base>[0-9a-f]{10}), empreinte (?P<empreinte>[0-9a-f]{10})"
    r"(?: ; run rouge : \d+ echec\(s\) deja sur main)?"
)


def empreinte(prs: Iterable[dict]) -> str:
    """La liste triee des « numero:tete » du lot, reduite a 10 caracteres de sha256.

    L'ordre du lot ne compte pas ; une tete differente, ou une PR de plus, change
    l'empreinte.
    """
    liste = "\n".join(sorted(f"{p['pr']}:{p['tete']}" for p in prs))
    return hashlib.sha256(liste.encode("utf-8")).hexdigest()[:COURT]


def description_verte(taille: int, rapport: dict | None = None, base: str = "",
                      prs: Iterable[dict] = ()) -> str:
    """La description du statut vert : le lot, sa composition, puis la reserve.

    Le run peut etre rouge sans qu'aucune PR y soit pour quelque chose : la reserve
    le dit. Sans `base` -- un lot parti avant que l'etat ne la retienne -- la
    description ne nomme pas la composition : elle reste acceptee, comme un statut
    pose avant le 24/12.
    """
    sur_main = len((rapport or {}).get("rouges_sur_main", []))
    reserve = f" ; run rouge : {sur_main} echec(s) deja sur main" if sur_main else ""
    composition = f", base {base[:COURT]}, empreinte {empreinte(prs)}" if base else ""
    return f"verte dans un lot de {taille} PRs{composition}{reserve}"[:LONGUEUR]


def composition_du_statut(description: str | None) -> dict | None:
    """La composition que nomme une description de statut vert, `None` sinon.

    Rend `{"taille", "base", "empreinte"}` quand la description est celle
    qu'ecrit `description_verte`. `None` : une description sans composition
    (statut pose avant le 24/12), ou un texte qui n'est pas du lot.
    """
    trouve = _DESCRIPTION.fullmatch(description or "")
    return {cle: trouve[cle] for cle in ("taille", "base", "empreinte")} if trouve else None


def composition_valide(composition: dict | None, tete: str, lots: dict[str, list[str]]) -> bool:
    """Le statut vert a cette tete vient-il d'un lot que l'organe a joue ?

    `lots` : empreinte -> tetes, ce que l'organe sait avoir lance. Rend False quand
    l'organe peut le CONTREDIRE, True sinon -- jamais sur une absence de savoir :
    refuser bloquerait la PR, et rien ne la delivrerait (un lot ne reprend pas une
    tete deja jugee).
    """
    if composition is None:
        # CHOIX, transitoire (#33864) : un statut pose avant le 24/12 ne nomme pas
        # sa composition. Le refuser bloquerait toute PR ouverte dont le lot a
        # conclu avant cette version. Il reste accepte ; il se dit quand le
        # dernier de ces statuts aura disparu des tetes encore a fusionner.
        return True
    if composition["empreinte"] in lots:
        # Le lot est connu : la tete lue doit en etre.
        return tete in lots[composition["empreinte"]]
    # Lot inconnu : l'organe sans memoire (etat perdu, lot oublie) ne peut rien
    # dire ; une tete qu'il sait d'un AUTRE lot, si.
    return not any(tete in tetes for tetes in lots.values())


def lots_lances(etat: dict) -> dict[str, list[str]]:
    """Empreinte -> tetes, des lots que l'organe a lances : en cours et juges."""
    lots = {empreinte: list(j["tetes"]) for empreinte, j in (etat.get("juges") or {}).items()}
    lot = etat.get("en_cours")
    if lot:
        lots[empreinte(lot["prs"])] = [p["tete"] for p in lot["prs"]]
    return lots


def juges_a_jour(juges: dict | None, lot: dict, maintenant: float, memoire_s: float) -> dict:
    """Le registre des lots juges, avec `lot` et sans ceux qu'on oublie (`memoire_s`).

    Un lot juge y reste assez pour couvrir l'attente de fusion d'une PR. Oublie, un
    statut devient inconnu de l'organe, donc accepte : faute de memoire n'est pas
    preuve de forge.
    """
    gardes = {e: j for e, j in (juges or {}).items() if maintenant - j["fin"] <= memoire_s}
    gardes[empreinte(lot["prs"])] = {
        "tetes": [p["tete"] for p in lot["prs"]], "fin": maintenant}
    return gardes
