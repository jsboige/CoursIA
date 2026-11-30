#!/usr/bin/env python3
"""Le MOTIF COURANT d'un rendu : l'echec d'outil d'aujourd'hui, ou le code
cite au passe.

Reviews du coordinateur (25/11 et 26/11, #28440) : un code lu n'importe ou
dans le commentaire degelait le grain d'une barriere reelle pour la flotte.

Ce module decide : un code d'echec n'est le motif **courant** que si sa
clause ne porte aucun marqueur d'**historique** ET que sa forme est
**positivement identifiee** ET **bornee au bloc courant** (format explicite
`motif: <code>`, ou forme Rust mesuree -- voir `tapis_relache_forme`). Un
code cite au passe, ou sans forme, ne degele rien : le gel reste global
(fail-CLOSED).

Le vocabulaire des motifs d'echec d'OUTIL est **ferme** (cinq mesures du
dispatch `c0035b`, 24/11 ; deux codes du harnais `nb_coder` ajoutes le 29/11
sur des grains mesures) ; celui des marqueurs d'historique est **ouvert**.
"""
from __future__ import annotations

import re
import unicodedata

from coordination.tapis_relache_forme import codes_identifies

#: Les motifs d'echec d'OUTIL mesures : l'echec est dans la chaine
#: d'outillage de la lane, pas dans le grain -- un grain rendu pour l'un de ces
#: motifs n'est gele que pour la lane qui l'a rendu.
#:
#: Cinq codes du dispatch `c0035b` (24/11) ; deux codes du harnais `nb_coder`
#: ajoutes le 29/11 : les deux seuls grains libres du tirage de 10:07Z
#: (#29145, #29179) avaient ete ecartes `RELACHEE` parce que leurs codes,
#: rendus sous la forme explicite `motif: <code>`, en etaient absents. Ce sont
#: des defauts de la chaine productrice -- la classe de `verify-reject`.
#: Tout code hors liste reste fail-CLOSED : gele pour toute la flotte.
MOTIFS_ECHEC_OUTIL = frozenset({
    "stage2-call-failed", "verify-reject",
    "refused-revise-trace-mismatch", "built-structure-mismatch",
    "stage2-unparsed", "stage1-unaddressable-creation-plan",
    "built-execution-failed",
})

#: Les marqueurs d'un motif **cite** (le passe) : la clause qui les porte ne
#: decrit pas le motif courant du rendu, elle se souvient. Les formes sont
#: sans accent : le texte est normalise (accents retires) avant d'etre lu.
MARQUES_HISTORIQUES = frozenset({
    "precedent", "precedente", "precedents", "precedentes",
    "historique", "historiques",
    "ancien", "ancienne", "anciens", "anciennes",
    "passe", "passees", "autrefois",
    "rappelle", "rappellent", "rappelant",
    "mentionne", "mentionnent", "mentionnant",
    "dernier", "derniere", "derniers", "dernieres",
})

#: Un motif est un CODE : il se reconnait a ses separateurs (`-`, `_`), pas a
#: un sous-motif (`verify-reject` ne se lit pas dans `verify-rejected`).
_TOKEN_RE = re.compile(r"[\w-]+")

#: Une CLAUSE : une phrase ou un fragment separe par `;` ou un saut de ligne.
#: Le marqueur d'historique et le code doivent etre dans la meme clause.
_CLAUSE_RE = re.compile(r"[;\n]+")


def _sans_accents(texte: str) -> str:
    """Le texte normalise : les accents retires, la casse conservee."""
    return "".join(c for c in unicodedata.normalize("NFKD", texte or "")
                   if not unicodedata.combining(c))


def codes(corps: str) -> set[str]:
    """Les codes d'echec d'OUTIL cites dans le commentaire."""
    jetons = {t.lower() for t in _TOKEN_RE.findall(_sans_accents(corps))}
    return jetons & MOTIFS_ECHEC_OUTIL


def codes_historiques(corps: str) -> set[str]:
    """Les codes d'echec cites **au passe** : leur clause porte un marqueur.

    Une clause sans marqueur ne prouve rien : le code y est le motif
    courant -- c'est la forme mesuree des rendus de production (Rust, 22/11).
    """
    trouves: set[str] = set()
    for clause in _CLAUSE_RE.split(_sans_accents(corps)):
        jetons = {t.lower() for t in _TOKEN_RE.findall(clause)}
        if jetons & MARQUES_HISTORIQUES:
            trouves |= jetons & MOTIFS_ECHEC_OUTIL
    return trouves


def est_echec_outil(corps: str) -> bool:
    """Le rendu dit-il un echec d'OUTIL **courant** ?

    Fail-CLOSED : un code cite au passe n'est pas le motif courant ; un code
    cite dans une forme non identifiee non plus ; un melange de codes reste
    ambigu -- le grain reste donc gele pour toute la flotte (le comportement
    d'avant), plutot que de degeler sur une lecture unilaterale.
    """
    trouves = codes(corps)
    if not trouves:
        return False
    if codes_historiques(corps):
        return False
    # Le corps est normalise : la forme Rust mesuree ecrit « fournee ».
    return bool(codes_identifies(_sans_accents(corps)) & trouves)
