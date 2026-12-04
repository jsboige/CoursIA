#!/usr/bin/env python3
"""Les formes qui valent une VISITE (#27590, dispatch c2014 ; #c0242, 03/12).

Le secretariat et l'adjoint rendent compte d'une visite par une ligne
`[INFO]` : ils ne posent ni `[CLAIMED]` ni `[DELIVERED]`. Sans ces formes,
`visit_coverage` ne voit pas leurs visites, et l'issue qu'ils ont regardee
passe pour jamais servie. Le **double tag** d'une lane (`[INFO][SECRETARY]`)
est l'une de ces formes : le secretariat l'ecrit sans le mot « visite ».

Le **dossier de cloture** (`[CLOSURE PREFLIGHT]`) est la troisieme forme :
c'est la lecture de l'issue par le secretariat, et l'organe ne la voyait pas
(mesure du 03/12 : 3 des 11 issues « a zero visite » du dispatch c0242
venaient d'etre examinees le jour meme).

Une lecture n'est pas une avancee : ces evenements comptent pour les visites
et jamais pour `avancee()`, qui ne voit que `[DELIVERED]` et les commits
cites.
"""
from __future__ import annotations

import re

from coordination.tapis_marqueurs import (
    Evt, _DECOR, _FENCE_RE, _INFO_LIVRE_RE, _JAMAIS, _dt, _lane,
)

# `[INFO] Visite ...` : le mot suit immediatement le tag, une ligne `[INFO]`
# quelconque ne vaut pas une visite (119 formes `lane ...` mesurees sur 7 j).
#
# Le **double tag d'une lane** (`[INFO][SECRETARY] ...`) est lu tel qu'il est
# ecrit, sans exiger le mot « visite » : le secretariat pose ce prefixe sur sa
# tenue d'urne (`c0588 : urne balayee`, mesure du 03/12 sur #16886 et #17040),
# et c'est pourtant une lecture de l'issue par une lane (decision ai-01 du
# 03/12 : l'organe lit ce que les lanes ecrivent). L'ensemble est ferme sur
# purpose : un signal automatique (`## SIGNAL`, garde runner-variance) est un
# bot, pas une lane, et sa forme ne porte ni `[INFO]` ni tag de lane.
_TAGS_LANE = ("SECRETARY",)
_INFO_VISITE_RE = re.compile(
    _DECOR + r"\[INFO\][ \t]*(?:\[\s*(?:" + "|".join(_TAGS_LANE) + r")\s*\][ \t]*[^\n]*"
    r"|visite\b[^\n]*)", re.MULTILINE | re.IGNORECASE)
#: Une visite **annulee** n'est pas une visite : la ligne dit que la lecture
#: n'a pas eu lieu. Forme mesuree : `[INFO] Visite annulee -- ...`.
_ANNULEE_RE = re.compile(r"\bvisite\s+annul", re.IGNORECASE)
#: Le **dossier de cloture** du secretariat (`[CLOSURE PREFLIGHT]`) est une
#: LECTURE de l'issue par une lane : c'est une visite, meme si son marqueur
#: n'est pas une forme `[INFO]`. Mesure du 03/12 (dispatch c0242) : sur les 11
#: issues `candidate-delivered` a 0 visite, 3 venaient d'etre examinees par le
#: secretariat le jour meme -- l'organe ne les voyait pas, sa forme de visite
#: etant limitee aux deux lignes `[INFO]` (sa documentation le dit : « sans ces
#: formes, `visit_coverage` ne voit pas leurs visites »).
#:
#: La forme retenue est **le marqueur seul sur sa ligne**, suivi du gabarit
#: `schema: 1` puis `lane: <machine:workspace>` : mesure du 03/12 sur les 11
#: issues du lot, 16 dossiers, **16/16** portent cette forme. Ce sont ces
#: formes-la qui excluent les deux faux positifs : la mention en prose
#: (`Le dossier [CLOSURE PREFLIGHT] qui suit ...`) et le marqueur de fin
#: `[/CLOSURE PREFLIGHT]`.
_CLOSURE_RE = re.compile(
    _DECOR + r"\[\s*CLOSURE\s+PREFLIGHT\s*\][ \t\r]*$"
    r"(?:\r?\n[ \t]*schema:[ \t]*\d+[ \t\r]*$"
    r"(?:\r?\n[ \t]*lane:[ \t]*`?(?P<lane>[\w.-]+:[\w.-]+)`?[ \t\r]*$)?)?",
    re.MULTILINE | re.IGNORECASE)


def _ligne_de(texte: str, debut: int) -> str:
    """La ligne complete qui contient la position `debut`."""
    debut_ligne = texte.rfind("\n", 0, debut) + 1
    fin = texte.find("\n", debut)
    return texte[debut_ligne:fin if fin != -1 else len(texte)]


def evenements_info(comments: list[dict]) -> list[Evt]:
    """Les evenements de visite portes par une lecture de lane.

    Trois formes `[INFO]` (la visite, le double tag d'une lane, la livraison
    constatee) et le **dossier de cloture** (`[CLOSURE PREFLIGHT]`), qui est
    une lecture de l'issue par une lane comme les trois autres.

    La deduplication se fait par **ligne**, pas par le fragment capture : une
    ligne qui repond aux deux formes (`[INFO] Visite ... candidate-delivered`)
    ne compte qu'une fois. Une visite annulee ne compte pas.
    """
    evts: list[Evt] = []
    for c in comments:
        texte = _FENCE_RE.sub("", c.get("body") or "")
        quand = _dt(c.get("created_at")) or _JAMAIS
        lignes: dict[str, str | None] = {}
        for motif in (_INFO_VISITE_RE, _INFO_LIVRE_RE, _CLOSURE_RE):
            for m in motif.finditer(texte):
                ligne = _ligne_de(texte, m.start()).strip()
                if _ANNULEE_RE.search(ligne):
                    continue
                if ligne in lignes:
                    continue
                # Le dossier porte sa lane dans son gabarit ; les deux formes
                # `[INFO]` la prennent sur la ligne du marqueur.
                lignes[ligne] = m.groupdict().get("lane") or _lane(ligne, texte)
        for ligne, lane in lignes.items():
            evts.append(Evt(quand, "VISITE-INFO", lane, None, ligne))
    return sorted(evts, key=lambda e: e.quand)
