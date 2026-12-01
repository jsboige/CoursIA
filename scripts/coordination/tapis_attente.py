#!/usr/bin/env python3
"""L'ecart d'attente d'un grain : la PAUSE explicite (#27726).

Une regle, et une seule : le **dernier** marqueur du fil est un `[RELEASED]`
qui porte une **condition** (`attend: #N` ou `attend: Q<id>`). L'ecart ne
porte **aucun delai** : il tient jusqu'a la levee de la condition -- l'issue
ou la PR citee fermee -- ou jusqu'a un marqueur posterieur, qui rend le
grain de nouveau servable. Une condition sans numero (une question user)
n'est pas mesurable par la lecture : elle tient jusqu'a un marqueur
posterieur.

**La regle RELACHEE a ete retiree le 30/11 (#27726).** Un `[RELEASED]`
sans `attend:` ne gele plus rien : il veut dire « je rends la main », et le
grain est prunable tout de suite -- par le tapis comme par
`scripts/check_lane_claim.py`. Le motif d'un rendu (barriere, echec d'outil)
ne vaut plus un gel. Restent les ecarts de recul qui mesurent autre chose :
`COUVERTE` (une PR ouverte cite l'issue) et `PLAFOND` (une EPIC deja
visitee).

Vocabulaire, mesures et traces de la regle retiree :
`docs/reference/tapis-rapide.md` (section « La regle RELACHEE -- retiree »).
"""
from __future__ import annotations

import re

_CITE_RE = re.compile(r"#(\d+)\b")


def pause(evts: list, ctx: dict) -> str | None:
    """Une pause explicite (#27726) : le dernier marqueur est un [RELEASED]
    qui porte une condition (`attend: #N` ou `attend: Q<id>`)."""
    if not evts or evts[-1].marque != "RELEASED" or not evts[-1].attend:
        return None
    ev = evts[-1]
    cites = [int(x) for x in _CITE_RE.findall(ev.attend)]
    if cites and not any(n in ctx["ouverts"] for n in cites):
        return None  # condition levee : l'issue redevient servable
    age = round((ctx["maintenant"] - ev.quand).total_seconds() / 86400, 1)
    return f"pause de {ev.lane or '?'} il y a {age} j : attend {ev.attend}"
