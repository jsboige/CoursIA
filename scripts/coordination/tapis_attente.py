#!/usr/bin/env python3
"""L'ecart d'attente d'un grain : la PAUSE explicite (#27726).

Une regle, et une seule : le **dernier** marqueur du fil est un `[RELEASED]`
qui porte une **condition** (`attend: #N` ou `attend: Q<id>`). L'ecart ne
porte **aucun delai** : il tient jusqu'a la levee de la condition (l'issue
ou la PR citee fermee) ou jusqu'a un marqueur posterieur. `attend: Q-...`
gele la flotte (arbitrage externe) ; `attend: #N` est une **retenue** : elle
ne gele que la lane qui l'a posee (#29540, T4). `attend: flotte #N` retablit
le gel general ; une lane illisible gele la flotte (fail-closed, #28440).

**La regle RELACHEE a ete retiree le 30/11 (#27726)** : un `[RELEASED]` sans
`attend:` ne gele plus rien, il veut dire « je rends la main ».

Detail, mesures et traces : `docs/reference/tapis-rapide.md` (section
« La pause explicite », et « La regle RELACHEE -- retiree »).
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
    if cites and not ev.attend.lstrip().lower().startswith("flotte"):
        if ev.lane and ev.lane != ctx["lane"]:
            return None  # retenue d'une autre lane : le grain reste servable
        # lane illisible : fail-closed, la pause gele la flotte (#28440)
    age = round((ctx["maintenant"] - ev.quand).total_seconds() / 86400, 1)
    return f"pause de {ev.lane or '?'} il y a {age} j : attend {ev.attend}"
