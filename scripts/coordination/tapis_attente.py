#!/usr/bin/env python3
"""L'ecart d'attente d'un grain : la PAUSE explicite (#27726).

Une regle : le **dernier** marqueur du fil est un `[RELEASED]` portant une
condition (`attend: #N` ou `attend: Q<id>`), sans delai -- elle tient jusqu'a
sa levee (cible fermee : issue OU PR, #30613) ou a un marqueur posterieur.
`attend: Q-...` gele la flotte (arbitrage externe) ; `attend: #N` ne reteint
que la lane qui l'a posee (#29540, T4) ; `attend: flotte #N` retablit le gel
general ; une lane illisible gele la flotte (fail-closed, #28440). Sans
condition, un `[RELEASED]` ne gele rien (30/11, #27726) : « je rends la main ».
Detail et traces : `docs/reference/tapis-rapide.md`.
"""
from __future__ import annotations

import re

_CITE_RE = re.compile(r"#(\d+)\b")


def cibles(evts: list) -> list[int]:
    """Les `#N` que la pause du fil cite (#30613) ; vide sans pause ni numero (Q<id>)."""
    if not evts or evts[-1].marque != "RELEASED" or not evts[-1].attend:
        return []
    return [int(x) for x in _CITE_RE.findall(evts[-1].attend)]


def pause(evts: list, ctx: dict) -> str | None:
    """Une pause explicite (#27726) : le dernier marqueur est un [RELEASED] conditionnel."""
    if not evts or evts[-1].marque != "RELEASED" or not evts[-1].attend:
        return None
    ev = evts[-1]
    cites = cibles(evts)
    if cites and not any(n in ctx["ouverts"] for n in cites):
        return None  # condition levee : l'issue redevient servable
    if cites and not ev.attend.lstrip().lower().startswith("flotte"):
        if ev.lane and ev.lane != ctx["lane"]:
            return None  # retenue d'une autre lane : le grain reste servable
        # lane illisible : fail-closed, la pause gele la flotte (#28440)
    age = round((ctx["maintenant"] - ev.quand).total_seconds() / 86400, 1)
    return f"pause de {ev.lane or '?'} il y a {age} j : attend {ev.attend}"
