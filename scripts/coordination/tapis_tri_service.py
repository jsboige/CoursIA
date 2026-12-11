#!/usr/bin/env python3
"""LE SERVICE DU TAPIS : la file, le quota des conteneurs, le tri final (#28831).

Seam d'extraction de `tapis_rapide.py` (plafond de lignes, 10/12) : la
**clef de tri du service** y tient, avec la regle d'**arbitrage I7** -- les
conteneurs de CONSOLIDATION sont exemptes de la composante `conteneur`.

Ce que l'arbitrage decide (coordinateur, 10/12, #28831, commentaire
7577449047) : une consolidation passe en tete **meme quand c'est un
conteneur** (le mandat du 18/11 et G-VAR-1 la placent en premier). Un
conteneur ORDINAIRE passe toujours apres les grains (#26926) : il demande
une lecture et un `--paths`, il ne prend jamais la place d'un grain.

La clef a trois composantes, dans cet ordre :

1. les **claims** de la lane d'abord ("vos claims en tete", choix de
   conception ecrit) ;
2. les issues **jamais visitees** avant les deja visitees (invariant de
   couverture, #27590) ;
3. les **conteneurs** ordinaires apres les grains.

Le predicat de consolidation est celui de `tapis_avantages.est_consolidation`
-- l'organe de la consolidation, pas une copie : la meme regle que la mesure
de `tapis_defilement`.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_avantages

# Part au plus des conteneurs (EPIC, parapluie) : la lane recoit des grains, pas des Epics ;
# ils completent la liste apres les grains, avec leur procedure --paths (#26926).
PART_CONTENEURS = 0.25


def est_consolidation(e, conso: set[int]) -> bool:
    """Une issue de consolidation : label, ou famille dont la racine l'est.

    Le predicat est celui de `tapis_avantages.est_consolidation` -- l'organe
    de la consolidation, pas une copie.
    """
    return tapis_avantages.est_consolidation(
        bool(getattr(e, "consolidation", False)),
        int(getattr(e, "famille", 0) or 0), conso)


def clef(e, jamais: set[int], conso: set[int]) -> tuple:
    """La clef de tri du service, pour un etat donne.

    `jamais` : les numeros des issues jamais visitees (hors marathon).
    `conso` : les racines de consolidation (`tapis_equilibre`).

    La composante `conteneur` vaut `VRAI` pour un conteneur ordinaire et
    `FAUX` pour un conteneur de consolidation : l'exemption de l'arbitrage
    I7 (#28831) est donc deja inscrite dans la clef.
    """
    return (not e.mon_claim, e.numero not in jamais,
            e.conteneur and not est_consolidation(e, conso))


def servir(tour, deja: list, grains: int, jamais: set[int], conso: set[int]) -> list:
    """Le service : la file, le quota des conteneurs, le second temps, le tri.

    `deja` : les claims de la lane, deja en tete de file.
    `tour` : l'ordre equilibre (`tapis_equilibre.ordre`).

    Le **quota des conteneurs** (#26926) borne la part des conteneurs dans
    le lot ; un conteneur que le quota ecarte passe en **second temps**. Une
    issue deja visitee ne prend jamais la place d'une issue jamais visitee
    (#27590). Le tri final est celui de la clef de service.
    """
    file = list(deja)
    pris = {e.numero for e in file}
    quota = max(1, int(grains * PART_CONTENEURS))
    reportes: list = []
    for e in tour:  # un conteneur ne passe que dans son quota
        if len(file) >= grains:
            break
        if e.visites > 0 and (jamais - pris):
            # Une issue deja visitée ne prend pas la place d'une jamais visitée.
            continue
        if e.conteneur and quota <= 0:
            reportes.append(e)  # jamais visitée : elle passe en second temps
            continue
        quota -= e.conteneur
        file.append(e)
        pris.add(e.numero)
    for e in reportes:  # second temps : les conteneurs jamais visités
        if len(file) >= grains:
            break
        file.append(e)
        pris.add(e.numero)
    file += [e for e in tour if e.numero not in pris][:max(grains - len(file), 0)]
    return sorted(file[:max(grains, 0)], key=lambda e: clef(e, jamais, conso))
