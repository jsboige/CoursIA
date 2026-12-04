"""Collecte de la fenetre de runs -- module dedie (#26468).

Ce module ne connait que la **fenetre** : il liste les runs de l'API Actions
et la borne COTE CLIENT. Il ne connait ni le rapport, ni les jobs, ni les
pools : la mesure elle-meme vit dans `measure_checkout_p90.py`, qui l'appelle.

Le client HTTP est **injecte** (`api`) : un seul point d'injection pour les
tests, et aucun module qui se reimporte.

## Pourquoi aucun filtre serveur

Mesure firsthand du 2026-12-02 vers 23:40Z, sur l'API Actions de
`jsboige/CoursIA` (`per_page=100`) :

| requete | page 1 | page 10 | page 11 | page 41 |
| --- | --- | --- | --- | --- |
| `event=pull_request` | 100 runs, `total_count` 2 500 | 100 runs, `total_count` 2 500 | **0 run**, `total_count` 0 | -- |
| sans filtre | 100 runs, `total_count` 40 000 | -- | 100 runs, `total_count` 40 000 | 100 runs, `total_count` 40 000 |

Une liste **filtree** est plafonnee a 1 000 resultats : au-dela, l'API rend
une page vide, et son `total_count` tombe a zero. Une liste **sans filtre**
ne l'est pas. C'est pourquoi l'URL ne porte plus aucun filtre, et pourquoi le
declencheur est filtre **cote client** : un filtre serveur plafonne ne peut
pas decider de la fenetre d'une mesure -- il ferait annonces « fenetre
complete » une fenetre qui ne couvre que 3 h 30 au lieu de 24 h.

Le filtre `created` disparait pour la meme raison, et parce qu'il etait
incoherent : sur la meme journee il annoncait `total_count` = 2 500 a la
page 1 et 0 a la page 11.
"""
from __future__ import annotations

import sys
from datetime import datetime, timedelta
from pathlib import Path
from typing import Callable

sys.path.insert(0, str(Path(__file__).resolve().parent))

from checkout_mesure import FMT, ts  # noqa: E402

REPO = "jsboige/CoursIA"

#: Plafond de pages de runs lus. La pagination s'arrete a la borne basse de
#: la fenetre (la liste est triee du plus recent au plus ancien) : ce plafond
#: ne mord que sur une fenetre qui contiendrait plus de 100 000 runs, et il
#: existe pour qu'une liste non bornee ne consomme pas le quota.
PAGES_MAX = 1000

#: Marge de securite de la borne basse, en secondes.
#:
#: L'API Actions rend les runs du plus recent au plus ancien, mais PAS
#: exactement : mesure du 2026-12-02 a 20:15Z, sur 20 pages (2 000 runs),
#: **3 inversions**, de **1 s** au plus. La borne basse est donc appliquee
#: avec cette marge (300 fois le jitter mesure) : la pagination s'arrete
#: quand la page entiere est plus ancienne que la fenetre a la marge pres.
#: Au-dela de la marge, l'ordre n'est plus garanti et l'instrument refuse
#: plutot que de tronquer la fenetre en silence.
TOLERANCE_S = 300.0


def runs_url(page: int) -> str:
    """URL Actions : la fenetre de la mesure est bornee COTE CLIENT.

    L'URL ne porte **aucun filtre** -- ni `created` (incoherent : il
    annonce 2 500 runs a la page 1 et 0 a la page 11), ni `event` (une
    liste filtree est plafonnee a 1 000 resultats : la page 11 est vide).
    """
    return f"/repos/{REPO}/actions/runs?per_page=100&page={page}"


def collect_runs(
    start: datetime,
    end: datetime,
    limit: int | None,
    workflow: str = "",
    event: str = "pull_request",
    *,
    api: Callable[[str], dict],
) -> tuple[list[dict], bool]:
    """Collecte du plus recent au plus ancien, bornes incluses a la seconde.

    La fenetre est bornee **cote client** : un run dont `created_at` sort de
    `[start, end]` n'y entre pas, et la pagination s'arrete des que la liste
    en sort. Le declencheur est filtre de la meme facon : une liste filtree
    cote serveur serait plafonnee a 1 000 resultats, et la fenetre annoncee
    ne serait pas celle mesuree.

    L'arret repose sur l'ordre de la liste, qui n'est pas exactement trie :
    mesure du 2026-12-02 a 20:15Z, sur 20 pages (2 000 runs), **3
    inversions**, de **1 s** au plus. La borne basse est donc appliquee avec
    une TOLERANCE (`TOLERANCE_S`) : la pagination s'arrete quand la page
    entiere est plus ancienne que la fenetre a la tolerance pres, et une
    inversion **superieure a la tolerance** est refusee -- au-dela, l'ordre
    n'est plus garanti et la borne basse deviendrait une troncature
    silencieuse.

    Une page **vide** est refusee, sauf deux cas : la borne basse a ete
    atteinte (la page entiere sortait de la fenetre), ou la liste est
    epuisee (le nombre de runs lus atteint le `total_count` de l'API). Une
    page vide qui arrive avant cela signifie que la liste a ete **tronquee** :
    l'instrument refuse plutot que d'annoncer une fenetre complete qu'il n'a
    pas mesuree.

    Un run lu **deux fois** n'est pas une erreur : il compte une fois, et le
    nombre de doublons est rendu. Mesure firsthand du 2026-12-02 a 23:55Z,
    sur 8 pages de la liste reelle (797 runs) : **3 doublons**, tous trois
    portes par des runs de la MEME seconde (2026-12-02T21:37:18Z). L'API
    n'ordonne pas de facon stable les runs de Created_at identique : entre
    deux pages, leur ordre peut changer, et la pagination par decalage
    relit alors le meme run. Refuser ce doublon ferait echouer la mesure
    sur une donnee reelle ; le compter, c'est le dire.

    Le temoin `complete` distingue une limite atteinte d'une fenetre
    epuisee. `limit=None` garde tous les runs de la fenetre.

    Rend `(runs, fenetre_completee, doublons)`.
    """
    found: list[dict] = []
    seen: set[int] = set()
    page = 1
    complete = False
    borne_atteinte = False
    doublons = 0
    tolerance = timedelta(seconds=TOLERANCE_S)
    while True:
        data = api(runs_url(page))
        batch = data.get("workflow_runs")
        count = data.get("total_count")
        if not isinstance(batch, list):
            raise RuntimeError("liste des runs invalide")
        if not isinstance(count, int) or isinstance(count, bool) or count < 0:
            raise RuntimeError("total_count des runs invalide")
        if not batch:
            if not borne_atteinte and len(seen) != count:
                raise RuntimeError(
                    "liste des runs vide alors que la borne basse de la fenetre"
                    " n'est pas atteinte : la fenetre ne peut pas etre couverte"
                    " (troncature silencieuse refusee)"
                )
            complete = True
            break

        moments: list[datetime] = []
        for run in batch:
            try:
                run_id = run["id"]
                created = ts(run["created_at"])
            except (KeyError, TypeError, ValueError) as exc:
                raise RuntimeError("run invalide") from exc
            if not isinstance(run_id, int) or created is None:
                raise RuntimeError("run invalide")
            moments.append(created)
        jitter = max(
            ((b - a).total_seconds() for a, b in zip(moments, moments[1:])),
            default=0.0,
        )
        if jitter > TOLERANCE_S:
            raise RuntimeError(
                "ordre des runs non garanti ("
                f"{jitter:.0f} s > {TOLERANCE_S:.0f} s) : la fenetre ne peut pas"
                " etre bornee"
            )

        for run, created in zip(batch, moments):
            run_id = run["id"]
            if run_id in seen:
                # Un run de meme seconde, reordonne par l'API entre deux
                # pages : il est compte une fois, et le doublon est declare.
                doublons += 1
                continue
            seen.add(run_id)
            if created < start or created > end:
                # Hors fenetre stricte : le run n'entre pas dans la mesure.
                # La borne basse, elle, est appliquee plus bas, sur la page
                # entiere -- c'est elle qui arrete la pagination.
                continue
            if event and run.get("event") != event:
                # Le declencheur est filtre COTE CLIENT : un filtre serveur
                # plafonne la liste a 1 000 resultats, et la fenetre annoncee
                # ne serait pas celle mesuree.
                continue
            if not workflow or run.get("name") == workflow:
                found.append(run)
                if limit is not None and len(found) > limit:
                    return found[:limit], False, doublons
        if min(moments) < start - tolerance:
            # La page entiere sort de la fenetre : elle est epuisee pour
            # notre fenetre.
            borne_atteinte = True
            complete = True
            break
        page += 1
        if page > PAGES_MAX:
            raise RuntimeError("pagination des runs non bornee")
    return found, complete, doublons
