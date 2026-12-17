#!/usr/bin/env python3
"""L'OBSERVATION `held` EST PRE-RUN -- la regle, dans des fonctions pures.

Le protocole du ledger GPU (`docs/coordination/gpu-reservation.md`) impose de
publier l'observation `held` **avant** le geste de lancement : « pas apres --
sinon collision possible ». L'observation `held` decrit une **reservation
pre-run** : elle annonce une fenetre qui n'a pas encore commence, pour que
les autres lanes la voient avant que le device ne soit occupe.

Rien ne l'imposait a l'organe. `debt_ledger.py append` acceptait une
enveloppe dont la fenetre (`started_at`) avait commence avant l'observation
(`observed_at`) : une annonce **tardive** etait indiscernable d'une annonce
pre-run.

L'incident qui a rendu la regle visible (#32537) : le 16/12/2026, la chaine
8B a ete lancee sur le GPU 2 a 08:32:24Z et l'enveloppe `held`
(`obs-eb684066d62bce8f`) n'a ete publiee qu'a 21:17Z -- 12 h 44 apres. Elle
portait `started_at = 08:32:24Z` et `observed_at = 21:17Z` : elle decrivait
une fenetre deja commencee, et rien ne l'avait dit.

La regle a ete ELABOREE sur le registre reel, pas sur une intuition : 154
enveloppes `held` publiees, 20 fenetres encore futures a la publication
(reservations pre-run), 4 ecarts de quelques secondes (derive d'horloge), et
**11 annonces tardives** -- dont 7 premieres annonces d'une fenetre deja
commencee (le cas a interdire) et **4 renouvellements** d'une fenetre deja
publiee (une fenetre que la flotte connait deja : les refuser casserait la
liberation du device et le renouvellement de l'occupation).

OU LA REGLE S'APPLIQUE, ET POURQUOI LA :

* **au build** (`append`) -- la regle est refusee. C'est la que l'ecart se
  produit : une enveloppe ne peut pas etre construite si sa fenetre a deja
  commence ET si cette fenetre n'a jamais ete annoncee. Le build lit
  l'historique du poste local (spool + archives) pour distinguer une
  premiere annonce tardive d'un renouvellement ;
* **pas a la lecture** (`parse_observation`, la reduction, la gate) -- une
  enveloppe deja publiee reste lisible, et la gate garde son contrat. Une
  regle de refus a la lecture rendrait le registre illisible (tout le
  registre, pas la seule ligne fautive) et deplacerait le verdict de la
  gate -- dont le contrat est fige par un temoin de contrat rejoue octet
  pour octet.

Ce module porte la DECISION (des fonctions pures, sans disque, sans reseau,
sans horloge implicite), comme `debt_ledger_gate.py` porte celle de la gate.
L'organe (`debt_ledger.py`) garde ce qui parle au monde : le disque, le
depot git, l'horloge et le journal.
"""
from __future__ import annotations

from collections.abc import Iterable
from datetime import datetime
from typing import Any

#: Tolerance d'horloge, en secondes. L'observation et le debut de fenetre
#: sont ecrits par deux gestes distincts : une tolerance courte absorbe le
#: decalage des deux horloges et le cas `started_at == observed_at`, sans
#: jamais tolerer une annonce tardive (l'incident du 16/12 etait de 12 h 44).
CLOCK_SKEW_SECONDS = 60


def pre_run_gap(
    *,
    state: object,
    started_at: datetime | None,
    observed_at: datetime | None,
) -> float | None:
    """L'ecart entre le debut de la fenetre annoncee et l'observation.

    Rend l'ecart **en secondes** quand l'observation annonce une fenetre
    deja commencee, et None quand la regle ne s'applique pas :

    * l'observation n'est pas un `held` (`released`, `stale`) ;
    * elle ne date pas sa fenetre (pas de `started_at`) ;
    * sa fenetre commence a l'observation ou apres (fenetre future ou
      fenetre qui s'ouvre maintenant) : c'est la forme pre-run nominale.

    La fonction est pure : aucun disque, aucun reseau, aucune horloge
    implicite, aucune ecriture.
    """
    if state != "held":
        return None
    if started_at is None or observed_at is None:
        return None
    delay = (observed_at - started_at).total_seconds()
    if delay <= CLOCK_SKEW_SECONDS:
        return None
    return delay


def announce_key(
    *, holder: object, started_at: datetime | None
) -> tuple[str, str] | None:
    """L'identite de la fenetre annoncee : ``(detenteur, debut de fenetre)``.

    Deux envelopes qui portent le meme couple designent la MEME fenetre : un
    renouvellement de cette fenetre ne reserve rien de neuf.
    """
    if not holder or started_at is None:
        return None
    return (str(holder), started_at.isoformat())


def announced_windows(observations: Iterable[Any]) -> set[tuple[str, str]]:
    """Les fenetres `held` deja annoncees par un ensemble d'observations.

    L'appelant fournit les observations (spool local, archives, branche) :
    ce module ne lit rien. Une observation illisible, sans date ou sans
    detenteur est ignoree -- elle ne prouve aucune fenetre.
    """
    windows: set[tuple[str, str]] = set()
    for observation in observations:
        if not isinstance(observation, dict):
            continue
        fields = observation.get("fields") or {}
        if not isinstance(fields, dict) or fields.get("state") != "held":
            continue
        started_raw = fields.get("started_at")
        if not started_raw:
            continue
        try:
            started_at = datetime.fromisoformat(str(started_raw).replace("Z", "+00:00"))
        except ValueError:
            continue
        key = announce_key(holder=fields.get("holder"), started_at=started_at)
        if key is not None:
            windows.add(key)
    return windows


def prerun_refusal(
    *,
    state: object,
    holder: object = None,
    started_at: datetime | None,
    observed_at: datetime | None,
    announced: Iterable[tuple[str, str]] = (),
) -> str | None:
    """Le BUILD doit-il refuser cette observation ? Une raison, ou None.

    La raison nomme l'ecart et la regle, pour que la lane qui a tente
    l'annonce tardive sache quoi corriger : publier une enveloppe dont la
    fenetre commence a sa publication, ou republier le renouvellement d'une
    fenetre deja annoncee (la liste `announced`).

    Un RENOUVELLEMENT d'une fenetre deja annoncee est ADMIS : la flotte
    connait deja cette occupation, l'enveloppe ne reserve rien de neuf, et la
    refuser empecherait la liberation du device.
    """
    delay = pre_run_gap(state=state, started_at=started_at, observed_at=observed_at)
    if delay is None:
        return None
    key = announce_key(holder=holder, started_at=started_at)
    if key is not None and key in set(announced):
        return None
    return (
        f"observation held publiee {int(delay)} s apres le debut de la fenetre "
        f"qu'elle annonce (started_at={started_at.isoformat()}, "
        f"observed_at={observed_at.isoformat()}) -- une observation held est "
        "PRE-RUN : sa fenetre commence a sa publication"
    )
