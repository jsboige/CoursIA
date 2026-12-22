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

La regle a ete ELABOREE sur le registre reel, pas sur une intuition : **155
enveloppes `held`** dans le registre (154 avec une fenetre datee, 1 sans --
la regle ne s'y applique pas). Sur les 154 : **20** publiees AVANT le debut
de leur fenetre (reservations pre-run), **123** publiees dans la tolerance de
60 s (dont 4 avec une derive de quelques secondes, et 119 autres : 110 quasi
simultanees, 9 avec une derive de 8 a 57 s), et **11 annonces tardives** --
dont 7 premieres annonces d'une fenetre deja commencee (le cas a interdire) et
**4 renouvellements** d'une fenetre deja publiee (une fenetre que la flotte
connait deja : les refuser casserait la liberation du device et le
renouvellement de l'occupation). Les quatre formes nommees dans le corps de
la PR ne designent que 35 des 154 : les **119 autres** sont les enveloppes
admises par la tolerance.

OU LA REGLE S'APPLIQUE, ET POURQUOI LA :

* **au build** (`append`) -- la regle est refusee. C'est la que l'ecart se
  produit : une enveloppe ne peut pas etre construite si sa fenetre a deja
  commence ET si cette fenetre n'a jamais ete annoncee. Le build lit les
  annonces **PUBLIEES** du poste local (les archives `posted/`) pour
  distinguer une premiere annonce tardive d'un renouvellement : une annonce
  restee en attente dans le spool local n'est connue que de ce poste, elle ne
  prouve pas que la flotte connait la reservation. L'IDENTITE d'une fenetre
  porte le DEVICE : une fenetre annoncee sur `gpu2` ne rend pas une annonce
  tardive sur `gpu0` un renouvellement de la sienne ;
* **au verdict** (`evaluate_gpu_pending`) -- une enveloppe deja publiee, ou
  ecrite sans passer par `append`, ne vaut pas autorisation : la ou la gate
  aurait rendu `OK_TO_RUN`, elle rend `HOLD` et nomme l'ecart. Aucun autre
  verdict ne bouge. La fenetre RENOUVELEE reste admise si l'une de ses
  annonces publiees etait pre-run (`late_reservation`) ;
* **pas au parsing** (`parse_observation`, la reduction) -- l'enveloppe
  tardive reste lisible et reste pliee dans l'etat : la rejeter effacerait
  du registre une occupation reelle.

Ce module porte la DECISION (des fonctions pures, sans disque, sans reseau,
sans horloge implicite), comme `debt_ledger_gate.py` porte celle de la gate.
L'organe (`debt_ledger.py`) garde ce qui parle au monde : le disque, le
depot git, l'horloge et le journal.
"""
from __future__ import annotations

import json
from collections.abc import Iterable, Sequence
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


def entity_key(entity: object) -> str | None:
    """L'identite du device annonce : la machine et le GPU.

    Sans elle, deux fenetres de deux machines (ou de deux GPU d'une meme
    machine) se confondent : une reservation publiee pour `gpu0` heriterait
    de l'annonce d'une fenetre de `gpu2` qui n'a rien a voir (reserve du
    coordinateur du 2026-12-17 13:29Z).

    L'entite est rendue sous sa forme canonique (cles triees) : la cle
    identifie le device, elle n'en cache pas la lecture.
    """
    if not isinstance(entity, dict) or not entity:
        return None
    return json.dumps(entity, sort_keys=True, ensure_ascii=False)


def announce_key(
    *, holder: object, started_at: datetime | None, entity: object = None
) -> tuple[str, str, str] | None:
    """L'identite de la fenetre annoncee : ``(detenteur, debut, device)``.

    Deux envelopes qui portent le meme triplet designent la MEME fenetre : un
    renouvellement de cette fenetre ne reserve rien de neuf. Le device fait
    partie de l'identite : une fenetre nouvelle sur un autre GPU (ou sur une
    autre machine) n'est PAS un renouvellement, meme detenteur et meme debut.
    """
    if not holder or started_at is None:
        return None
    device = entity_key(entity)
    if device is None:
        return None
    return (str(holder), started_at.isoformat(), device)


def announced_windows(observations: Iterable[Any]) -> set[tuple[str, str, str]]:
    """Les fenetres `held` deja annoncees par un ensemble d'observations.

    L'appelant fournit les observations (spool local, archives, branche) :
    ce module ne lit rien. Une observation illisible, sans date, sans
    detenteur ou sans device est ignoree -- elle ne prouve aucune fenetre.
    """
    windows: set[tuple[str, str, str]] = set()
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
        key = announce_key(
            holder=fields.get("holder"),
            started_at=started_at,
            entity=observation.get("entity"),
        )
        if key is not None:
            windows.add(key)
    return windows


def prerun_refusal(
    *,
    state: object,
    holder: object = None,
    started_at: datetime | None,
    observed_at: datetime | None,
    entity: object = None,
    announced: Iterable[tuple[str, str, str]] = (),
) -> str | None:
    """Le BUILD doit-il refuser cette observation ? Une raison, ou None.

    La raison nomme l'ecart et la regle, pour que la lane qui a tente
    l'annonce tardive sache quoi corriger : publier une enveloppe dont la
    fenetre commence a sa publication, ou republier le renouvellement d'une
    fenetre deja annoncee (la liste `announced`).

    Un RENOUVELLEMENT d'une fenetre deja annoncee est ADMIS : la flotte
    connait deja cette occupation, l'enveloppe ne reserve rien de neuf, et la
    refuser empecherait la liberation du device. Cette garantie porte sur ce
    que la FLOTTE a vu : l'appelant ne fournit donc que des observations
    **publiees** (reserve du coordinateur du 2026-12-17 13:29Z) -- une
    annonce restee dans le spool local n'est connue que de ce poste.
    """
    delay = pre_run_gap(state=state, started_at=started_at, observed_at=observed_at)
    if delay is None:
        return None
    key = announce_key(holder=holder, started_at=started_at, entity=entity)
    if key is not None and key in set(announced):
        return None
    return (
        f"observation held publiee {int(delay)} s apres le debut de la fenetre "
        f"qu'elle annonce (started_at={started_at.isoformat()}, "
        f"observed_at={observed_at.isoformat()}) -- une observation held est "
        "PRE-RUN : sa fenetre commence a sa publication"
    )


def _aware_moment(raw: object) -> datetime | None:
    """Un horodatage lisible ET date d'un fuseau, sinon None."""
    try:
        moment = datetime.fromisoformat(str(raw).replace("Z", "+00:00"))
    except ValueError:
        return None
    return moment if moment.tzinfo is not None else None


def late_reservation(records: Sequence[Any]) -> str | None:
    """La reservation en vigueur a-t-elle ete annoncee APRES son lancement ?

    ``records`` porte les observations PUBLIEES d'UN device (attributs
    ``observation_id``, ``observed_at``, ``entity``, ``fields``). Un snapshot
    les rend champ par champ : les morceaux d'une meme observation sont
    d'abord reunis par leur identifiant, pour que l'ecart se mesure sur ce
    qu'une observation a dit, et non sur une ligne fusionnee dont la date est
    celle du dernier champ touche.

    Rend la raison du refus, ou None. Un RENOUVELLEMENT est admis quand une
    annonce de la MEME fenetre etait pre-run. Une fenetre dont toutes les
    annonces sont tardives ne le devient pas a force d'etre republiee : sans
    cela, une seconde copie de l'enveloppe fautive suffirait a l'autoriser.
    """
    observations: dict[str, tuple[datetime, Any, dict[str, Any]]] = {}
    for record in records:
        known = observations.setdefault(
            record.observation_id, (record.observed_at, record.entity, {})
        )
        known[2].update(record.fields)
    if not observations:
        return None
    pre_run = set()
    for observed_at, entity, fields in observations.values():
        started_at = _aware_moment(fields.get("started_at"))
        if fields.get("state") != "held" or started_at is None:
            continue
        if pre_run_gap(state="held", started_at=started_at, observed_at=observed_at) is None:
            pre_run.add(
                announce_key(
                    holder=fields.get("holder"), started_at=started_at, entity=entity
                )
            )
    observed_at, entity, fields = max(observations.values(), key=lambda item: item[0])
    return prerun_refusal(
        state=fields.get("state"),
        holder=fields.get("holder"),
        started_at=_aware_moment(fields.get("started_at")),
        observed_at=observed_at,
        entity=entity,
        announced=pre_run - {None},
    )
