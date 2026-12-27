"""Le predicat du plafond hebdomadaire des EPICs (#22500 point 3) -- UN SEUL.

Deux organes le disent, et ils doivent dire la MEME chose :

- `scripts/check_lane_claim.py` -- le **controle** : il refuse un claim
  (`epic_visit_cap` -> `umbrella_visit_cause`) ;
- `scripts/coordination/tapis_rapide.py` -- le **tirage** : il propose un
  grain (`_plafond`).

Ils n'avaient pas la meme regle (mesure du 2026-12-04, #30488) : le controle
implementait la tranche 2 de #25443 -- « une visite passee et close de la MEME
lane arme aussi le plafond » -- et le tirage la tranche 1 -- « une visite par
semaine et par AUTRE lane ». Le tirage servait donc un EPIC que le controle
refusait : la lane payait la lecture du fil ET le controle, puis rendait la
main sans production (mesure : #14407, tirage du 2026-12-04, un grain sur
trois non servable des le controle).

Ce module porte la REGLE et le RAPPORT, et rien d'autre : aucun appel reseau,
aucun etat, une seule question -- « cette visite arme-t-elle le plafond pour
cette lane ? ».

La regle (#25443, tranche 2) : seule la visite **EN COURS** de la lane qui
interroge est ecartee -- ses evenements posterieurs a son dernier marqueur de
cloture. Une visite passee et close de cette lane continue donc d'armer le
plafond, datee par son marqueur de cloture. Sans marqueur de cloture, toute
la visite de la lane est en cours : rien n'est retire pour elle.

Le VOCABULAIRE des marqueurs qui arment le plafond est declare par
l'appelant (`ARMANT` par defaut) :

- le controle lit TOUS les marqueurs du fil (`armants=None` -- une
  `[OVERRIDE]`, un `[FROZEN]` y comptent) ;
- le tirage ne lit que `ARMANT` -- une prise en charge, une lecture d'une
  lane (`VISITE-INFO`, #27590) ou une cloture. La declaration du 21/11
  (#27590) reste : une remise de main (`[OVERRIDE]`) n'est pas une visite.

Le vocabulaire de CLOTURE, lui, est unique : `CLOSE` ci-dessus est le meme
que `check_lane_claim._CLOSE` et que `coordination.tapis_marqueurs.FERME` --
l'egalite des trois est verifiee par `scripts/tests/test_plafond_epic.py`,
elle n'est pas reecrite a chaque endroit.
"""
from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timedelta
from typing import Any

#: La fenetre du plafond : sept jours (#22500 point 3, `UMBRELLA_VISIT_CAP_DAYS`).
PLAFOND_EPIC_J = 7

#: Les marqueurs de CLOTURE -- une visite closee.
CLOSE = frozenset({"RELEASED", "DELIVERED", "CANCELLED", "ABANDONED", "DONE"})

#: Les marqueurs d'une VISITE : une prise en charge, ou une lecture d'une
#: lane (`VISITE-INFO`, #27590).
VISITE = frozenset({"CLAIMED", "CLAIMED-AMEND", "DELIVERED", "VISITE-INFO"})

#: Les marqueurs qui ARMENT le plafond : une visite ou une cloture.
ARMANT = VISITE | CLOSE


@dataclass(frozen=True)
class Visite:
    """Un marqueur de fil lu comme une visite : sa date, son marqueur, sa lane.

    `quand` est un `datetime` chez le tirage et une chaine ISO chez le
    controle : l'organe ne fait que COMPARER les dates d'un meme appelant, il
    ne les convertit pas (le controle les compare lexicalement, comme
    jusqu'ici, et la chaine serveur est en UTC).
    """

    quand: Any
    marque: str
    lane: str | None


def sans_visite_en_cours(visites: list[Visite], lane: str | None,
                         closes: frozenset[str] = CLOSE) -> list[Visite]:
    """Retire de `visites` la visite EN COURS de `lane`.

    Ce qui est retire : les evenements de `lane` posterieurs a son dernier
    marqueur de cloture -- le `[CLAIMED]` de la minute, l'`[OVERRIDE]` que le
    coordinateur vient de lui rendre. Ce qui reste : tout ce qui precede ou
    coincide avec la cloture, y compris la cloture elle-meme -- une visite
    passee et close continue d'armer le plafond, datee par son marqueur.

    Sans marqueur de cloture, toute la visite de la lane est en cours : rien
    n'est retire pour elle, et le filtre n'a plus rien a dire.

    `lane` falsy : la lane qui interroge n'est pas designee, rien n'est
    ecarte.
    """
    if not lane:
        return list(visites)
    fins = [v.quand for v in visites
            if v.lane == lane and (v.marque or "").upper() in closes]
    if not fins:
        # Pas de cloture : toute la visite de la lane est en cours.
        return [v for v in visites if v.lane != lane]
    derniere = max(fins)
    return [v for v in visites
            if not (v.lane == lane and v.quand > derniere)]


def visite_armee(visites: list[Visite], lane: str | None,
                 armants: frozenset[str] | None = ARMANT) -> Visite | None:
    """La visite la plus recente qui arme le plafond pour `lane`, sinon None.

    `armants` : les marqueurs qui arment ; `None` = tous les marqueurs lus
    (le controle lit le fil entier, le tirage ne lit que `ARMANT`).
    """
    retenues = sans_visite_en_cours(visites, lane)
    if armants is not None:
        retenues = [v for v in retenues if (v.marque or "").upper() in armants]
    if not retenues:
        return None
    return max(retenues, key=lambda v: v.quand)


def plafond_arme(visites: list[Visite], lane: str | None, maintenant: datetime,
                 jours: int = PLAFOND_EPIC_J,
                 armants: frozenset[str] | None = ARMANT) -> tuple[Visite, float] | None:
    """`(visite, age_en_jours)` si le plafond est arme pour `lane`, sinon None.

    `maintenant` et `visite.quand` sont des `datetime` (cote tirage) : le
    controle calcule son age dans l'organe de son propre plafond.
    """
    visite = visite_armee(visites, lane, armants=armants)
    if visite is None:
        return None
    age = (maintenant - visite.quand).total_seconds() / 86400
    if age >= jours:
        return None
    return visite, round(age, 1)


def reprise(quand: datetime, jours: int = PLAFOND_EPIC_J) -> datetime:
    """L'instant ou le plafond se leve : la visite atteint `jours` d'age.

    `quand` doit etre un `datetime` (cote tirage).
    """
    return quand + timedelta(days=jours)


def motif(visites: list[Visite], filles: list[tuple[Any, str]], lane: str | None,
          maintenant: datetime, jours: int = PLAFOND_EPIC_J) -> str | None:
    """Le RAPPORT du plafond : la cause la plus recente, son age, la reprise.

    `filles` : les naissances d'une fille ouverte (`(date, libelle)`) -- une
    fille creee visite son parent (#22500 point 2). Elles n'ont pas de lane :
    la fille creee vaut pour celle qui l'a creee.

    Le rapport nomme la **date de reprise** : l'instant ou le plafond se
    leve, que la lane peut lire sans refaire le calcul.
    """
    arme = plafond_arme(visites, lane, maintenant, jours)
    candidates: list[tuple[Any, float, str]] = []
    if arme:
        visite, age = arme
        quoi = ("votre visite close" if visite.lane == lane
                else f"visite de {visite.lane}")
        candidates.append((visite.quand, age, quoi))
    for d, libelle in filles:
        age = (maintenant - d).total_seconds() / 86400
        if age < jours:
            candidates.append((d, round(age, 1), libelle))
    if not candidates:
        return None
    quand, age, quoi = max(candidates, key=lambda c: c[0])
    fin = reprise(quand, jours)
    return (f"plafond EPIC (#22500) : {quoi} il y a {age} j "
            f"(< {jours} j) -- reprise le {fin:%Y-%m-%dT%H:%M}Z")
