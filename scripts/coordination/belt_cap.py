#!/usr/bin/env python3
"""Le cap par lane cible dans la repartition du tapis (#21067).

``belt_queues.record`` valide la repartition decidee par le coordinateur et
portait deja deux refus : un grain ``delivered`` dans une file worker, un grain
deja porte par une PR ouverte d'une autre lane. Celui-ci n'en est PAS un : le
mandat user du 30/11 n'autorise que deux exclusions, par label, et un
desequilibre se corrige par une decision datee (revue du 07/12). Ce module
MESURE la charge et rend un AVERTISSEMENT, que ``record`` ecrit a cote de la
repartition sans jamais la refuser.

Rien n'est reecrit (organ-first) : la charge en vol vient de
``tapis_cap_livraisons.charge_en_vol``, la decision de
``pick_idle_grain.epic_lane_delivery_cause`` (deux cles, deux seuils : K = 2
sur l'item servi, K = 4 sur la famille). Ce module ne fait que les cabler sur
la repartition, avec quatre pieges mesures le 04/12 :

1. **L'item du cap est bati sur le NUMERO DE LA FILE**, jamais sur une entree
   du tirage : un grain hors tirage y donnerait ``number=None`` et la cle
   << item >> s'eteindrait en silence -- exactement dans le cas ou le cap doit
   mordre (un enchainement hors tapis).
2. **``labels`` n'est pas cosmetique** : ``is_consolidation`` en exempte les
   EPICs de consolidation, dont le travail est precisement de revenir souvent.
   Le tapis rapide ne porte pas de labels mais porte ``consolidation``
   (booleen) : il est traduit en label, sinon l'exemption serait aveugle sur
   cette source.
3. **Une seule passe reseau** : le fetteur est memoise sur ``(since, until)``.
   Appele par lane, il paierait un balayage pagine de sept jours par lane
   servie ; l'etape ``record`` est un geste du coordinateur, pas un balayage.
4. **L'etat de la mesure est DIT** dans la repartition : ``mesuree`` /
   ``partielle`` (PRs ouvertes illisibles, seules les mergees comptees) /
   ``non mesuree``. ``charge_en_vol`` est fail-OPEN ; sans cet etat, un cap
   inactif se lirait comme un cap respecte.
"""
from __future__ import annotations

import sys
from datetime import datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import pick_idle_grain as pig  # noqa: E402
import tapis_cap_livraisons as cap  # noqa: E402

ETAT_MESUREE = "mesuree"
ETAT_PARTIELLE = "partielle"
ETAT_NON_MESUREE = "non mesuree"


def item_du_belt(pick: dict | None, number: int) -> dict:
    """L'item que lit le cap, bati depuis la repartition (piege 1).

    ``pick`` est l'entree du tirage quand elle existe ; un grain hors tirage
    n'en a pas, et l'item garde quand meme son numero -- c'est ce qui rend le
    cap capable de mordre sur un enchainement hors tapis.
    """
    pick = pick or {}
    labels = list(pick.get("labels") or [])
    if pick.get("consolidation") and not _porte_consolidation(labels):
        labels = [*labels, {"name": pig.CONSOLIDATION_TAG}]
    return {"number": int(number), "parent": pick.get("parent"), "labels": labels}


def _porte_consolidation(labels: list) -> bool:
    for lab in labels:
        name = lab.get("name") if isinstance(lab, dict) else lab
        if isinstance(name, str) and name.strip().lower() == pig.CONSOLIDATION_TAG:
            return True
    return False


def fetteur_memoise(run_commande=None):
    """Le fetteur du cap, memoise sur ``(since, until)`` (piege 3).

    Le seul constructeur du contrat ``(since, until) -> list[dict]`` est
    ``tapis_cap_livraisons._fetteur_cap`` -- il n'est pas reimplemente ici.
    """
    base = cap._fetteur_cap(run_commande)  # noqa: SLF001 - constructeur du contrat
    cache: dict[tuple[str, str], list[dict]] = {}

    def fetteur(since: str, until: str) -> list[dict]:
        cle = (since, until)
        if cle not in cache:
            cache[cle] = base(since, until)
        return cache[cle]

    return fetteur


def charge_de_lane(lane: str, maintenant: datetime,
                   prs_ouvertes: list[dict] | None, run=None,
                   run_commande=None) -> tuple[dict[int, int] | None, str]:
    """``(charge, etat)`` d'une lane (pieges 3 et 4)."""
    fetteur = run if run is not None else fetteur_memoise(run_commande)
    charge = cap.charge_en_vol(lane, maintenant, prs_ouvertes, run=fetteur)
    if charge is None:
        return None, ETAT_NON_MESUREE
    # PRs ouvertes illisibles : seules les mergees sont comptees (piege 4).
    return charge, (ETAT_MESUREE if prs_ouvertes is not None else ETAT_PARTIELLE)


PORTEE_MESUREE = "PR ouvertes + livraisons fusionnees sur 7 j"
PORTEE_PARTIELLE = ("livraisons fusionnees sur 7 j seules "
                    "(PR ouvertes illisibles)")


def avertissement_cap(charge: dict[int, int] | None, lane: str, item: dict,
                      cap_item: int = cap.EPIC_LANE_DELIVERY_CAP_DEFAULT,
                      cap_famille: int = cap.EPIC_FAMILY_DELIVERY_CAP_DEFAULT,
                      etat: str | None = None) -> str | None:
    """Le motif de l'avertissement, ou ``None`` -- la decision reste a l'organe.

    Le motif de ``pick_idle_grain.epic_lane_delivery_cause`` est rendu tel quel
    (organ-first) ; la portee de la mesure est ajoutee ici, parce que « en vol »
    ne dit pas ce qui est compte (revue du 07/12) : ce sont les **PR ouvertes**
    de la lane plus ses **livraisons fusionnees** sur sept jours -- et les
    fusionnees seules quand les PR ouvertes n'ont pas pu etre lues. Il n'interdit
    rien : ``record`` l'ecrit sous ``avertissements_cap``.
    """
    if charge is None:
        return None
    motif = pig.epic_lane_delivery_cause(item, charge, cap_item, lane,
                                         family_cap=cap_famille)
    if not motif:
        return None
    portee = PORTEE_PARTIELLE if etat == ETAT_PARTIELLE else PORTEE_MESUREE
    return f"{motif} -- charge : {portee}"
