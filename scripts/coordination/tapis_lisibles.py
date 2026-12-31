#!/usr/bin/env python3
"""Ce que le FIL rend LISIBLE (#24461, tranche 2) : le dernier claim de chaque
lane, et les livraisons qu'un diff peut verifier.

Deux lectures, ecrites une seule fois :

1. **l'ouverture de chaque lane** -- son dernier `[CLAIMED]` /
   `[CLAIMED-AMEND]` : un amend remplace le perimetre precedent ;
2. **les livraisons lisibles par un diff** -- un `[DELIVERED]` qui designe une
   PR et declare un perimetre, et qu'aucune retractation posterieure
   (`[NOT-DELIVERED]`, `[INFO] candidate-delivered-revoked`) n'a desarmee.

`tapis_perimetre` lit la premiere, `tapis_diff` et `tapis_repartie` la seconde.

Aucune lecture n'est reecrite : la clause `paths:`, la PR designee et la
retractation sont celles de `check_lane_claim.py` et `delivery_grammar.py`.
"""
from __future__ import annotations

import sys
from datetime import datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
# #13737 tranche 4 : `delivery_grammar` est reloge dans ce repertoire.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lane_claim
import delivery_grammar
from coordination.tapis_hors_marqueur import perimetre_hors_marqueur
from coordination.tapis_marqueurs import _JAMAIS, _dt, FERME, OUVRE, evenements


def ligne(ev) -> str:
    """Le marqueur reconstruit, comme `perimetre` et `pr_designee` le lisent."""
    return f"[{ev.marque}] {ev.reste}"


def perimetre(marqueur: str) -> list[str]:
    """La clause `paths:` du marqueur -- le perimetre DECLARE de la livraison."""
    return check_lane_claim._extract_paths_clause(marqueur) or []


def pr_designee(marqueur: str) -> int | None:
    """La PR designee par le marqueur (`[DELIVERED] ... PR #N`)."""
    return check_lane_claim._extract_delivered_pr_ref(marqueur)


def ouverture_par_lane(evts) -> dict[str, object]:
    """Le dernier marqueur d'ouverture de chaque lane : un amend remplace le
    perimetre precedent, un retrait sans livraison le supprime."""
    par_lane: dict[str, object] = {}
    depuis: dict[str, set[str]] = {}
    for e in evts:
        if e.marque in OUVRE and e.lane:
            par_lane[e.lane], depuis[e.lane] = e, set()
        elif e.lane in depuis:
            depuis[e.lane].add(e.marque)
    # `DONE` dit le travail fait, pas retire ; apres livraison, rien ne l'efface.
    return {lane: e for lane, e in par_lane.items() if "DELIVERED" in depuis[lane]
            or not depuis[lane] & (FERME - {"DELIVERED", "DONE"})}


def lanes_sans_perimetre(evts) -> list[str]:
    """Les lanes dont le dernier marqueur d'ouverture ne declare aucune
    clause `paths:` -- leur claim porte l'issue entiere."""
    return sorted(lane for lane, e in ouverture_par_lane(evts).items()
                  if not perimetre(ligne(e)))


def revocation(comments: list[dict]) -> datetime:
    """L'instant de la derniere retractation du fil (jamais s'il n'y en a pas).

    Lu par les deux voies -- la voie unique et l'agregat
    (`coordination.tapis_repartie`) -- pour qu'une retractation desarme les
    livraisons qui la precedent de la meme facon a deux endroits.
    """
    instants = [_dt(c.get("created_at")) for c in comments
                if delivery_grammar.DELIVERED_MARKER_REVOKED_RE.search(
                    delivery_grammar.strip_code(c.get("body") or ""))]
    return max((d for d in instants if d), default=_JAMAIS)


def verifiables(evts, borne) -> list:
    """Les livraisons LISIBLES par un diff : elles designent une PR, declarent
    un perimetre -- celui de la ligne du marqueur ou, a defaut, celui nomme
    HORS de cette ligne (#12072) -- et aucune retractation ne les a desarmees."""
    return [e for e in evts
            if e.marque == "DELIVERED" and e.quand > borne
            and pr_designee(ligne(e)) and (perimetre(ligne(e)) or perimetre_hors_marqueur(e))]


def derniere(comments: list[dict]):
    """La derniere livraison verifiable du fil, ou None.

    Un `[DELIVERED]` qui ne designe pas une PR ou ne declare pas de perimetre
    est saute : il ne dit rien qu'un diff puisse verifier, et il ne retracte
    rien -- la retractation a son propre marqueur (`revocation`).
    """
    livres = verifiables(evenements(comments), revocation(comments))
    return livres[-1] if livres else None
