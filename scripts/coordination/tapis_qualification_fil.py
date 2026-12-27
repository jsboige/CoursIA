#!/usr/bin/env python3
"""La qualification d un grain PRIS EN CHARGE, cote CONSOMMATEUR.

Le consommateur (le claim) possede deja le FIL COMPLET de l issue : la
qualification se decide dessus, sans appel reseau, avec le MEME organe
que le tirage (`tapis_rapide.etats`). Ce module porte ce pas ;
l appelant (`scripts/check_lane_claim.py`) n en garde qu un shim.

Extrait de `scripts/check_lane_claim.py` (#27242) : le cliquet de taille des
scripts exige que le gros du bloc sorte du script de 8500 lignes.
"""
from __future__ import annotations

from datetime import UTC, datetime

#: Les regles de la qualification **decidables sur l'issue seule** (corps,
#: labels, fil complet) : le consommateur les rejoue avant tout claim. Les
#: regles qui dependent du POOL (MERGEE, COUVERTE, PLAFOND) restent au
#: tirage et a la qualification (`scripts/coordination/tapis_prise_en_charge.py`,
#: qui lit les citations de merge et les PRs ouvertes) ; RECLAMEE et LIVREE
#: sont deja decidees ici, en plus fin (override, scopes disjoints, etat de
#: la PR qui porte le DELIVERED -- mesuré : 14 tests de la grammaire
#: DELIVERED s'appuient sur ce comportement).
#:
#: PAUSE depend elle aussi d'une autre cible (l'issue ou la PR que cite
#: `attend: #N`) : son etat se lit dans le cache frais du tirage, ou il est
#: INCONNU -- et l'inconnu n'est pas une levee (#30613).
CODES_QUALIFICATION = ("HORSFLOTTE", "LABEL", "GEL", "PAUSE")

#: La fin du motif quand la porte n'a pas pu mesurer l'etat de la cible.
INCONNU = (" ; etat de la cible inconnu a cette porte (aucune lecture fraiche "
           "du tirage) : la pause tient jusqu'a un marqueur posterieur ; son "
           "etat se mesure au tirage suivant (#30613)")


def _cibles_ouvertes(cites: set[int], connus: set[int] | None) -> list[dict]:
    """Les cibles d'une pause que la lecture doit voir comme OUVERTES (#30613).

    Une pause se leve quand sa cible est fermee. Cette porte lit l'issue
    seule : sans les numeros encore ouverts, toute cible paraissait fermee,
    et une pause sur une PR ouverte etait toujours jugee levee. Les cibles
    sont rendues a l'organe sous forme de numeros nus -- ni titre ni corps :
    elles ne citent rien, donc ne decident ni MERGEE ni COUVERTE.

    `connus` : les numeros encore ouverts d'une lecture fraiche du tirage.
    Une cible qui n'y figure pas est fermee : la pause est levee. `None` :
    la porte ne sait pas -- et ce qu'elle ne sait pas n'est pas une levee
    (fail-CLOSED) ; l'organe garde sa portee, une pause numerotee ne retient
    que la lane qui l'a posee.
    """
    if connus is not None:
        cites &= connus
    return [{"number": n} for n in sorted(cites)]


def qualification_grain(payload: dict, my_lane: str,
                         now: datetime | None = None) -> tuple[str, str] | None:
    """La qualification du grain, cote CONSOMMATEUR : le code d'ecart decide
    sur le FIL COMPLET deja lu, ou None.

    La qualification ne lit plus les CHEMINS (#28899) : la seule regle qui
    les consultait -- la remise de main -- est retiree le 30/11 (#27726).
    Une remise de main SANS condition ne refuse plus rien ; une remise qui
    porte `attend:` est une PAUSE, decidee sur le fil.

    Le **meme organe** que le tirage (`tapis_rapide.etats`) : la voie legere
    ne redecide pas, elle alimente la meme decision -- et le consommateur non
    plus. Aucun appel reseau : la lecture du fil complet a deja ete faite
    (`gh issue view --json comments` ou REST pagine), la decision se prend
    dessus.

    **L'etat des cibles d'une pause** (#30613) se lit dans la lecture fraiche
    que le tirage vient de faire sur cette machine (`gh_prs_cache`) : un
    fichier local, jamais le reseau. Sans elle, la pause tient et le motif
    le dit.

    C'est ce qui rend la qualification **incontournable** avant l'action : un
    grain ecarte par la qualification ne peut etre ni reclame ni edite.
    """
    # import tardif : pas de cycle
    from coordination import gh_bulk, gh_prs_cache, tapis_attente, tapis_rapide
    from coordination.tapis_marqueurs import evenements
    from coordination.tapis_visites import evenements_info
    numero = payload.get("number")
    if numero is None:
        return None
    commentaires = [{"created_at": c.get("createdAt") or "",
                     "author": (c.get("author") or {}).get("login") or "",
                     "body": c.get("body") or ""}
                    for c in (payload.get("comments") or [])]
    labels = [(lb.get("name") or "") if isinstance(lb, dict) else str(lb)
              for lb in (payload.get("labels") or [])]
    moment = now or datetime.now(UTC)
    it = {"number": int(numero), "title": payload.get("title") or "",
          "body": payload.get("body") or "",
          "created_at": payload.get("createdAt") or "",
          "labels": labels, "comments_total": len(commentaires),
          "comments": commentaires}
    evts = sorted(evenements(commentaires) + evenements_info(commentaires),
                  key=lambda e: e.quand)
    cites = set(tapis_attente.cibles(evts)) - {int(numero)}
    # La lecture du cache ne se paie que pour une pause numerotee.
    connus = gh_prs_cache.ouverts_du_cache() if cites else None
    lec = gh_bulk.Lecture(
        issues=[it], prs=_cibles_ouvertes(cites, connus),
        citations={}, lu_a=moment.isoformat(), secondes=0.0, appels=0)
    etats = tapis_rapide.etats(lec, my_lane, moment, 45)
    e = etats[0] if etats else None
    if e is None or not e.ecart or e.ecart not in CODES_QUALIFICATION:
        return None
    motif = e.motif
    if e.ecart == "PAUSE" and cites and connus is None:
        motif += INCONNU
    return e.ecart, motif
