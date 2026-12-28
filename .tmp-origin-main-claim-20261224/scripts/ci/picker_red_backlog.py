#!/usr/bin/env python3
"""La couche de DECISION du backlog rouge de la file de reparation (#26364, T7).

`scripts/pick_idle_grain.py` (l'organe) parle a GitHub, a l'horloge, au
disque et au journal. Sa fonction `red_backlog` melangeait deux choses :
ce qui MESURE (le listing des PRs ouvertes, les etats GraphQL, les points
de review non leves, les annotations de check-run, le fil des PRs, l'heure)
et ce qui DECIDE (quelles PRs bloquent la lane, sous quel motif, et quel
refus la lane essuie).

Ce module est la moitie qui DECIDE. Il ne parle a PERSONNE : ni reseau, ni
disque, ni horloge, ni journal -- un test le verifie sur son ARBRE
SYNTAXTIQUE (`scripts/tests/test_picker_red_backlog.py`). Il recoit les
OBSERVATIONS -- les faits mesures par l'organe -- et rend la DECISION : la
file de reparation, son classement, ses declencheurs et le rendu final.

Ce qui est decide ici
---------------------
* les CAUSES d'une PR rouge, dans l'ordre ou la lane les lit : la reserve
  de review non levee passe EN TETE (c'est la seule qu'un
  `gh pr update-branch` ne levera jamais), et la file saturee se ferme
  apres les causes de fond ;
* le TRI des rouges (les plus vieilles d'abord) ;
* le CLASSEMENT par QUI PEUT AGIR (#25522) : seule la classe `lane` arme la
  file de reparation, les trois autres sont RENDUES sans bloquer le tapis ;
* les DECLENCHEURS de refus : `nits`, `file_saturation`, `aged`,
  `count`, `saturation` -- dans cet ordre, qui est celui du mandat du
  2026-08-24 ;
* le RENDU : la file, la liste « en attente d'autrui », les etats de base
  (heritee, rejeu, non tranchee, non resolue), le compte WIP, et le contrat
  du payload -- y compris sa forme « indisponible ».

Le VOCABULAIRE (les classes, les declencheurs, les marqueurs de cause) vit
ICI : l'organe l'importe et le re-expose sous ses noms historiques. Une
seule definition, jamais deux.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code
de sortie a la ligne de commande et ne parle a PERSONNE. `red_backlog`
reste le seul point d'entree, et le seul a parler au reseau, a l'horloge, au
disque et au journal.

Le contrat est inchange : memes sorties, memes codes de sortie, memes
messages, au caractere pres.
"""
from __future__ import annotations

# --- le vocabulaire du classement par QUI PEUT AGIR (#25522) ----------------
#
# Quatre classes, une seule arme la file de reparation :
#
#   * `lane`         -- la lane peut reparer : vrai rouge (FAILURE / ERROR /
#                        ACTION_REQUIRED), conflit, reserve sans reponse ;
#   * `coordinateur` -- le seul blocage restant est une levee, une re-review ou
#                        un merge de `myia-ai-01` ;
#   * `gel`          -- la PR porte un `[FROZEN]` d'une lane habilitee ;
#   * `infra`        -- jambe CANCELLED, constituant COUPE, rouge vert sur
#                        `main`, file saturee : le geste est un rejeu.
#
# Seule la classe `lane` arme `nits`, `aged`, `count` et la file de
# reparation. Les trois autres sont RENDUES (texte + JSON) dans une liste
# « en attente d'autrui » : elles sont dites, elles ne bloquent pas.

#: La seule classe qui arme la file de reparation et les declencheurs.
RED_CLASS_LANE = "lane"

#: Les trois classes qui n'attendent PAS la lane.
RED_CLASS_COORDINATEUR = "coordinateur"
RED_CLASS_GEL = "gel"
RED_CLASS_INFRA = "infra"

#: Les trois classes qui n'attendent PAS la lane : elles sont rendues, pas
#: opposees. L'ordre est celui de l'affichage.
RED_CLASSES_OTHERS = (RED_CLASS_COORDINATEUR, RED_CLASS_GEL, RED_CLASS_INFRA)

# --- les declencheurs de refus ----------------------------------------------

#: Une reserve de review non levee, quel que soit l'age et le nombre.
TRIGGER_NITS = "nits"

#: Une PR dont le rollup est TOUT en attente depuis plus de `threshold_hours`
#: (le pseudo-rouge produit par `blocking_causes`).
TRIGGER_FILE_SATURATION = "file_saturation"

#: Au moins une rouge ouverte depuis plus de `threshold_hours`.
TRIGGER_AGED = "aged"

#: Au moins `count_threshold` rouges simultanees, quel que soit leur age.
TRIGGER_COUNT = "count"

#: Au moins une PR file-saturee (`file_saturation_cause`).
TRIGGER_SATURATION = "saturation"

#: Le marqueur de la cause « pseudo-rouge de file » produite par
#: `blocking_causes`.
#:
#: ATTENTION : les DEUX orthographes coexistent, et elles ne designent pas la
#: meme chose. `blocking_causes` ecrit `file_saturation : ...` (le rollup
#: entier en attente) ; `file_saturation_cause` ecrit `file-saturation : ...`
#: (la PR file-saturee, datee par ses checks). Le declencheur
#: `file_saturation` cherche le PREMIER marqueur, le declencheur `saturation`
#: le SECOND : confondre les deux changerait le refus.
CAUSE_MARKER_FILE_SATURATION = "file_saturation"

#: Le marqueur de la cause « PR file-saturee » produite par
#: `file_saturation_cause` (tiret, et non tiret bas).
CAUSE_MARKER_FILE_SATURATION_HYPHEN = "file-saturation"


def resolve_saturation_hours(saturation_hours: float | None,
                             threshold_hours: float) -> float:
    """Le seuil de saturation : `--saturation-hours`, ou celui de l'age.

    Pas de parametre a retenir de plus : le seuil de saturation vaut celui
    de l'age par defaut (#12830).
    """
    return saturation_hours if saturation_hours is not None else threshold_hours


def unavailable_backlog(error_type: str, *, saturation_hours: float,
                        wip_cap: int) -> dict:
    """Le payload du garde INDISPONIBLE : la mesure a echoue.

    Meme contrat de rendu quand la mesure est indisponible : une liste
    vide, jamais une cle absente (#25522). Un garde qui ne peut pas mesurer
    ne bloque pas -- mais il le DIT.
    """
    return {"unavailable": error_type, "red": [],
            "triggers": [], "unattributed_blocked": [],
            "red_classes": {}, "waiting_others": [],
            "red_count": 0, "red_all_count": 0,
            "nits_unavailable": None, "base_inherited": [],
            "infra_rerun": [], "base_undecided": [],
            "base_unresolved": [], "dwell_waiting": [],
            "saturation_hours": saturation_hours,
            # Q41 : le volet WIP partage la panne du garde rouge -- un
            # garde qui ne peut pas mesurer ne bloque pas (meme principe
            # que le rouge ci-dessus), mais le compte rendu le DIT.
            "wip_prs": [], "wip_count": None, "wip_cap": wip_cap,
            "wip_triggered": False}


def red_causes(base_causes: list[str], nits: dict | None,
               sat_cause: str | None) -> list[str]:
    """Les causes d'une PR rouge, dans l'ordre ou la lane les lit.

    `base_causes` est ce que l'organe a mesure (les causes de fond) ;
    `sat_cause` est la cause de file saturee, eventuelle ; `nits` est le
    detail des reserves de review non levees, eventuel.

    La reserve non levee passe EN TETE : c'est la seule cause qu'un
    `gh pr update-branch` ne levera jamais, et le mandat du 2026-08-24
    veut que la lane la traite en premier. Le detail des voix (qui tient la
    reserve, quel dernier verdict) vient juste apres, sur sa propre ligne.

    La cause de file saturee se ferme APRES les causes de fond : un rouge
    substance prime sur la file (la lane reparera la substance, la file
    draine naturellement).
    """
    causes = list(base_causes)
    nits_info = nits or {}
    n_nits = nits_info.get("count", 0)
    if n_nits:
        # Un point de review non leve est une cause A PART ENTIERE : la PR
        # peut etre verte et sans conflit et rester non mergeable (B.0).
        causes.insert(0, f"{n_nits} point(s) de review non leve(s) -> repondre, "
                         f"corriger en citant le commit, ou ouvrir une issue de suivi nommee")
        # #16926 : QUI tient la reserve et sous quelle voix, sans rejouer
        # check_unaddressed_nits a la main -- verdict latest-wins via
        # l'organe pool_review_verdicts (prefixe de corps, pas
        # reviewDecision).
        detail_bits = []
        if nits_info.get("authors"):
            detail_bits.append("reserve(s) de : " + ", ".join(nits_info["authors"]))
        if nits_info.get("verdict"):
            surface = nits_info.get("verdict_surface") or "surface inconnue"
            detail_bits.append(f"dernier verdict : {nits_info['verdict']} ({surface})")
        if detail_bits:
            causes.insert(1, " -- ".join(detail_bits))
    if sat_cause:
        causes.append(sat_cause)
    return causes


def sort_red_entries(entries: list[dict]) -> list[dict]:
    """Les rouges, les plus anciennes d'abord.

    L'ordre est celui du tri, et il se voit dans le JSON : le classement
    par QUI PEUT AGIR est indexe par numero de PR dans l'ordre de cette
    liste, et la liste « en attente d'autrui » suit le meme ordre.
    """
    return sorted(entries, key=lambda r: -r["age_hours"])


def aged_entries(red: list[dict], threshold_hours: float) -> list[dict]:
    """Les rouges de la lane ouvertes depuis plus de `threshold_hours`.

    La queue longue, celle qui pourrit : c'est elle que le declencheur
    `aged` arme.
    """
    return [r for r in red if r["age_hours"] >= threshold_hours]


def triggers_for(red: list[dict], nits_by_pr: dict[int, dict],
                 threshold_hours: float, count_threshold: int) -> list[str]:
    """Les declencheurs de refus, dans l'ordre ou la lane les lit.

    `red` est la file de la CLASSE `lane` : les rouges des autres classes
    ne bloquent pas le tapis, ils sont rendus.

    L'ordre est celui du mandat du 2026-08-24 : `nits` d'abord (les
    reserves a traiter), puis la file saturee (l'attribution directe d'un
    narrow de file CI, #12830), puis `aged` (la queue qui pourrit), puis
    `count` (le tas que le seul critere d'age ne voyait pas).
    """
    triggers = []
    # `.get("count")` et non le dict brut : depuis #16926 la valeur est un
    # dict, TOUJOURS truthy -- `{"count": 0}` (evaluee claire) aurait sinon
    # declenche le trigger nits sur une ardoise propre.
    if any((nits_by_pr.get(r["number"]) or {}).get("count") for r in red):
        # D'abord dans la liste : c'est l'ordre dans lequel le mandat du
        # 2026-08-24 veut que la lane les traite.
        triggers.append(TRIGGER_NITS)
    # `file_saturation` precede `aged` : une PR file-saturee est
    # l'attribution directe d'un narrow de file CI (cf issue #12830), et la
    # lane doit distinguer ce cas des rouges substance. Le critere dans
    # `blocking_causes` exige que rien d'autre ne soit deja en cause -- si
    # la PR a un FAIL substance ET est en file-saturation, elle reste
    # categorisee rouge substance (cause FAIL gagne).
    file_saturated = [r for r in red
                      if any(CAUSE_MARKER_FILE_SATURATION in c for c in r["causes"])
                      and r["age_hours"] >= threshold_hours]
    if file_saturated:
        triggers.append(TRIGGER_FILE_SATURATION)
    if aged_entries(red, threshold_hours):
        triggers.append(TRIGGER_AGED)
    if len(red) >= count_threshold:
        triggers.append(TRIGGER_COUNT)
    # Declencheur `saturation`, distinct de count/aged/nits pour qu'une PR
    # file-saturated isolee (pas de rouge substance, pas de point review)
    # puisse declencher le refus quand meme.
    if any(CAUSE_MARKER_FILE_SATURATION_HYPHEN in c for r in red
           for c in r["causes"]):
        triggers.append(TRIGGER_SATURATION)
    return triggers


def decide_red_backlog(
        *,
        lane: str,
        threshold_hours: float,
        count_threshold: int,
        saturation_hours: float,
        wip_cap: int,
        red_entries: list[dict],
        red_classes: dict[int, dict],
        nits_by_pr: dict[int, dict],
        nits_unavailable: str | None,
        dwell_waiting: list[dict],
        lane_by: dict[int, str | None],
        inherited: dict[str, list[int]],
        infra_rerun: dict[str, list[int]],
        base_undecided: dict[str, list[int]],
        unresolved_aggregates: list[tuple[str, int]],
        unattributed: list[dict],
        wip_prs: list[dict],
        ) -> dict:
    """La DECISION : la file de reparation de la lane, et son rendu.

    Les entrees sont les OBSERVATIONS mesurees par l'organe :

    - `red_entries` : les rouges de la lane, chacune avec ses causes et son
      age ;
    - `red_classes` : le classement par QUI PEUT AGIR (#25522) ;
    - `nits_by_pr` / `nits_unavailable` : les reserves de review ;
    - `dwell_waiting` : les agregateurs tranches par DWELL ou INCONCLUSIVE ;
    - `inherited` / `infra_rerun` / `base_undecided` /
      `unresolved_aggregates` : les etats de base (#13545, #17154) ;
    - `unattributed` : les PRs bloquees dont le tag de lane est illisible ;
    - `wip_prs` : la file WIP de la lane (Q41).

    Le rendu est le payload de `red_backlog` : memes cles, meme ordre de
    cles, memes valeurs.
    """
    red_all = sort_red_entries(red_entries)
    # #25522 : classement par QUI PEUT AGIR. Seule la classe `lane` arme la
    # file de reparation (`nits`, `aged`, `count`) ; les trois autres
    # classes sont RENDUES -- elles sont dites, elles ne bloquent pas le tapis.
    red = [r for r in red_all
           if red_classes.get(r["number"], {}).get("class") == RED_CLASS_LANE]
    waiting_others = [
        {"number": r["number"], "title": r["title"],
         "age_hours": r["age_hours"],
         "class": red_classes[r["number"]]["class"],
         "reason": red_classes[r["number"]]["reason"],
         "causes": r["causes"]}
        for r in red_all
        if red_classes.get(r["number"], {}).get("class") != RED_CLASS_LANE]

    # #15910 : un agregateur tranche par DWELL n'est PAS « non resolu ». Sans
    # ce retrait, `impute_base_reds` (qui a lu l'annotation AVANT la boucle)
    # le classe dans `base_unresolved` et la sortie annonce « organe non
    # lisible -- pas pu trancher » sur le rouge dont on vient d'etablir qu'il
    # n'y a rien a reparer : deux lignes qui se contredisent, et la lane
    # repart chercher.
    # Portee volontairement limitee aux PRs de la lane : lire le DWELL d'une
    # PR etrangere couterait jusqu'a 16 lectures d'annotation sur
    # l'echantillon de corroboration, pour une surface qui ne decide rien
    # pour cette lane.
    resolved_dwell = {(item["check"], item["number"]) for item in dwell_waiting}
    unresolved = list(unresolved_aggregates)
    if resolved_dwell:
        unresolved = [pair for pair in unresolved if pair not in resolved_dwell]
    unresolved_by_name: dict[str, set[int]] = {}
    for name, number in unresolved:
        unresolved_by_name.setdefault(name, set()).add(number)

    triggers = triggers_for(red, nits_by_pr, threshold_hours, count_threshold)
    aged = aged_entries(red, threshold_hours)

    # Q41 : volet WIP -- meme payload que le garde rouge (pas de seconde
    # requete), brouillons compris, oldest first. Les causes bloquantes deja
    # calculees par le garde rouge sont reportees sur les entrees concernees :
    # la file WIP dit POURQUOI chaque PR attend quand la cause est connue,
    # sans payer un etat GraphQL supplementaire pour les PRs vertes.
    causes_by_number = {r["number"]: r["causes"] for r in red_all}
    for entry in wip_prs:
        entry["causes"] = causes_by_number.get(entry["number"], [])

    return {"red": red, "aged": aged, "triggers": triggers,
            # #25522 : le classement complet (les quatre classes) et la liste
            # « en attente d'autrui ». Les deux sont rendus dans le JSON
            # (`red_backlog`) et la liste est imprimee dans la sortie texte.
            "red_classes": {str(n): v for n, v in red_classes.items()},
            "waiting_others": waiting_others,
            "red_count": len(red),
            "red_all_count": len(red_all),
            "red_hours": threshold_hours, "red_count_threshold": count_threshold,
            "saturation_hours": saturation_hours,
            "unattributed_blocked": unattributed,
            "base_inherited": [{"check": name, "corroborated_by": nums}
                               for name, nums in sorted(inherited.items())],
            # #17154 : meme corroboration, mais le check est VERT sur `main` --
            # instabilite d'execution, geste = rejeu. Classe distincte de
            # `base_inherited` : la lane PEUT la lever (cf infra_rerun_cause).
            "infra_rerun": [{"check": name, "corroborated_by": nums}
                            for name, nums in sorted(infra_rerun.items())],
            # #17154 : corrobore, mais ABSENT du rollup de `main` -- on n'a pas
            # tranche (un agregateur PR-only n'y figure jamais). Impute a la
            # base par defaut, et DIT, pour que l'absence de mesure ne se lise
            # pas comme un acquittement (#14567).
            "base_undecided": [{"check": name, "corroborated_by": nums}
                               for name, nums in sorted(base_undecided.items())],
            # #14567 : quand un agregateur n'a pas pu etre tranche, le dire --
            # sinon l'absence d'imputation se lirait comme un acquittement.
            #
            # Revue `myia-po-2023` (30/10) : la sortie ne distinguait pas les
            # PRs **de la lane** des PRs **etrangeres** dans le meme
            # agregateur, et annoncait pour les deux « le rouge RESTE a la
            # lane ». La phrase ne vaut que pour les premieres : une lane qui
            # lisait six numeros etrangers (chacun avec le tag d'une autre
            # lane) est alle chercher un defaut d'attribution inexistant.
            # La decoupe est faite ici, ou le tag de lane de chaque PR est
            # connu (`lane_by`), pas au moment de l'affichage.
            "base_unresolved": [{"check": name, "prs": sorted(nums),
                                 "prs_lane": sorted(n for n in nums
                                                   if lane_by.get(n) == lane),
                                 "prs_foreign": sorted(n for n in nums
                                                      if lane_by.get(n) != lane)}
                                for name, nums in sorted(unresolved_by_name.items())],
            # #15910 : les agregateurs rouges par DWELL. Ni un defaut a
            # reparer, ni un rouge impute a la base : un minuteur qu'aucune
            # lane ne peut avancer en poussant (pousser le remet a zero).
            # #26564 : meme categorie pour l'INCONCLUSIVE (`kind` distingue).
            "dwell_waiting": dwell_waiting,
            "nits_unavailable": nits_unavailable,
            # Q41 : plafond de WIP. wip_triggered porte le verdict (compte >=
            # plafond, plafond 0 = desactive) ; le refus lui-meme reste a
            # main(), qui connait --ignore-wip.
            "wip_prs": wip_prs, "wip_count": len(wip_prs),
            "wip_cap": wip_cap,
            "wip_triggered": wip_cap > 0 and len(wip_prs) >= wip_cap}
