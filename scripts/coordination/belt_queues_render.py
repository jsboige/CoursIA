#!/usr/bin/env python3
"""La couche de RENDU du tableau des files (T7 de #26364) -- module pur.

`belt_queues.py` tire, mesure et écrit ; ce module ne fait que METTRE EN
FORME. Il est PUR : ni réseau, ni disque, ni horloge, ni git, ni journal. Il
reçoit des données déjà lues et rend du texte.

Ce qui sort d'ici :

* le TEXTE du tableau (`render_board`) et sa forme JSON (`render_board_json`) ;
* les LIBELLÉS que l'organe dit à l'opérateur : les refus de la répartition,
  les avertissements de cap, les incidents de lecture.

Ce qui reste dans l'organe : la LECTURE des files (le tirage, les issues,
les PRs ouvertes), la MESURE (les assiettes, l'adhérence, l'équité),
l'ÉCRITURE (le fichier de répartition) et les EFFETS (les `print`).

Le module est chargé comme ses frères, depuis `scripts/coordination/` -- le
répertoire est déjà sur la `sys.path`, posé par l'organe et par les tests.

La frontière est un contrat, pas une intention : elle est vérifiée sur
l'ARBRE SYNTAXTIQUE de ce fichier par
`scripts/tests/test_belt_queues_render.py` -- aucun import d'I/O, de réseau
ou d'horloge, aucun appel d'I/O, aucun import de l'organe. L'équivalence
avec l'organe d'AVANT est prouvée hors dépôt par le harnais
`/workspace/eq_t7_75/harnais.py` (comparaison au caractère près du texte
rendu).
"""
from __future__ import annotations

import json

import belt_cap as bc


def render_board(b: dict) -> str:
    """Le tableau des files, en texte.

    Le tableau est déjà MESURÉ par l'organe (les familles, les assiettes,
    l'adhérence, l'équité du pool, le parcage origami, les lectures
    impossibles) : ce module ne fait que le METTRE EN FORME. Il ne lit
    rien, il ne mesure rien, il ne trie que ce qu'on lui donne -- et il
    rend le même texte pour la même donnée, à la ligne près.

    Le rendu est stable par construction : les libellés, les compteurs et
    les ordres sont ceux de l'organe d'AVANT, au caractère près.
    """
    lines = [f"{b['drawn']} issues tirees ; repartition precedente : {b['previous_at'] or 'aucune'}", "",
             "# Familles (ordre du tapis ; jours depuis la derniere visite)"]
    for g in b["families"]:
        lines.append(f"\n## {g['family']} ({len(g['items'])})")
        for it in g["items"]:
            needs = f" [{', '.join(it['needs'])}]" if it["needs"] else ""
            age = "" if it.get("since_visit") is None else f"{it['since_visit']} j"
            lines.append(f"  #{it['number']} {age}{needs} {it.get('title') or ''}")
    lines += ["", "# Lanes"]
    for lane, info in b["lanes"].items():
        rest = [it["number"] for it in info["remaining"]]
        served = info["assigned"] - len(rest)
        rec = info["recette"] or {}
        rec_txt = f" | recette {rec.get('verdict')}" + (f" #{rec['issue']}" if rec.get("verdict") == "DUE" else "")
        split = ""
        if info.get("reservations"):
            split = f" ({info.get('claims', 0)} claims + {info['reservations']} reservations)"
        lines.append(f"  {lane} : {served}/{info['assigned']} rendues, assiette {rest}{split}{rec_txt if rec else ''}")
        # #25082 point D -- l'adherence au tapis, dans la meme ligne : le
        # coordinateur voit la file ET ce que la lane a reellement travaille.
        adh = info.get("adherence") or {}
        if adh and adh.get("total"):
            pct = adh.get("adherence")
            pct_txt = "n/a" if pct is None else f"{round(pct * 100)} %"
            if adh.get("self_drawn") is None:
                # Journal de tirage local : pour une lane d'une autre
                # machine, la part tapis de ses PRs hors file n'est pas
                # mesurable ici. Rendu n/m avec la reserve nommee -- jamais
                # un zero nu qui se lirait « la lane n'a rien fait du
                # tapis » (#25082, revue du 07/11).
                tapis_txt = (f"tapis 0/{adh.get('non_mesure', 0)} "
                             f"(journal local)")
            else:
                tapis_txt = f"tapis {adh.get('self_drawn', 0)}"
            lines.append(
                f"      adherence : file {adh.get('assigned', 0)} / "
                f"{tapis_txt} / "
                f"hors {adh.get('off_belt', 0)} "
                f"(= {pct_txt} sur {adh.get('total')} PR(s))")
        elif adh and not adh.get("measured"):
            lines.append("      adherence : NON MESUREE")
        # #21067 (revue du 07/12) -- le cap est une LIGNE D'AVERTISSEMENT : le
        # coordinateur voit la charge de la lane et decide d'une decision datee
        # s'il y a desequilibre. Rien n'est filtre, rien n'est refuse.
        cap_info = info.get("cap") or {}
        if cap_info:
            n = cap_info.get("charge")
            if cap_info.get("etat") == "mesuree" and n is not None:
                cap_txt = f"{n} ({bc.PORTEE_MESUREE})"
            elif cap_info.get("etat") == "partielle":
                cap_txt = f"{n} ({bc.PORTEE_PARTIELLE})"
            else:
                cap_txt = "NON MESUREE"
            lines.append(f"      cap : {cap_txt} -- avertissement, jamais un refus")
    # L'equite du pool : les issues jamais servies d'abord (19/11).
    equite = b.get("equite_pool") or {}
    if equite.get("mesure") == "visites":
        jamais, servies = equite.get("jamais") or [], equite.get("servies") or []
        lines += ["", "# Equite du pool -- les jamais servies d'abord"]
        lines.append(f"  {len(jamais)} issue(s) jamais servie(s) sur {equite.get('total', 0)}")
        if servies:
            tete = ", ".join(f"#{i['number']} ({i['visites']}x)"
                              for i in servies[:8])
            lines.append(f"  deja servies : {tete}"
                         + (" ..." if len(servies) > 8 else ""))
    elif equite:
        lines += ["", "# Equite du pool -- NON MESUREE"]
    # #24373 : ce qui attend le geste du coordinateur (depliage d'un pli).
    parked = b.get("origami_parked") or []
    origami = b.get("origami_parking") or {}
    lines += ["", "# Origami en attente de depliage"]
    if not origami.get("measured"):
        lines.append(f"  (non mesure : {origami.get('reason') or 'inconnu'})")
    elif not parked:
        lines.append("  (aucun)")
    else:
        for item in parked:
            next_pli = f" -- pli {item['next_pli']}" if item.get("next_pli") else ""
            lines.append(f"  #{item['number']}{next_pli} {item.get('title') or ''}")
    unreadable = b.get("unreadable") or []
    if unreadable:
        lines += ["", "# Lectures impossibles (la mesure a echoue pour ces la)"]
        for inc in unreadable:
            what = f"#{inc['number']}" if inc.get("number") else "tour de recette"
            lines.append(f"  {inc['lane']} : {what} — {inc['error']}")
    return "\n".join(lines)


def render_board_json(b: dict) -> str:
    """Le tableau des files, en JSON : la forme que le CLI imprime avec `--json`.

    Le séparateur et l'indentation sont ceux de l'organe d'AVANT : le JSON
    reste identique au caractère près.
    """
    return json.dumps(b, ensure_ascii=False, indent=1)


def refus_attribuee_deux_fois(n: int, premiere: str, seconde: str) -> str:
    """Le refus d'un grain attribue a deux lanes.

    Les deux lanes sont nommées dans l'ordre de leur rencontre : le refus
    dit QUI a pris le grain AVANT qui.
    """
    return f"#{n} attribuee deux fois ({premiere} et {seconde})"


def refus_grain_delivered(n: int, lane: str, urnes) -> str:
    """Le refus d'un grain `delivered` dans la file d'une lane worker.

    Les urnes de clôture sont TRIÉES : l'ordre des noms ne doit pas dépendre
    de l'ordre d'un ensemble.
    """
    return (f"#{n} est un grain `delivered` (label `candidate-delivered`) : "
            f"l'urne de cloture n'appartient pas a la lane worker {lane} "
            f"({', '.join(sorted(urnes))})")


def msg_refus(exc: BaseException) -> str:
    """Le refus d'une répartition : le motif est celui de l'organe."""
    return f"REFUS: {exc}"


def msg_repartition_enregistree(chemin, nb_issues: int) -> str:
    """La confirmation d'une répartition enregistrée."""
    return f"repartition enregistree : {chemin} ({nb_issues} issues)"


def msg_avertissement_cap(lane: str, numero: int, motif: str) -> str:
    """L'avertissement de cap : il n'a jamais refusé une répartition."""
    return f"AVERTISSEMENT cap : {lane} #{numero} -- {motif}"


def msg_reservation_expiree(lane: str, numero: int, cycles: int) -> str:
    """La reservation expiree : dite a l'ecran au record qui l'expire."""
    return (f"RESERVATION EXPIREE : {lane} #{numero} "
            f"({cycles} cycles sans PR) -- le grain revient au tapis")


def msg_avertissement_flux(lane: str, numero: int, motif: str) -> str:
    """L'avertissement de flux : un grain hors du tirage sans flux déclaré.

    Il n'a jamais refusé une répartition non plus (mandat du 30/11 : deux
    refus seulement dans le tirage) ; la file profonde est annotée.
    """
    return f"AVERTISSEMENT flux : {lane} #{numero} -- {motif}"


def msg_flux_non_mesure(cause: str) -> str:
    """L'absence de mesure du flux d'un grain hors du tirage : dite, nommée."""
    return f"(flux NON MESURE : lecture du fil impossible -- {cause})"


def msg_prs_non_mesurees(cause: str) -> str:
    """L'absence de mesure des PRs ouvertes : elle est dite, elle est nommée."""
    return f"(PRs ouvertes NON MESUREES : lecture impossible -- {cause})"


def msg_adherence_non_mesuree(cause: str) -> str:
    """L'absence de mesure de l'adhérence au tapis."""
    return (f"(adherence NON MESUREE : lecture des PRs ouvertes "
            f"impossible -- {cause})")


def msg_injoignable(nom_exception: str, cause: str) -> str:
    """L'organe n'a pas pu lire le monde : il le dit sans prétendre mesurer."""
    return f"UNKNOWN: belt_queues injoignable ({nom_exception}) — {cause}"


def msg_illisible(lusibles: int, assignees: int, numero: int, erreur: str) -> str:
    """Toutes les assiettes illisibles : le tableau ne mesurerait rien.

    Un tableau vide se lit comme « aucune issue servie » : l'organe préfère
    un UNKNOWN honnête, nommé, avec la première lecture impossible.
    """
    return (f"UNKNOWN: belt_queues illisible ({lusibles}/{assignees} issues de "
            f"l'assiette non lisibles) — premiere : #{numero} ({erreur})")
