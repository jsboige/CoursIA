"""Relecture d'un bloc verse du JSON de verdicts (#14238, tranche 7).

Le document de mesure d'une lecture (``--out-json``) est un fichier de travail :
ce qui reste est le bloc verse. Ce module rejoue, sur ce bloc, les ancres PR
d'une lecture et re-derive chaque jeton de sa ligne compacte -- de quoi
confirmer un bloc avant un geste, ou l'enrichir sans le re-mesurer.

Module de bibliotheque : la mesure et la decision (``ancres_pr``, ``jeton``)
restent dans l'organe et sont injectees par l'appelant ; ce module ne connait
ni git ni le reseau. Extrait quand l'organe a repasse le plafond des scripts
neufs du cliquet #26364 en servant la revue 6202120011 (point R4).
"""
from __future__ import annotations

from collections.abc import Callable

from l576_ledgers import ligne_verdict, nom_du_jeton

#: (branche, sha, base) -> (ancres 2, ancres 3, PR 4a, erreur) : la fonction
#: ``ancres_pr`` de l'organe, liee a son depot, son remote et sa commande.
Ancres = Callable[[str, str, str], tuple[list[dict], list[dict], dict | None, str | None]]
#: (mesure, date, tranche) -> (jeton ecrit, preuve) : la fonction ``jeton``.
Jeton = Callable[[dict, str, str], tuple[str, str]]


def relire(ligne: dict, jeton: Jeton) -> str:
    """Le jeton qu'un relecteur re-derive d'une ligne du JSON de verdicts.

    C'est le controle de suffisance d'un bloc verse : la ligne compacte doit
    porter tout ce que ``jeton`` lit (revue 6202120011, R4 -- sans tete ni date
    de fusion, les ``delivered`` se re-lisaient en ``arbitration_pending``).
    """
    m: dict[str, object] = {
        "branch": ligne["branch"], "sha": ligne["sha"],
        "main": "origin/main", "main_court": "main",
        "objet_local": ligne["commits_ahead"] is not None,
        "sur_remote": ligne["sur_remote"], "a1_ancetre": ligne["ancetre_de_main"],
        "commits_ahead": ligne["commits_ahead"], "files_changed": ligne["files_changed"],
        "lignes_totales": ligne["added"], "lignes_presentes": 0,
        "lignes_supprimees": ligne["deleted"], "lignes_supprimees_absentes": 0,
        "lignes_triviales": 0,
        "mesure": "ajouts" if ligne["added"] else "suppressions",
        "on_main_ratio": ligne["on_main_ratio"],
        "sujets_presents": ligne["sujets_presents"],
        "sujets_absents": ligne["sujets_absents"],
        "prs": list(ligne["prs"]), "pr_nommee": ligne.get("pr_nommee"),
        "erreur_pr": None, "ancres_pr_mesurees": ligne.get("ancres_pr_mesurees", True),
    }
    return nom_du_jeton(jeton(m, "", "")[0])


def rejouer(ancien: dict, *, ancres: Ancres, jeton: Jeton
            ) -> tuple[list[dict], dict[str, list[int]]]:
    """Les mesures d'un bloc verse, ancres PR relues chez GitHub a la meme base.

    Chaque PR versee doit etre retrouvee intacte -- numero, etat, base, preuve
    de fusion -- et le jeton de chaque ligne re-derive par ``relire``. Un ecart
    est refuse : on n'enrichit pas une lecture, on la confirme. Seule tolerance,
    mesuree : une ligne qui n'avait AUCUNE PR et dont la relecture en trouve
    garde sa lecture -- ces PR sont posterieures -- et rend son nom avec leurs
    numeros, pour la relecture suivante. Rend ``(mesures, posterieures)``.
    """
    base = ancien["_measured_against"]
    mesures: list[dict] = []
    posterieures: dict[str, list[int]] = {}
    for ancienne in ancien["branches"]:
        liste2, liste3, nommee, erreur = ancres(
            ancienne["branch"], ancienne["sha"], base)
        if erreur:
            raise RuntimeError(f"{ancienne['branch']} : ancres PR en erreur -- {erreur}")
        nombres = sorted(p["numero"] for p in liste2 + liste3)
        verses = sorted(p["numero"] for p in ancienne["prs"])
        relus = {p["numero"]: p for p in liste2 + liste3}
        if verses and (nombres != verses or any(
                tuple(relus[p["numero"]].get(k) for k in
                      ("state", "base_ref", "merge_sur_main")) != tuple(
                          p.get(k) for k in ("state", "base_ref", "merge_sur_main"))
                for p in ancienne["prs"])):
            raise RuntimeError(f"{ancienne['branch']} : la relecture contredit "
                               "le bloc verse")
        if not verses and nombres:
            posterieures[ancienne["branch"]] = sorted(set(nombres))
        m = dict(ancienne, a1_ancetre=ancienne["ancetre_de_main"],
                 lignes_totales=ancienne["added"], lignes_supprimees=ancienne["deleted"],
                 prs=[] if not verses else liste2 + liste3, pr_nommee=nommee,
                 ancres_pr_mesurees=True, preuve=ancienne["note"],
                 verdict=ancienne["verdict"])
        if relire(ligne_verdict(m), jeton) != ancienne["verdict"]:
            raise RuntimeError(f"{ancienne['branch']} : jeton non re-derivable")
        mesures.append(m)
    return mesures, posterieures
