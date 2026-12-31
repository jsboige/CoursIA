#!/usr/bin/env python3
"""La PREUVE de livraison par le DIFF : un marqueur DESIGNE une PR a verifier.

Un marqueur de fil (`[DELIVERED] ... PR #N -- paths: ...`) n'est **pas** une
preuve de livraison : il **designe** la PR a verifier. La preuve, c'est le
**diff** de cette PR, demontre couvrant le **perimetre** declare par la clause
`paths:` (revue du 19/11, revue 5967171401).

Trois verdicts -- `couvre` (le diff couvre le perimetre, l'attribution est
connue et couverte, la PR est integree), `tranche` (diff partiel, ou attribution
inconnue ou globale) et `a_verifier` (preuve absente, perimetre non declare,
etat inconnu, PR fermee sans fusion). Les deux derniers laissent l'issue
**dans la rotation** : une tranche livree ne livre pas l'issue.

**fail-CLOSED vers l'exclusion** : une preuve absente ne vaut jamais
exclusion ; elle vaut le maintien dans la rotation.

**Un reste nomme par le marqueur de livraison ne livre pas l'issue (#32138)** : l'ecart `LIVREE` degrade en tranche quand le marqueur **lui-meme** nomme un reste ; la lecture est portee par `coordination.tapis_livree` (`reste_annonce`).

**Une livraison complete exige DEUX choses** (revue du 19/11, DM
`night-27242-unknown-scope-stays-in-rotation`) : un perimetre
**independant du marqueur de livraison** (l'attribution portee par l'issue)
et **l'etat de la PR**. Le diff seul n'atteste qu'une tranche ; une PR
**fermee sans fusion** n'atteste rien.

Le **perimetre** vit dans `coordination.tapis_perimetre`, la **preuve** (diff et etat de PR) dans `coordination.tapis_preuve` ; ces modules sont extraits d'ici pour tenir le plafond (19/11).

**Quelles livraisons la preuve a le droit de lire (#24461, tranche 2)** : un
`[DELIVERED]` **sans PR designee** (ou sans clause `paths:`) n'est lisible par
aucun diff ; une **revocation** desarme les livraisons qui la precedent.

Aucune lecture n'est reecrite : la clause `paths:`, la PR designee et le matcher de chemins sont ceux de `scripts/check_lane_claim.py`, l'organe qui fait autorite sur les claims.

Usage : `python scripts/coordination/tapis_diff.py --marqueur "[DELIVERED] ..."` (`--diff`, `--attribution`, `--etat`) -- le reste lu par `tapis_livree.reste_annonce` est affiche a cote du verdict.
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination.tapis_lisibles import (lanes_sans_perimetre, ligne, perimetre,
                                         pr_designee, revocation, verifiables)
from coordination import tapis_cumul, tapis_joker, tapis_livree, tapis_renommages
from coordination.tapis_cumul import A_VERIFIER, COUVRE, TRANCHE
from coordination.tapis_hors_marqueur import suffixe_perimetre
from coordination.tapis_marqueurs import evenements
from coordination.tapis_perimetre import attribution, couvert_par, couverture
from coordination.tapis_preuve import Preuve, comme_preuve, preuve_gh as preuve_gh

import check_lane_claim

NOTE_INFO = ("[INFO] candidate-delivered : une route vers l'urne de cloture, "
             "pas une preuve -- c'est le diff de la PR qui decide")


def artefact_depot() -> list[str] | None:
    """Les fichiers **suivis** du depot : la mesure de presence sur l'artefact.

    La lecture est memoisee par `check_lane_claim` : un `git ls-files` par
    passe, pas par issue. `None` si la lecture echoue -- alors aucune
    mesure n'est prise et le motif reste muet sur l'artefact (fail-CLOSED :
    on ne pretend rien mesure qu'on n'a pas mesure).
    """
    return tapis_joker.suivis()


def presence_artefact(entrees: list[str], artefact: list[str] | None,
                      root: str | None = None) -> dict[str, bool]:
    """L'etat de chaque entree sur l'**artefact** suivi du depot.

    Une entree est **presente** si un fichier suivi porte son nom, ou le nom
    courant qu'elle a pris depuis (registre des renommages, resolu dans les
    DEUX sens : #34962). Une entree en glob est presente si elle touche au
    moins un fichier suivi.

    `artefact` est la liste des fichiers suivis ; `None` ou vide : **aucune
    mesure** -- le motif reste alors celui d'avant.
    """
    if not artefact:
        return {}
    norm = {check_lane_claim._normcase_path(f) for f in artefact}
    etat: dict[str, bool] = {}
    for entree in entrees:
        trouve = False
        for version in tapis_renommages.versions(entree, root):
            if check_lane_claim._normcase_path(version) in norm:
                trouve = True
                break
            if tapis_joker.est_glob(version) and any(
                    check_lane_claim._full_path_matches(f, version) for f in artefact):
                trouve = True
                break
        etat[entree] = trouve
    return etat


def _etat_artefact(etroits: list[str], artefact) -> str:
    """L'etat mesure sur l'artefact, en une phrase -- vide si aucune mesure.

    Le motif « manque ... » nomme un ecart entre le perimetre du marqueur de
    livraison et celui que l'issue porte ; il ne dit pas que les fichiers
    sont absents du depot. La mesure le dit (mesure du 31/12, #29540 :
    #29540, #17437, #16638) : sans elle, la lane qui lit le motif va
    mesurer sur `main` ce qui y est deja livre.
    """
    etat = presence_artefact(etroits, artefact)
    if not etat:
        return ""
    presents = [e for e in etroits if etat[e]]
    absents = [e for e in etroits if not etat[e]]
    phrase = (f" -- {len(presents)}/{len(etroits)} de ces entrees sont presentes "
              "dans l'arbre suivi du depot (renommages resolus) : le manque est "
              "un ecart de perimetre entre marqueurs, pas une absence de "
              "fichier")
    if absents:
        phrase += f" -- absentes de l'arbre suivi : {', '.join(absents)}"
    return phrase


def verdict(ligne: str, preuve, attribution: list[str] | None = None, suivis=None,
            artefact=None) -> tuple[str, str]:
    """(verdict, detail) -- sans preuve, l'issue reste dans la rotation.

    `preuve` porte les fichiers modifies de la PR **et l'etat de la PR** (`Preuve`) ; une liste de fichiers seule est une preuve **incomplete**
    (etat inconnu), fail-CLOSED. `attribution` est le perimetre porte par l'issue : la livraison doit le couvrir ; inconnu (`None`) ou global (`[]`), le diff n'atteste qu'une **tranche**, l'issue reste dans la rotation.
    `suivis` est la liste des fichiers suivis : elle dit ce qu'un **joker** designe (arbitrage du 30/12) ; `None` : la mesure est prise au depot **seulement si le perimetre porte un joker** (sinon le tapis lance un `git ls-files` pour une issue qui n'en a pas besoin).
    `artefact` est, lui, la liste des fichiers suivis **pour l'etat de presence** : quand il est fourni, le motif nomme, pour chaque entree du perimetre non couverte, son etat mesure sur l'artefact (presente / absente) -- un ecart de perimetre entre marqueurs ne se lit plus comme une absence de fichier (#29540).
    """
    pr = pr_designee(ligne)
    per = perimetre(ligne)
    mesure = tapis_joker.mesure(list(per) + list(attribution or []), suivis)
    if pr is None:
        return A_VERIFIER, "marqueur sans PR designee : rien a verifier"
    if not per:
        return A_VERIFIER, f"PR #{pr} : perimetre non declare (pas de clause `paths:`)"
    if preuve is None:
        return A_VERIFIER, f"PR #{pr} : diff absent ou illisible"
    p = comme_preuve(preuve)
    if not p.etat_known:
        return A_VERIFIER, (f"PR #{pr} : etat de la PR inconnu -- une preuve sans "
                            "etat ne certifie pas l'integration, l'issue reste "
                            "dans la rotation")
    if not p.integree:
        return A_VERIFIER, (f"PR #{pr} : fermee sans fusion -- la livraison n'a pas "
                            "eu lieu, l'issue reste dans la rotation")
    couverts, partiels, manquants = couverture(list(p.fichiers), per, mesure)
    if manquants:
        return TRANCHE, f"PR #{pr} : diff partiel -- manque {', '.join(manquants)}"
    if partiels:
        return TRANCHE, (f"PR #{pr} : perimetre declare en glob ({', '.join(partiels)}) "
                        "-- un glob ne certifie pas la completude : la preuve reste "
                        "une preuve de tranche, l'issue reste dans la rotation")
    if attribution is None:
        return TRANCHE, (f"PR #{pr} : attribution inconnue (l'issue ne porte aucun "
                         "marqueur d'attribution) -- le diff atteste une tranche, "
                         "pas une livraison complete : l'issue reste dans la rotation")
    if not attribution:
        return TRANCHE, (f"PR #{pr} : attribution globale (marqueur sans clause "
                         "`paths:`) -- le diff atteste une tranche, l'issue reste "
                         "dans la rotation")
    etroits = [a for a in attribution if not couvert_par(a, per, mesure)]
    if etroits:
        detail = (f"PR #{pr} : livraison complete mais perimetre plus etroit "
                  f"que l'issue -- manque {', '.join(etroits)}")
        return TRANCHE, detail + _etat_artefact(etroits, artefact)
    return COUVRE, f"PR #{pr} : le diff couvre le perimetre ({len(couverts)})"


def decider(e, comments: list[dict], code: str | None, preuve,
            artefact=None) -> str | None:
    """L'ecart LIVREE, decide par le DIFF de la PR designee.

    Le code d'un autre ecart (GEL, RECLAMEE...) n'est pas touche : seul
    LIVREE releve de la preuve. Un marqueur de livraison **designe** une PR ; l'ecart n'est pose que si le diff couvre le perimetre declare, et il est retire sinon -- l'issue reste alors dans la rotation.

    **Une attestation ne designe aucune PR** : elle porte l'issue ENTIERE, et le diff n'a rien a retirer. Elle ne l'emporte que si le diff n'a RIEN a dire -- sinon c'est le diff qui juge (#30742).
    """
    if code not in (None, "LIVREE"):
        return code
    evts = evenements(comments)
    livres = verifiables(evts, revocation(comments))
    ev = livres[-1] if livres else None
    if ev is None:
        if code == "LIVREE":
            if tapis_livree.atteste_sans_pr(comments):
                # Le fil atteste l'issue ENTIERE et ne designe aucune PR : le diff n'a rien a verifier, donc rien a retirer (#30742).
                e.motif = tapis_livree.mot_evenement(comments)
                return "LIVREE"
            e.ecart, e.motif = None, ""
            if any(x.marque == "DELIVERED" for x in evts):
                e.notes.append("aucune livraison verifiable (marqueur sans PR "
                               "designee ou sans perimetre declare, ou desarmee "
                               "par une retractation) -- l'issue reste dans la rotation")
            else:
                e.notes.append(NOTE_INFO)
        return None
    marque, num = ligne(ev) + suffixe_perimetre(ev), pr_designee(ligne(ev))
    marques = [ligne(x) + suffixe_perimetre(x) for x in livres]
    attr = attribution(evts)
    # La mesure des fichiers suivis n'est lue que si un perimetre porte un
    # joker : le tapis lit des centaines d'issues par passe (revue du 31/12,
    # lot de 02:02Z -- `test_tapis_vagues.py` ne peut pas lancer de processus).
    entrees = [e for m in marques for e in perimetre(m)]
    mesure = tapis_joker.mesure(entrees + list(attr or []))
    preuve_recente = preuve(num)
    etat, detail = verdict(marque, preuve_recente, attr, mesure, artefact)
    if code == "LIVREE" and len(marques) > 1 and etat != COUVRE:
        # Une PR recente non integree reste decisionnaire ; le cumul ne peut
        # pas la masquer. Si elle est integree mais ne couvre qu'une tranche,
        # l'union des livraisons integrees peut completer l'attribution.
        derniere = comme_preuve(preuve_recente) if preuve_recente is not None else None
        if derniere is not None and derniere.integree:
            etat, detail = tapis_cumul.verdict_cumule(marques, preuve, attr, mesure)
    # Un reste annonce par l'un des marqueurs degrade la livraison en tranche.
    restes = [r for r in (tapis_livree.reste_annonce(m) for m in marques) if r]
    if etat == COUVRE:
        if not restes:
            e.motif = detail
            return "LIVREE"
        detail = (f"{detail} -- le marqueur de livraison nomme un reste : "
                  f"« {restes[0]} » -- la livraison est une tranche")
    if code == "LIVREE":
        e.ecart, e.motif = None, ""
    if "attribution globale" in detail and lanes_sans_perimetre(evts):
        detail += (f" -- claim sans perimetre, lane "
                   f"{', '.join(lanes_sans_perimetre(evts))} (amender par une "
                   "clause de perimetre, ou relacher)")
    e.notes.append(f"{detail} -- l'issue reste dans la rotation")
    return None


def appliquer(etats, lec, preuve, artefact=None) -> None:
    """Applique la preuve par le diff aux etats d'une tranche.

    `lec` porte les issues lues (fenetre) ; `preuve` est l'appelable qui rend
    les fichiers modifies d'une PR, ou None si la lecture echoue. Sans
    `preuve`, rien n'est change : le classement reste sur le marqueur.
    `artefact` est la liste des fichiers suivis pour l'etat de presence ; par
    defaut elle est lue au depot (une mesure par passe, memoisee).
    """
    if preuve is None:
        return
    if artefact is None:
        artefact = artefact_depot()
    issues = {it["number"]: it for it in lec.issues}
    for e in etats:
        it = issues.get(e.numero) or {}
        e.ecart = decider(e, it.get("comments") or [], e.ecart, preuve, artefact)


def main(argv: list[str] | None = None) -> int:
    """Verifie un marqueur contre un diff : la preuve, en ligne de commande.

    La lecture du reste annonce est appliquee comme dans `decider` : un
    marqueur qui couvre mais nomme un reste n'est pas une livraison complete.
    """
    p = argparse.ArgumentParser(description="Verifie la couverture du diff d'une PR.")
    p.add_argument("--marqueur", required=True, help="la ligne du marqueur")
    p.add_argument("--diff", default="", help="fichiers modifies, separes par des virgules")
    p.add_argument("--attribution", default="", help="perimetre attribue a l'issue, separe par des virgules")
    p.add_argument("--etat", default="", choices=("", "OPEN", "CLOSED", "MERGED"), help="etat de la PR ; vide = inconnu")
    p.add_argument("--fusionne", action="store_true", help="la PR a ete fusionnee")
    args = p.parse_args(argv)
    diff = [f for f in args.diff.split(",") if f]
    attr = [f.strip() for f in args.attribution.split(",") if f.strip()] or None
    preuve = Preuve(tuple(diff), args.etat, args.fusionne) if diff else None
    code, detail = verdict(args.marqueur, preuve, attr, artefact=artefact_depot())
    reste = tapis_livree.reste_annonce(args.marqueur) if code == COUVRE else None
    if reste is not None:
        code, detail = TRANCHE, (f"{detail} -- le marqueur de livraison nomme un reste : "
                                f"« {reste} » -- la livraison est une tranche")
    print(f"{code} : {detail}")
    return 0 if code == COUVRE else 1


if __name__ == "__main__":
    sys.exit(main())
