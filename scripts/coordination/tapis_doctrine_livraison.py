#!/usr/bin/env python3
"""La DOCTRINE de la livraison prouvee : ce qui retire une issue de la rotation.

Decision du coordinateur (21/12/2026, DM `ai01-c0391-sister-decisions`, issue
#33309) : un marqueur de livraison qui porte une clause `paths:` et designe une
PR **fusionnee** retire l'issue, meme quand le claim d'origine portait plus large.

Le claim porte l'*intention* d'une lane, la livraison prouvee porte le
*resultat* : la **fuite de rotation** mesuree sur quatre issues livrees et
fusionnees que le picker servait encore (#32078, #32068, #32153, #32103).

**La regle, en une phrase** : une livraison prouvee retire l'issue -- sa PR
est fusionnee, son diff couvre le perimetre declare, et elle livre ce que
**sa propre lane** avait reclame (un claim **global** ne restreint rien :
#32153). Garde-fous du 19/11 intacts : le **glob** · le **diff partiel** · la
**PR fermee sans fusion** · la **PR ouverte** (#32138) · le **reste nomme**,
ligne du marqueur **ou corps**.

**Le garde-fou du claim vivant** (`_bloque`) : bloque la doctrine pour une
lane qui n'a jamais livre, ou dont le claim vivant posterieur a sa derniere
livraison n'est pas couvert par le diff de celle-ci (#24461, #32103).

**La livraison la plus recente decide** (revue #33316) : elle seule est lue
et elle tranche -- reste nomme, PR non fusionnee (de la lane **ou d'une
autre**), diff partiel, claim propre plus large. Une livraison plus recente
**non verifiable** ne laisse pas une livraison plus ancienne retirer
l'issue.

Le module ne fait qu'un seul travail : dire si une livraison **prouvee**
retire l'issue. La clause `paths:`, la PR designee et le matcher restent
ceux de `scripts/check_lane_claim.py`.

Usage : python scripts/coordination/tapis_doctrine_livraison.py --fil <comments.json> --preuves <json>
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination import requalify_merged_exclusions, tapis_joker, tapis_livree
from coordination.tapis_lisibles import perimetre, pr_designee, revocation
from coordination.tapis_marqueurs import OUVRE, claims_ouverts, evenements
from coordination.tapis_perimetre import couvert_par, couverture
from coordination.tapis_preuve import Preuve, comme_preuve


def fusionnee(p) -> bool:
    """La PR designee est-elle **fusionnee** ? (l'etat seul ne suffit pas)"""
    return bool(getattr(p, "fusionne", False)) or getattr(p, "etat", "") == "MERGED"


def _reste(marqueur: str) -> str | None:
    """Le reste nomme par le texte donne (ligne ou corps), ou None. Detecteur de
    la famille, appele et non reecrit : `tapis_livree.reste_annonce` (PR
    #33297) s'il existe, sinon `requalify_merged_exclusions.preuve_reste`.
    """
    detecteur = getattr(tapis_livree, "reste_annonce", None)
    if detecteur is not None:
        return detecteur(marqueur)
    return requalify_merged_exclusions.preuve_reste(marqueur)


#: La reference de PR **en tete de ligne** du corps : forme `**PR #N**`.
_PR_TETE_RE = re.compile(r"(?im)^[ \t]*(?:[#>+\-][ \t]*)*(?:\*\*|__)\s*PR\s*#(\d+)\s*(?:\*\*|__)")


def _pr_designee(ev, ligne: str) -> int | None:
    """La PR designee : la ligne du marqueur (`PR #N`), puis le corps -- lu sur
    sa seule reference **en tete de ligne** (`**PR #N**`, mesure #33193).
    Fail-CLOSED : deux references en tete de ligne sont ambigues ; une PR
    citee en contexte ne designe rien.
    """
    pr = pr_designee(ligne)
    if pr:
        return pr
    refs = {int(m) for m in _PR_TETE_RE.findall(getattr(ev, "corps", "") or "")}
    return next(iter(refs)) if len(refs) == 1 else None


def _livraisons(comments: list[dict]) -> list[tuple[int, object, list[str]]]:
    """Les livraisons, UNE PAR PR, de la PLUS RECENTE a la plus ancienne. Les
    clauses `paths:` d'une meme PR livree plusieurs fois font l'UNION de
    leurs perimetres ; une livraison retractee n'est pas lue.
    """
    borne = revocation(comments)
    uniques: dict[int, tuple] = {}
    for e in evenements(comments):
        if e.marque != "DELIVERED" or e.quand <= borne:
            continue
        ligne = f"[{e.marque}] {e.reste}"
        pr, per = _pr_designee(e, ligne), perimetre(ligne)
        if not pr or not per:
            continue
        if pr in uniques:
            chemins = uniques[pr][2]
            chemins += [p for p in per if p not in chemins]
            uniques[pr] = (pr, e, chemins)
        else:
            uniques[pr] = (pr, e, list(per))
    return sorted(uniques.values(), key=lambda t: t[1].quand, reverse=True)


def _derniere_livraison(comments: list[dict]):
    """La livraison la plus recente du fil, retractee ou non. Elle **decide**,
    meme non verifiable : une livraison dont la PR n'est pas designee, ou
    sans clause `paths:`, ne laisse pas une livraison plus ancienne retirer
    l'issue (fail-CLOSED, revue du 22/12 sur #33316).
    """
    borne = revocation(comments)
    livres = [e for e in evenements(comments)
              if e.marque == "DELIVERED" and e.quand > borne]
    return max(livres, key=lambda e: e.quand) if livres else None


def _claim_en_vigueur(evts, lane: str | None, quand):
    """Le dernier marqueur d'ouverture de `lane` anterieur ou egal a `quand`."""
    courant = None
    for e in evts:
        if e.marque in OUVRE and e.lane == lane and e.quand <= quand:
            courant = e
    return courant


def _bloque(evts, preuve, mesure) -> str | None:
    """La lane dont le claim vivant n'est pas arrive sur `main` : soit elle n'a
    **jamais livre** (#24461) ; soit son claim vivant est POSTERIEUR a sa
    derniere livraison et le diff de celle-ci ne couvre pas ce qu'il reclame
    (temoins #32068 et #32103).
    """
    for lane, claim in claims_ouverts(evts).items():
        livres = [e for e in evts if e.marque == "DELIVERED" and e.lane == lane]
        if not livres:
            return lane
        dernier = livres[-1]
        pr = _pr_designee(dernier, f"[{dernier.marque}] {dernier.reste}")
        p = comme_preuve(preuve(pr))
        reclame = perimetre(f"[{claim.marque}] {claim.reste}")
        couvre = reclame and fusionnee(p) and all(
            couvert_par(a, list(p.fichiers), mesure) for a in reclame)
        if claim.quand > dernier.quand and not couvre:
            return lane
    return None


def retrait(comments: list[dict], preuve) -> str | None:
    """Le motif du retrait de la rotation, ou None (la doctrine ne parle pas).

    `preuve` rend la preuve d'une PR (`Preuve`) ou None si la lecture echoue.
    **La livraison la plus recente decide** : elle seule est lue ; reste
    nommee, PR non fusionnee, diff partiel ou claim propre plus large
    donnent `None`.
    """
    evts = evenements(comments)
    if not evts or preuve is None:
        return None
    mesure = tapis_joker.mesure([e for ev in evts for e in perimetre(f"[{ev.marque}] {ev.reste}")])
    if _bloque(evts, preuve, mesure):
        return None
    derniere = _derniere_livraison(comments)
    if derniere is not None:
        ligne = f"[{derniere.marque}] {derniere.reste}"
        if not _pr_designee(derniere, ligne) or not perimetre(ligne):
            return None
    livraisons = _livraisons(comments)
    if not livraisons:
        return None
    pr, ev, chemins = livraisons[0]
    ligne = f"[{ev.marque}] {ev.reste}"
    if _reste(ligne) or _reste(getattr(ev, "corps", "") or ""):
        return None
    p = comme_preuve(preuve(pr))
    if not p.etat_known or not fusionnee(p):
        return None
    couverts, partiels, manquants = couverture(list(p.fichiers), chemins, mesure)
    if manquants or partiels:
        return None
    claim = _claim_en_vigueur(evts, ev.lane, ev.quand)
    if claim is not None:
        reclame = perimetre(f"[{claim.marque}] {claim.reste}")
        if reclame and not all(couvert_par(a, chemins, mesure) for a in reclame):
            return None
    motif = (f"livraison prouvee : PR #{pr} est fusionnee et son diff couvre "
             f"le perimetre declare ({len(couverts)} chemin(s)) -- l'issue "
             "sort de la rotation ; le perimetre du claim d'origine ne la "
             "resserre pas")
    non_lues = len(livraisons) - 1
    if non_lues > 0:
        motif += (f" ; {non_lues} livraison(s) plus ancienne(s) non lue(s)")
    return motif


def _preuves(texte: str) -> dict:
    """Les preuves lues : ``{"<PR>": [["fichier"], "MERGED", true]}``."""
    donnees = json.loads(texte or "{}")
    return {int(k): Preuve(tuple(v[0]), v[1], bool(v[2])) for k, v in donnees.items()}


def main(argv: list[str] | None = None) -> int:
    """La doctrine en ligne de commande : un fil, et les preuves de ses PR."""
    p = argparse.ArgumentParser(description="La doctrine de la livraison prouvee.")
    p.add_argument("--fil", required=True, help="les commentaires de l'issue (JSON)")
    p.add_argument("--preuves", default="{}",
                   help="les preuves des PR : {\"<PR>\": [[\"fichier\"], \"MERGED\", true]}")
    args = p.parse_args(argv)
    comments = json.loads(Path(args.fil).read_text(encoding="utf-8"))
    preuves = _preuves(args.preuves)
    motif = retrait(comments, preuves.get)
    if motif is None:
        print("retrait : NON -- la doctrine ne parle pas")
        return 1
    print(f"retrait : OUI -- {motif}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
