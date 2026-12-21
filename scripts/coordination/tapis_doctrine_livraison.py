#!/usr/bin/env python3
"""La DOCTRINE de la livraison prouvee : ce qui retire une issue de la rotation.

Decision du coordinateur (21/12/2026, DM `ai01-c0391-sister-decisions`, issue
#33309) : un marqueur de livraison qui porte une clause `paths:` et designe une
PR **fusionnee** retire l'issue de la rotation, meme quand le claim d'origine
portait un perimetre plus large ou global.

**Ce que le claim d'origine ne dit plus.** Le claim porte l'*intention* d'une
lane au moment ou elle prend le grain ; la livraison prouvee porte le
*resultat*. Tant que la doctrine n'existait pas, le premier resserrait le
second : une issue livree en une tranche declaree restait dans la rotation
parce que le claim portait plus large -- la **fuite de rotation** mesuree sur
quatre issues livrees et fusionnees que le picker servait encore (#32078,
#32068, #32153, #32103).

**Ce que la doctrine ne touche pas** (les garde-fous du 19/11 restent) :

- le **glob** : un perimetre en glob ne certifie pas la completude ;
- le **diff partiel** : une entree declaree absente du diff ;
- la **PR fermee sans fusion** : le travail n'est jamais arrive sur `main` ;
- la **PR ouverte** : la livraison est en cours, elle n'atteste qu'une
  tranche ;
- le **reste nomme par le marqueur** (#32138) : la livraison reste une tranche.

**La regle de la doctrine, en une phrase** : une livraison prouvee retire
l'issue, et elle est prouvee quand sa PR est fusionnee, que son diff couvre
integralement le perimetre qu'elle declare, et qu'elle livre ce que **sa
propre lane** avait reclame. Un claim **global** (sans clause `paths:`) ne
restreint rien : c'est le cas mesure de #32153.

**Le garde-fou du claim vivant.** Une lane qui tient un claim et n'a jamais
livre quoi que ce soit dans le fil bloque la doctrine : le travail qu'elle
annonce n'est pas arrive sur `main`, et l'issue reste un grain a servir
(#24461, temoin `test_un_claim_cache_par_la_fenetre_ne_prouve_pas_la_livraison`).

Le module ne fait qu'un seul travail : dire si une livraison **prouvee**
retire l'issue, et dire pourquoi. Il ne relit ni le fil, ni le diff, ni les
clauses : la clause `paths:`, la PR designee et le matcher de chemins sont
ceux de `scripts/check_lane_claim.py`, l'organe qui fait autorite.

Usage :
    python scripts/coordination/tapis_doctrine_livraison.py --fil comments.json \
        --preuves '{"33082": [["a.py"], "MERGED", true]}'
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination import requalify_merged_exclusions, tapis_livree
from coordination.tapis_lisibles import perimetre, pr_designee, revocation
from coordination.tapis_marqueurs import OUVRE, claims_ouverts, evenements
from coordination.tapis_perimetre import couvert_par, couverture
from coordination.tapis_preuve import Preuve, comme_preuve


def fusionnee(p) -> bool:
    """La PR designee est-elle **fusionnee** ? (l'etat seul ne suffit pas)"""
    return bool(getattr(p, "fusionne", False)) or getattr(p, "etat", "") == "MERGED"


def _reste(marqueur: str) -> str | None:
    """Le reste nomme par le marqueur de livraison lui-meme, ou None (#32138).

    Le detecteur est celui de la **famille**, appele et non reecrit : quand
    `tapis_livree.reste_annonce` existe (PR #33297), c'est lui -- garde-fou
    de negation compris ; sinon le detecteur de la famille
    `requalify_merged_exclusions.preuve_reste`, plus severe (il ne dit rien
    des phrases niees).
    """
    detecteur = getattr(tapis_livree, "reste_annonce", None)
    if detecteur is not None:
        return detecteur(marqueur)
    return requalify_merged_exclusions.preuve_reste(marqueur)


#: La reference de PR, sous la forme canonique `PR #N`.
_PR_REF_RE = re.compile(r"(?im)\bPR\s*#(\d+)\b")


def _pr_designee(ev, ligne: str) -> int | None:
    """La PR designee par la livraison : la ligne du marqueur, puis le corps.

    La forme canonique est `[DELIVERED] lane X -- PR #N` : la reference est
    sur la LIGNE DU MARQUEUR, et c'est la que les lecteurs du depot la
    cherchent (`scripts/check_lane_claim.py::_collect_delivered_pr_refs` ne lit
    que les lignes portant le marqueur).

    Un fil ecrit sous l'autre forme -- la reference citee **en prose**, dans
    le corps qui suit le marqueur -- n'est pas invisible pour autant : le
    corps porte alors UN SEUL numero de PR, et la livraison est verifiable.
    Mesure : #33193, servie par le tapis le 21/12 12:16Z alors que sa
    livraison etait fusionnee (PR #33194, 01:45:35Z) -- le ref etait en
    prose, la doctrine ne voyait donc aucune livraison.

    Fail-CLOSED : deux numeros distincts dans le corps sont AMBIGUS -- la
    livraison n'est pas verifiable (on ne devine pas laquelle des deux est
    la bonne).
    """
    pr = pr_designee(ligne)
    if pr:
        return pr
    refs = {int(m) for m in _PR_REF_RE.findall(getattr(ev, "corps", "") or "")}
    return next(iter(refs)) if len(refs) == 1 else None


def _livraisons(comments: list[dict]) -> list[tuple[int, object, list[str]]]:
    """Les livraisons du fil, UNE PAR PR : (numero, evenement, perimetre).

    Les clauses `paths:` d'une meme PR livree plusieurs fois font l'UNION de
    leurs perimetres -- une preuve, une sonde. Une livraison desarmee par une
    retractation posterieure (`[NOT-DELIVERED]`) n'est pas lue.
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
    return list(uniques.values())


def _claim_en_vigueur(evts, lane: str | None, quand):
    """Le dernier marqueur d'ouverture de `lane` anterieur ou egal a `quand`."""
    courant = None
    for e in evts:
        if e.marque in OUVRE and e.lane == lane and e.quand <= quand:
            courant = e
    return courant


def _bloque(evts) -> str | None:
    """La lane qui tient un claim vivant sans avoir livre quoi que ce soit."""
    livrees = {e.lane for e in evts if e.marque == "DELIVERED" and e.lane}
    for lane in claims_ouverts(evts):
        if lane not in livrees:
            return lane
    return None


def retrait(comments: list[dict], preuve) -> str | None:
    """Le motif du retrait de la rotation, ou None (la doctrine ne parle pas).

    `preuve` est l'appelable qui rend la preuve d'une PR (`Preuve` : les
    fichiers modifies, l'etat, la fusion) ou None si la lecture echoue.
    """
    evts = evenements(comments)
    if not evts or preuve is None:
        return None
    if _bloque(evts):
        return None
    for pr, ev, chemins in _livraisons(comments):
        ligne = f"[{ev.marque}] {ev.reste}"
        if _reste(ligne):
            continue
        p = comme_preuve(preuve(pr))
        if not p.etat_known or not fusionnee(p):
            continue
        couverts, partiels, manquants = couverture(list(p.fichiers), chemins)
        if manquants or partiels:
            continue
        claim = _claim_en_vigueur(evts, ev.lane, ev.quand)
        if claim is not None:
            reclame = perimetre(f"[{claim.marque}] {claim.reste}")
            if reclame and not all(couvert_par(a, chemins) for a in reclame):
                continue
        return (f"livraison prouvee : PR #{pr} est fusionnee et son diff couvre "
                f"le perimetre declare ({len(couverts)} chemin(s)) -- l'issue "
                "sort de la rotation ; le perimetre du claim d'origine ne la "
                "resserre pas")
    return None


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
