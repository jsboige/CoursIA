#!/usr/bin/env python3
"""Le PERIMETRE d'une livraison : ce qu'un glob certifie (revue du
coordinateur, 19/11, DM `night-27242-glob-is-not-whole-scope`).

Trois notions, separees : la **VISITE** (un marqueur de fil existe -- fait de
marqueur, sans preuve ni reseau, `coordination.tapis_marqueurs`) ;
l'**ATTRIBUTION** (le perimetre que l'ISSUE porte, declare par ses marqueurs
`[CLAIMED]`, `[CLAIMED-AMEND]`) ; la **LIVRAISON COMPLETE** (le diff couvre
un perimetre **explicite**, et ce perimetre couvre l'attribution).

**Un glob large ne certifie jamais la completude.** `scripts/tests/**` ne dit
pas combien de fichiers il attend : une seule modification sous ce glob ne
prouve pas que le perimetre est couvert. Une entree **explicite** est couverte
si le diff contient ce fichier ; une entree **en glob large** est au mieux
**partielle**, au pire **manquante**.

**Un joker a un seul fichier suivi vaut ce fichier** (arbitrage du 30/12,
`coordination.tapis_joker`) ; un joker large reste un glob.

**Une livraison complete mais plus etroite que l'issue ne livre pas
l'issue** : le perimetre livre doit couvrir l'attribution.

**Le registre des renommages est applique des deux cotes** : un carnet
renomme depuis la livraison designe le meme fichier que le nom declare
(`coordination.tapis_renommages`, #34962).

Aucune lecture n'est reecrite : la clause `paths:` et le matcher de chemins
sont ceux de `scripts/check_lane_claim.py`, l'organe qui fait autorite sur
les claims.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_lane_claim
from coordination import tapis_renommages
from coordination.tapis_joker import est_glob, resoudre as resoudre_joker
from coordination.tapis_lisibles import ouverture_par_lane


def _entree_resolue(entree: str, suivis: list[str] | None) -> str:
    """L'entree de perimetre, joker resolu.

    Un joker a un seul fichier suivi vaut ce fichier (`tapis_joker`) ;
    toute autre entree -- joker large, joker sans fichier suivi, entree
    explicite -- reste elle-meme. Sans mesure (`suivis` absent), aucun joker
    n'est resolu : le comportement d'avant l'arbitrage du 30/12.
    """
    return resoudre_joker(entree, suivis) or entree


def couverture(diff: list[str], paths: list[str], suivis=None,
               root: str | None = None) -> tuple[list[str], list[str], list[str]]:
    """(couverts, partiels, manquants) sur les entrees d'un perimetre.

    - une entree **explicite** presente dans le diff est **couverte** ;
    - un **joker a un seul fichier suivi** vaut ce fichier : il est couvert
      comme une entree explicite ;
    - une entree **en glob large** touchee par au moins un fichier du diff
      est **partielle** : elle ne certifie jamais la completude ;
    - une entree que le diff n'atteint pas est **manquante**.

    `suivis` est la liste des fichiers suivis : sans elle, aucun joker n'est
    resolu (le comportement d'avant l'arbitrage du 30/12). `root` est la
    racine du depot pour le registre des renommages (#34962) : les deux
    cotes de la comparaison sont resolus, un renommage designe le meme
    fichier.
    """
    fichiers = tapis_renommages.etendre(diff, root)
    couverts, partiels, manquants = [], [], []
    for p in paths:
        r = _entree_resolue(p, suivis)
        touche = tapis_renommages.touche(fichiers, r, root)
        if est_glob(r):
            (partiels if touche else manquants).append(r)
        else:
            (couverts if touche else manquants).append(r)
    return couverts, partiels, manquants


def attribution(evts) -> list[str] | None:
    """Le perimetre **attribue** de l'issue : les clauses `paths:` des
    marqueurs d'attribution (`[CLAIMED]`, `[CLAIMED-AMEND]`), la derniere par
    lane (un amend remplace le perimetre precedent).

    Trois etats, qui ne se confondent pas : `None` (aucun marqueur --
    perimetre **inconnu**), `[]` (marqueur sans `paths:` -- perimetre
    **global**, l'issue entiere), une liste non vide (perimetre
    **explicite**, que la livraison doit couvrir).

    **Un claim sans clause attribue l'issue entiere, seul ou mele** (#24461,
    tranche 2) : `check_lane_claim.py` le lit epic-wide, l'attribution de meme.
    """
    par_lane = ouverture_par_lane(evts)
    if not par_lane:
        return None
    per: list[str] = []
    for e in par_lane.values():
        clause = check_lane_claim._extract_paths_clause(f"[{e.marque}] {e.reste}") or []
        if not clause:
            return []
        for p in clause:
            if p not in per:
                per.append(p)
    return per


def couvert_par(entree: str, tranche: list[str], suivis=None,
                root: str | None = None) -> bool:
    """L'entree d'attribution est-elle couverte par le perimetre livre ?

    Une entree explicite est couverte par une tranche qui la nomme, ou par
    un glob de la tranche qui la contient. Une entree **en glob large** n'est
    jamais tenue pour couverte : elle ne peut pas etre verifiee etroite
    (fail-CLOSED). Un **joker a un seul fichier suivi** vaut ce fichier : il
    est couvert par la tranche qui le nomme. Les noms sont resolus par le
    registre des renommages (#34962), dans les DEUX sens.
    """
    e = _entree_resolue(entree, suivis)
    if est_glob(e):
        return False
    ne = check_lane_claim._normcase_path(tapis_renommages.resoudre(e, root))
    for t in tranche:
        r = _entree_resolue(t, suivis)
        if est_glob(r):
            if tapis_renommages.touche(tapis_renommages.etendre([e], root), r, root):
                return True
        elif ne == check_lane_claim._normcase_path(tapis_renommages.resoudre(r, root)):
            return True
    return False
