#!/usr/bin/env python3
"""La preuve **cumulée** de plusieurs livraisons (#26364).

Une issue peut être livrée en **plusieurs tranches** : chaque tranche porte
son marqueur, sa PR désignée et sa clause `paths:`. La preuve de la livraison
est l'**union** des diffs de ces PR : c'est l'**accumulation** des livraisons
qui couvre l'attribution, pas la dernière d'entre elles.

**Ce que le défaut était (mesure du 21/12, cycle c0394)** : le verdict
portait sur la **seule dernière** livraison du fil. Une issue livrée en deux
tranches — le moteur, puis le test qui le verrouille — restait donc dans la
rotation pour toujours : la seconde tranche ne couvrait pas seule
l'attribution, et l'accumulation n'était jamais additionnée. Sur le window
servi par le tapis ce cycle-là, **4 issues sur 15** étaient livrées **et**
mergées et servaient quand même (#32078, #32068, #32103, #32153) — chacune
pour cette raison.

Les gardes de la famille sont **conservées** :

* une tranche dont le diff est illisible ou dont la PR n'est pas intégrée
  **ne couvre rien** (fail-CLOSED) ; elle est nommée dans le motif, l'issue
  reste dans la rotation ;
* une attribution **inconnue** ou **globale** ne certifie pas la livraison
  complète ;
* une entrée d'attribution en **glob** n'est jamais tenue pour couverte ;
* un reste nommé par un marqueur de livraison dégrade la livraison en tranche
  (la vérification de ce reste est faite par l'appelant, sur **tous** les
  marqueurs).

Le module est **pur** : il lit des marqueurs et des preuves, il n'appelle ni
GitHub ni le disque. L'organe qui l'utilise est `coordination.tapis_diff`
(`decider`), qui garde la décision et ses effets.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination.tapis_lisibles import perimetre, pr_designee
from coordination.tapis_perimetre import couvert_par, couverture
from coordination.tapis_preuve import comme_preuve

#: Les trois verdicts de la preuve par le diff (les memes que `tapis_diff`).
COUVRE = "couvre"
TRANCHE = "tranche"
A_VERIFIER = "a_verifier"


def _liste_prs(nums: list[int]) -> str:
    """Les PR nommees dans un message : `#12 + #34` (lisible, jamais ambigu)."""
    return " + ".join(f"#{n}" for n in nums)


def verdict_cumule(marques: list[str], preuves, attribution: list[str] | None = None,
                   suivis=None) -> tuple[str, str]:
    """(verdict, detail) -- la preuve **cumulee** de plusieurs livraisons.

    `marques` : les marqueurs de livraison lisibles, dans l'ordre du fil.
    `preuves` : la fonction qui rend la preuve d'une PR (fichiers + etat).
    `attribution` : le perimetre **attribue** de l'issue (`None` : inconnu,
    `[]` : global).
    `suivis` : la liste des fichiers suivis (ce qu'un **joker** designe) ;
    `None` : aucune mesure, donc aucun joker resolu. Le module reste **pur** :
    la mesure vient de l'appelant.
    """
    nums = [pr_designee(m) for m in marques]
    per: list[str] = []
    fichiers: list[str] = []
    retenues: list[int] = []
    manques: list[str] = []
    for marque, num in zip(marques, nums):
        if num is None:
            continue
        p = preuves(num)
        if p is None:
            manques.append(f"PR #{num} : diff absent ou illisible")
            continue
        p = comme_preuve(p)
        if not p.etat_known:
            manques.append(f"PR #{num} : etat de la PR inconnu")
            continue
        if not p.integree:
            manques.append(f"PR #{num} : fermee sans fusion")
            continue
        retenues.append(num)
        for x in perimetre(marque):
            if x not in per:
                per.append(x)
        for f in p.fichiers:
            if f not in fichiers:
                fichiers.append(f)
    if not retenues:
        return A_VERIFIER, (" ; ".join(manques)
                            or "aucune livraison verifiable (diff illisible "
                               "ou PR non integree)")
    if manques:
        return TRANCHE, (" ; ".join(manques) + " -- une tranche sans preuve ne "
                         "couvre pas l'attribution : l'issue reste dans la "
                         "rotation")
    nom = _liste_prs(retenues)
    couverts, partiels, manquants = couverture(fichiers, per, suivis)
    if manquants:
        return TRANCHE, (f"PR {nom} : diffs cumules partiels -- manque "
                         f"{', '.join(manquants)}")
    if partiels:
        return TRANCHE, (f"PR {nom} : perimetre declare en glob "
                         f"({', '.join(partiels)}) -- un glob ne certifie pas la "
                         "completude : la preuve reste une preuve de tranche, "
                         "l'issue reste dans la rotation")
    if attribution is None:
        return TRANCHE, (f"PR {nom} : attribution inconnue (l'issue ne porte "
                         "aucun marqueur d'attribution) -- les diffs cumules "
                         "attestent une tranche, pas une livraison complete : "
                         "l'issue reste dans la rotation")
    if not attribution:
        return TRANCHE, (f"PR {nom} : attribution globale (marqueur sans clause "
                         "`paths:`) -- les diffs cumules attestent une tranche, "
                         "l'issue reste dans la rotation")
    etroits = [a for a in attribution if not couvert_par(a, per, suivis)]
    if etroits:
        return TRANCHE, (f"PR {nom} : livraison complete mais perimetre plus "
                         f"etroit que l'issue -- manque {', '.join(etroits)}")
    return COUVRE, (f"PR {nom} : les diffs cumules couvrent le perimetre "
                    f"({len(couverts)})")
