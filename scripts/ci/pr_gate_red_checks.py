#!/usr/bin/env python3
"""La lecture des check-runs d'une tete -- la population **entiere**.

Ce module porte la **pagination** de la lecture des check-runs. Il est separe
de l'organe pour une raison mesuree : reunis, les deux depassaient le plafond
des scripts neufs (800 lignes, `scripts/tests/test_script_size_ratchet.py`) --
le meme motif que la scission du mode run et celle du module de base.

Pourquoi la pagination compte : une tete peut porter plus de cent check-runs,
et l'API n'en rend alors que les cent premiers. Sans pagination, le `PR gate`
lui-meme disparait de la population -- mesure du 2026-12-17, tete
`80860f81219c` de #31701 : 132 check-runs, dont le `PR gate` en echec et les
`Always-on guards -- 18 organes` en echec, **tous deux sur la deuxieme page** ;
la premiere page ne portait ni l'un ni l'autre. Un verdict rendu sur une
population tronquee rend « aucun test en echec » la ou le gate est rouge.

Comme les autres moities de l'organe, il **recoit** ses lectures : il
n'appelle jamais `gh` lui-meme, il demande au module qu'on lui passe
(`lectures`) le flux JSON de l'API.
"""
from __future__ import annotations

#: Nombre de pages lues au plus. Une tete tres chargee (les PRs a plus de
#: cent check-runs ne sont pas rares : 132 mesurees sur #31701) tient en
#: deux pages ; la borne reste une garde, pas une prediction.
MAX_CHECK_RUN_PAGES = 10

#: Taille d'une page -- la maximum de l'API.
PAGE_SIZE = 100


def read_check_runs(lectures, sha: str) -> list[dict]:
    """Check-runs de la tete, pages lues jusqu'a la derniere.

    La lecture s'arrete sur une page **courte** : une page pleine signifie
    qu'il en reste peut-etre une autre. La population rendue est donc
    complete, ou la borne de pages est atteinte -- auquel cas l'appelant
    doit le dire plutot que de croire a une population entiere.
    """
    runs: list[dict] = []
    for page in range(1, MAX_CHECK_RUN_PAGES + 1):
        payload = lectures._gh_json(
            [f"repos/{lectures.REPO}/commits/{sha}/check-runs"
             f"?per_page={PAGE_SIZE}&page={page}"]
        )
        if not isinstance(payload, dict):
            raise RuntimeError("check-runs : reponse inattendue")
        lot = [run for run in (payload.get("check_runs") or [])
               if isinstance(run, dict)]
        runs.extend(lot)
        if len(lot) < PAGE_SIZE:
            break
    return runs
