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

La troncature a la **borne** est **declaree** : au-dela de la borne de
pages, ou des que `total_count` annonce plus de check-runs que lus, la
lecture leve `PopulationTronquee` en portant les check-runs lus. Sans cette
declaration, la lecture rendait les dix pages et se taisait -- une
population partielle se lisait comme une population entiere, et le silence
des pages non lues comme « aucune jambe rouge » (revue du coordinateur sur
#32409, 2026-12-17).
"""
from __future__ import annotations

#: Nombre de pages lues au plus. Une tete tres chargee (les PRs a plus de
#: cent check-runs ne sont pas rares : 132 mesurees sur #31701) tient en
#: deux pages ; la borne reste une garde, pas une prediction.
MAX_CHECK_RUN_PAGES = 10

#: Taille d'une page -- la maximum de l'API.
PAGE_SIZE = 100


class PopulationTronquee(RuntimeError):
    """La population des check-runs n'a pas pu etre lue entierement.

    L'exception porte les check-runs **lus** : l'organe peut les classer,
    mais il doit dire que la population est incomplete -- sinon il rendrait
    une population partielle comme si elle etait entiere, et le silence des
    pages non lues se lirait comme « aucune jambe rouge » (revue du
    coordinateur sur #32409, 2026-12-17 : « retourne silencieusement les dix
    pages meme si total_count indique une suite »).
    """

    def __init__(
        self,
        sha: str,
        runs: list[dict],
        lues: int,
        total: int | None,
        pages: int,
    ) -> None:
        super().__init__(
            f"tete {sha[:12]} : population des check-runs tronquee -- "
            f"{lues} check-runs lus sur "
            f"{total if total is not None else '?'}, {pages} pages"
        )
        self.sha = sha
        self.runs = runs
        self.lues = lues
        self.total = total
        self.pages = pages


def read_check_runs(lectures, sha: str) -> list[dict]:
    """Check-runs de la tete, pages lues jusqu'a la derniere.

    La lecture s'arrete sur une page **courte** : une page pleine signifie
    qu'il en reste peut-etre une autre. La population rendue est donc
    complete, ou la lecture est **declaree** tronquee : au-dela de la borne
    de pages, ou des que `total_count` annonce plus de check-runs que lus,
    `PopulationTronquee` est levee en portant les check-runs lus. Une
    population tronquee ne se lit pas comme une population entiere : les
    check-runs non lus peuvent porter le rouge (revue du coordinateur sur
    #32409, 2026-12-17 : la lecture rendait les dix pages et se taisait, meme
    quand `total_count` indiquait une suite).
    """
    runs: list[dict] = []
    total: int | None = None
    pages = 0
    for page in range(1, MAX_CHECK_RUN_PAGES + 1):
        payload = lectures._gh_json(
            [f"repos/{lectures.REPO}/commits/{sha}/check-runs"
             f"?per_page={PAGE_SIZE}&page={page}"]
        )
        if not isinstance(payload, dict):
            raise RuntimeError("check-runs : reponse inattendue")
        pages = page
        if total is None:
            # `total_count` est le total de la tete : il dit s'il reste une
            # suite, et l'ignore rendait la troncature muette.
            raw = payload.get("total_count")
            total = raw if isinstance(raw, int) else None
        lot = [run for run in (payload.get("check_runs") or [])
               if isinstance(run, dict)]
        runs.extend(lot)
        if total is not None and len(runs) >= total:
            break  # l'API dit combien il y en a : la population est complete
        if len(lot) < PAGE_SIZE:
            break  # page partielle : c'etait la derniere
    else:
        # La borne de pages est atteinte sur une page pleine : la suite
        # existe, elle n'a pas ete lue.
        raise PopulationTronquee(sha, runs, len(runs), total, pages)
    if total is not None and len(runs) < total:
        # L'API annonce plus de check-runs que lus : la population est
        # incomplete, meme si la borne de pages n'est pas atteinte.
        raise PopulationTronquee(sha, runs, len(runs), total, pages)
    return runs
