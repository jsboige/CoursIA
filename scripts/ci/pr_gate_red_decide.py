#!/usr/bin/env python3
"""Les DECISIONS de l'organe `scripts/ci/classify_pr_gate_red.py`.

Ce module est une **moitie pure** de l'organe : il ne parle ni au reseau,
ni au disque, ni a l'horloge, ni au journal. Les lectures lui sont
**injectees** par l'organe (`read_log`, `evidence`) : le module ne lit rien
lui-meme, il ne fait que decider a partir de ce qu'on lui donne.

Deux decisions y vivent :

1. `collect_red_legs` -- quelles sont les **jambes rouges** de la PR, ce que
   leur journal dit (tests en echec, checks nommes, minuteur de DWELL) et si
   ce journal a pu etre lu.
2. `apply_replay` -- ce que le **rejeu local** sur la base change au verdict
   d'un test.

Pourquoi la scission (cible T7 de #26364) : sur `main`, l'organe mesurait
**742 lignes** sur le plafond des 800 (`scripts/tests/test_script_size_ratchet.py`),
sans marge. Les decisions y etaient melangees aux lectures. La scission les sort
dans un module pur : l'organe garde les **effets** (appels `gh`, rejeu local,
rapport, code de sortie), le module garde les **decisions** -- l'organe passe a
**683 lignes**, le module en fait 140.

Le module n'importe JAMAIS l'organe : la dependance va dans un seul sens.
"""

from __future__ import annotations

from typing import Callable

try:
    import pr_gate_red_classify as _pur
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import pr_gate_red_classify as _pur  # type: ignore[no-redef]

try:
    import pr_gate_red_jobs as _jobs
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import pr_gate_red_jobs as _jobs  # type: ignore[no-redef]

RED = _pur.RED
REMEDES = _pur.REMEDES


def collect_red_legs(
    legs: dict[str, dict],
    read_log: Callable[[int], str],
    read_job_payload: Callable[[int], dict],
) -> tuple[list[str], dict[str, list[dict]], list[dict], list[dict]]:
    """Decider quelles jambes de la PR decrire et collecter leurs preuves.

    La selection entre jambes rouges et annulees est une decision ; le module
    `pr_gate_red_jobs` lit les preuves (journaux, payloads) a partir des
    lectures injectees.

    :param legs: derniers check-runs par nom (de `fold_latest`).
    :param read_log: lecture injectee du journal d'un job.
    :param read_job_payload: lecture injectee de la charge utile d'un job.
    :returns: `(tests, checks, jambes rouges, annulations)`. Les annulations
        ne sont detaillees que si aucune jambe rouge n'existe, comme avant la
        fusion de la detection des payloads de jobs (#32802).
    """
    reds = {
        name: leg
        for name, leg in legs.items()
        if (leg.get("conclusion") or "").lower() in RED
    }
    cancelled = {
        name: leg
        for name, leg in legs.items()
        if (leg.get("conclusion") or "").lower() == "cancelled"
    }
    tests, jobs, checks = _jobs.collect_red_legs(
        reds, read_log, read_job_payload
    )
    cancelled_logs = (
        _jobs.collect_cancelled_logs(cancelled, read_log) if not jobs else []
    )
    return tests, checks, jobs, cancelled_logs


def apply_replay(classification: list[dict], replay: dict[str, list[str]]) -> None:
    """Ce que le rejeu sur la base change au verdict d'un test.

    Le rejeu est **presomptif** : il ne dit pas qu'un test echoue, il dit
    qu'un test echoue **deja sans la PR**. Un test dont le rejeu reproduit
    l'echec devient `herite_de_la_base` ; un test candidat dont le rejeu ne
    reproduit rien voit sa raison changee.

    La modification est faite **en place** sur les lignes de classement.
    """
    for row in classification:
        if row["verdict"] == "herite_de_la_base":
            continue
        if row.get("kind") != "test":
            # Un check n'a pas de fichier de test a rejouer : le rejeu ne
            # peut rien dire de lui (il est tranche par la lecture du gate).
            continue
        base_failures = replay.get(row["test"].split("::", 1)[0], [])
        if row["test"] in base_failures:
            row["verdict"] = "herite_de_la_base"
            row["raison"] = "le rejeu sur la base reproduit le meme echec"
            row["remede"] = REMEDES["herite_de_la_base"]
        elif row["verdict"] == "candidat_introduit_par_la_pr":
            row["raison"] = (
                "le rejeu sur la base ne reproduit pas l'echec : le test "
                "echoue seulement avec la PR"
            )
