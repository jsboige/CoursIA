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

RED = _pur.RED
REMEDES = _pur.REMEDES
parse_dwell = _pur.parse_dwell
parse_failing_tests = _pur.parse_failing_tests
parse_gate_checks = _pur.parse_gate_checks
parse_job_id = _pur.parse_job_id
parse_run_id = _pur.parse_run_id


def collect_red_legs(
    legs: dict[str, dict],
    read_log: Callable[[int], str],
) -> tuple[list[str], dict[str, list[dict]], list[dict]]:
    """Les jambes rouges de la PR, lues et decrites.

    :param legs: les derniers check-run par nom (de `fold_latest`).
    :param read_log: lecture du journal d'un job -- **injectee**, elle peut
        lever `RuntimeError` quand la lecture echoue.
    :returns: `(tests en echec, checks nommes par le gate, description des
        jambes rouges)`.
    """
    reds = {
        name: leg
        for name, leg in legs.items()
        if (leg.get("conclusion") or "").lower() in RED
    }

    pr_tests: list[str] = []
    pr_jobs: list[dict] = []
    pr_checks: dict[str, list[dict]] = {
        "failing": [],
        "timed_out": [],
        "unconcluded": [],
    }
    for name, leg in sorted(reds.items()):
        job_id = parse_job_id(leg.get("details_url") or "")
        run_id = parse_run_id(leg.get("details_url") or "")
        failing: list[str] = []
        log = ""
        log_error = ""
        checks: dict[str, list[dict]] = {
            "failing": [],
            "timed_out": [],
            "unconcluded": [],
        }
        if job_id:
            try:
                log = read_log(job_id)
            except RuntimeError as exc:
                # Une lecture qui echoue ne se lit PAS comme « rien » : la
                # jambe est muette, pas verte (revue Hermes de #32384,
                # 2026-12-16 : l'organe rendait « aucun test ni check en echec
                # releve » sur une PR qui portait deux jambes rouges).
                log = ""
                log_error = str(exc)
        else:
            log_error = "aucun identifiant de job dans l'URL du check-run"
        failing = parse_failing_tests(log)
        checks = parse_gate_checks(log)
        pr_tests.extend(failing)
        for key in pr_checks:
            pr_checks[key].extend(checks[key])
        dwell = parse_dwell(log)
        pr_jobs.append(
            {
                "name": name,
                "job_id": job_id,
                "run_id": run_id,
                "failing_tests": failing,
                "gate_checks": checks,
                "dwell": dwell,
                "journal_illisible": bool(log_error),
                "raison_illisible": log_error,
                "url": leg.get("details_url") or "",
            }
        )
    return pr_tests, pr_checks, pr_jobs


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
