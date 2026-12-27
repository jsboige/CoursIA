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
    """Applique uniquement les conclusions appuyees par le rejeu."""
    preuves = getattr(replay, "preuves", {})
    for row in classification:
        if row["verdict"] == "herite_de_la_base" or row.get("kind") != "test":
            continue
        nodeid = row["test"]
        fichier = nodeid.split("::", 1)[0]
        preuve = preuves.get(fichier, {})
        if not preuve.get("erreur") and nodeid in replay.get(fichier, []):
            row["verdict"] = "herite_de_la_base"
            row["raison"] = "le rejeu sur la base reproduit le meme echec"
            row["remede"] = REMEDES["herite_de_la_base"]
            continue
        rapports = preuve.get("rapports")
        phases = rapports.get(nodeid, []) if isinstance(rapports, dict) else []
        # Une execution complete exige exactement une phase de chaque type.
        if not preuve.get("erreur") and phases == [
            ["setup", "passed", False],
            ["call", "passed", False],
            ["teardown", "passed", False],
        ]:
            row["verdict"] = "candidat_introduit_par_la_pr"
            row["raison"] = "le rejeu sur la base a execute le test entierement avec succes"
            row["remede"] = REMEDES["candidat_introduit_par_la_pr"]
            continue
        row["verdict"] = "inconnu"
        if preuve.get("erreur"):
            motif = preuve["erreur"]
        elif not isinstance(rapports, dict):
            motif = "preuve du rejeu indisponible"
        elif nodeid not in rapports:
            motif = "identifiant absent du rejeu"
        elif any(p == ["call", "passed", True] for p in phases):
            motif = "succes inattendu du corps du test (XPASS non strict) lors du rejeu"
        elif any(p == ["call", "failed", True] for p in phases):
            motif = "succes inattendu du corps du test (XPASS strict) lors du rejeu"
        elif any(p[2] for p in phases):
            motif = "echec attendu (XFAIL) lors du rejeu"
        elif any(p[1] == "skipped" for p in phases):
            motif = "test ignore lors du rejeu"
        elif any(p[0] != "call" and p[1] == "failed" for p in phases):
            motif = "erreur de fixture lors du rejeu"
        else:
            motif = "preuve du rejeu incomplete ou ambigue"
        row["raison"] = motif
        row["remede"] = "Verifier le rejeu sur la base et ses journaux, puis relancer le test concerne."
