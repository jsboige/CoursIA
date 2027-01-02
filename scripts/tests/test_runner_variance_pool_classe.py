#!/usr/bin/env python3
"""Le pool de reference de la garde de variance est la FLOTTE self-hosted (#35030).

Ce que le temoin prouve
------------------------
La garde signalait un runner quand le **meme job** y depasse 3x la mediane du
pool, au moins 2 fois en 24 h. Le pool, lui, melangeait deux classes de
runners : les runners **GitHub-hosted** (rapides, 0,63 min sur le cas mesure)
et les runners **self-hosted** de la flotte (2,13 min). La mediane du melange
etait celle de la classe hosted ; un runner de la flotte a 2,13 min y
parvenait a 3,38 fois la mediane. Le signal designait alors **la classe du
runner**, pas un hote lent.

Le cas est reel, pas illustre : le log glissant de la branche de donnees
`data/runner-variance-guard` (fichier `runner-variance-log.json`, entrees du
29/12 21:54Z au 30/12 20:28Z) compte **sept runners sur quatre hotes
distincts** (`po-2028-linux-docker-{1,2,3}`, `po-2023-linux-docker-1`,
`po-2027-linux-docker-{1,5}`, `po-2025-linux-docker-1`), tous en
`conclusion: success`, sur deux cles de job.

Ce que le correctif change
---------------------------
- le pool et le numerateur sont restreints a la flotte **self-hosted** ; un
  runner hosted n'est ni le sujet de la garde ni son comparateur ;
- chaque instance lente porte la REGLE DE POOL qui l'a produite
  (`pool_rule`) : les instances deja ecrites sous l'ancienne regle melangee
  sont ecartees a l'evaluation, comme le sont celles d'une cle exclue ;
- la classe d'un runner se lit sur son label `self-hosted`, et sur son nom en
  repli (`GitHub Actions N` = hosted).

Le temoin echoue sur `origin/main` : le module n'y expose ni `POOL_RULE` ni
`runner_class`, et le pool melange y signale encore le runner de la flotte.
"""

from __future__ import annotations

import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# Le module vit dans scripts/ci (convention scripts/tests : cf
# test_runner_variance_decision.py ; scripts-tests.yml collecte
# scripts/tests, pas scripts/ci).
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

# Import DEFENDU : sur `origin/main`, le module n'expose ni `POOL_RULE` ni
# `runner_class`. Un import nu echouerait a la COLLECTION (erreur de
# collecte, sans aucun temoin lu) ; ici l'echec devient un temoin qui echoue
# avec la cause sous les yeux.
IMPORT_ERROR = ""
try:
    import runner_variance_decision  # noqa: F401,E402
    from runner_variance_decision import (  # noqa: E402
        POOL_RULE,
        evaluate_signals,
        find_slow_instances,
        runner_class,
    )
except Exception as exc:  # pragma: no cover -- chemin "avant le correctif"
    IMPORT_ERROR = f"{type(exc).__name__}: {exc}"
    POOL_RULE = ""
    evaluate_signals = None  # type: ignore[assignment]
    find_slow_instances = None  # type: ignore[assignment]
    runner_class = None  # type: ignore[assignment]

BASE = datetime(2026, 12, 30, 20, 0, 0, tzinfo=timezone.utc)


def _job(name: str, runner: str | None, minutes: float,
         conclusion: str = "success") -> dict:
    started = BASE
    return {
        "name": name,
        "status": "completed",
        "conclusion": conclusion,
        "started_at": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "completed_at": (started + timedelta(minutes=minutes)).strftime(
            "%Y-%m-%dT%H:%M:%SZ"),
        "runner_name": runner,
    }


# --- Le pool de reference : la flotte self-hosted (#35030) ------------------
#
# Le cas reel : la garde comparait une instance self-hosted a la mediane
# d'un pool ou les runners GitHub-hosted etaient majoritaires. Le signal
# designait alors la CLASSE de runner, pas un hote lent : sept runners sur
# quatre hotes distincts, tous en `conclusion: success` (log glissant de la
# branche `data/runner-variance-guard`, 29/12 21:54Z -> 30/12 20:28Z).


def _job_de_classe(name: str, runner: str, minutes: float,
                   classe: str, conclusion: str = "success") -> dict:
    """Un job dont le runner porte sa classe (label `self-hosted`)."""
    job = _job(name, runner, minutes, conclusion)
    job["labels"] = (["self-hosted", "linux", "x64"] if classe == "self-hosted"
                     else ["ubuntu-latest"])
    return job


def _fenetre_mixte(minutes_hosted: float = 0.63,
                   minutes_self_hosted: float = 2.13,
                   hosted: int = 6, self_hosted: int = 4,
                   runner_lent: str | None = None,
                   minutes_lent: float = 6.5) -> dict:
    """Le pool MIXTE du cas #35030 : hosted rapide + self-hosted plus long.

    La mediane du pool melange est celle des instances hosted (0,63 min) ;
    2,13 / 0,63 = 3,38 franchit le seuil de 3x. C'est ce que la garde a
    produit sur sept runners de quatre hotes.
    """
    jobs = []
    for index in range(hosted):
        jobs.append(_job_de_classe("Always-on guards -- edited",
                                   f"GitHub Actions {index}", minutes_hosted,
                                   "hosted"))
    for index in range(self_hosted):
        jobs.append(_job_de_classe("Always-on guards -- edited",
                                   f"myia-po-2028-linux-docker-{index}",
                                   minutes_self_hosted, "self-hosted"))
    if runner_lent is not None:
        for _ in range(2):
            jobs.append(_job_de_classe("Always-on guards -- edited",
                                       runner_lent, minutes_lent,
                                       "self-hosted"))
    return {"name": "Always-on guards -- edited", "jobs": jobs}


def test_le_module_expose_la_regle_de_pool():
    """TEMOIN D'ENTREE : sans la regle de pool, aucun des autres temoins n'a de sens."""
    assert IMPORT_ERROR == "", f"import impossible : {IMPORT_ERROR}"
    assert POOL_RULE == "self-hosted-only/v2"


def test_le_pool_melange_ne_signale_plus_le_runner_de_la_flotte():
    """Le cas #35030 : la mediane melangee designait la classe, pas l'hote."""
    assert find_slow_instances([_fenetre_mixte()]) == {}


def test_un_runner_vraiment_lent_reste_signale():
    """Le pool change de population, pas la capacite a voir un hote lent.

    Un runner de la flotte a 6,5 min contre une mediane self-hosted de
    2,13 min, c'est 3,05 fois : le signal doit toujours exister.
    """
    lent = find_slow_instances([
        _fenetre_mixte(runner_lent="myia-po-2028-linux-docker-3")])
    assert list(lent) == ["myia-po-2028-linux-docker-3"]
    instances = lent["myia-po-2028-linux-docker-3"]
    assert len(instances) == 2
    assert abs(instances[0]["pool_median_minutes"] - 2.13) < 0.02
    assert instances[0]["ratio"] > 3.0


def test_un_runner_hosted_n_est_jamais_signale():
    """Un runner GitHub-hosted n'est ni le sujet de la garde ni son comparateur."""
    fenetre = _fenetre_mixte(hosted=6, self_hosted=4)
    fenetre["jobs"].append(
        _job_de_classe("Always-on guards -- edited", "GitHub Actions 99",
                       12.0, "hosted"))
    assert find_slow_instances([fenetre]) == {}


def test_une_instance_ecrite_sous_une_regle_ancienne_est_ecartee():
    """Le log deja ecrit porte des instances comparees a un pool melange.

    Elles sont ecartees a l'evaluation, comme le sont celles d'une cle
    exclue : la garde cesse de les signaler des le deploiement, pas
    seulement ne plus en produire.
    """
    log = [{
        "ts": "2026-12-30T20:28:55Z",
        "runners": {
            "myia-po-2028-linux-docker-3": {
                "host": "myia-po-2028-linux-docker",
                "slow": [
                    {"job": "Always-on guards -- edited :: metadata + body",
                     "duration_minutes": 2.13, "pool_median_minutes": 0.63,
                     "ratio": 3.38, "conclusion": "success"},
                    {"job": "Always-on guards -- edited :: metadata + body",
                     "duration_minutes": 2.03, "pool_median_minutes": 0.63,
                     "ratio": 3.21, "conclusion": "success"},
                ],
            },
        },
    }]
    assert evaluate_signals(log) == []
    # Des que les instances portent la regle courante, elles comptent.
    for instance in log[0]["runners"]["myia-po-2028-linux-docker-3"]["slow"]:
        instance["pool_rule"] = POOL_RULE
    signals = evaluate_signals(log)
    assert len(signals) == 1
    assert signals[0]["runner"] == "myia-po-2028-linux-docker-3"
    assert signals[0]["hit_count"] == 2


def test_la_classe_se_lit_sur_le_label_puis_sur_le_nom():
    """Le label `self-hosted` d'abord ; le nom du runner en repli."""
    assert runner_class(_job_de_classe("CI", "myia-ai-01-linux-docker-3",
                                       1.0, "self-hosted")) == "self-hosted"
    assert runner_class(_job_de_classe("CI", "GitHub Actions 12", 1.0,
                                       "hosted")) == "hosted"
    # Sans labels : le nom tranche (les runners GitHub-hostes s'appellent
    # `GitHub Actions N`, ceux de la flotte portent un nom de famille).
    assert runner_class({"runner_name": "GitHub Actions 12"}) == "hosted"
    assert runner_class({"runner_name": "myia-ai-01-linux-docker-3"}) == "self-hosted"
