#!/usr/bin/env python3
"""Temoin du contrat de la garde de variance : UN MEME job, deux fois (#33193).

L'arbitrage c.5916600342 (point 4) : « un runner est signale quand un
**meme job** y depasse 3x la mediane du pool pour ce job, au moins **2 fois
sur 24 h** ». Les instances se cumulent donc par CLE DE JOB
(`workflow :: job`), comme la mediane dont on les compare.

Ce temoin porte la CONTRASTE du calcul, pas sa reimplementation : il
echoue sur `origin/main` (le compte y cumule les hits par runner) et passe
apres le correctif. Les deux faux positifs qu'il decrit sont reels : ils
ont ete ouverts le 2026-12-20T09:47Z sur des hotes d'autres lanes
(#33167, #33168), pour des runners lents UNE fois par job.

La fixture `ENTREES_REELLES` est l'entree du 2026-12-20T09:43:27Z du log
glissant de la branche de donnees `data/runner-variance-guard` (fichier
`runner-variance-log.json`, 5 entrees lues le 2026-12-20) -- elle est
recopie telle quelle, c'est elle qui a produit les deux signaux.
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

import runner_variance_decision  # noqa: E402
from runner_variance_decision import (  # noqa: E402
    POOL_RULE,
    decide,
    evaluate_signals,
    find_slow_instances,
    render_issue_body,
    render_log_document,
)

NOW = datetime(2026, 12, 20, 10, 0, 0, tzinfo=timezone.utc)


def _host_of(runner_name: object) -> str | None:
    """Derivation d'hote de test : meme convention que l'organe de mesure."""
    if not isinstance(runner_name, str) or not runner_name:
        return None
    head, sep, tail = runner_name.rpartition("-")
    if sep and head and tail.isdigit():
        return head
    return None


def _hit(job: str, minutes: float, median: float) -> dict:
    """Une instance lente : un job, sa duree et la mediane du pool.

    Elle porte la REGLE DE POOL qui l'a produite : une instance mesuree sous
    une regle ancienne (comparaison a un pool melange hosted + self-hosted)
    est ecartee a l'evaluation, comme une instance d'une cle exclue.
    """
    return {
        "job": job,
        "duration_minutes": minutes,
        "pool_median_minutes": median,
        "ratio": round(minutes / median, 2),
        "conclusion": "success",
        "pool_rule": POOL_RULE,
    }


def _entree(ts: str, runner: str, host: str, hits: list[dict]) -> dict:
    """Une entree de log : un runner, son hote, ses instances lentes."""
    return {
        "ts": ts,
        "runners": {runner: {"host": host, "slow": hits}},
    }


#: L'entree reelle du 2026-12-20T09:43:27Z (log glissant de la branche de
#: donnees `data/runner-variance-guard`), recopiée VERBATIM (les ratios
#: d'origine sont conserves : ils sont calcules sur des durees non
#: arrondies, un ratio reconstruit differerait).
ENTREES_REELLES = [
    {
        "ts": "2026-12-20T09:43:27.836135Z",
        "runners": {
            "myia-po-2027-linux-docker-2": {
                "host": "myia-po-2027-linux-docker",
                "slow": [
                    {
                        "job": "Notebook Math Render :: math-render",
                        "duration_minutes": 2.15,
                        "pool_median_minutes": 0.62,
                        "ratio": 3.49,
                        "conclusion": "success",
                    },
                    {
                        "job": "Twin Parity Check :: Twin parity audit (#8057)",
                        "duration_minutes": 20.3,
                        "pool_median_minutes": 4.8,
                        "ratio": 4.23,
                        "conclusion": "cancelled",
                    },
                    {
                        "job": "pyodide-census-freshness :: Pyodide census "
                               "freshness (read-only, advisory)",
                        "duration_minutes": 12.0,
                        "pool_median_minutes": 1.61,
                        "ratio": 7.46,
                        "conclusion": "success",
                    },
                ],
            },
            "myia-po-2027-linux-docker-5": {
                "host": "myia-po-2027-linux-docker",
                "slow": [
                    {
                        "job": "Validation Matrix :: validate",
                        "duration_minutes": 2.13,
                        "pool_median_minutes": 0.61,
                        "ratio": 3.51,
                        "conclusion": "success",
                    },
                    {
                        "job": "Twin alignment advisory :: Twin alignment "
                               "advisory (label, non-blocking)",
                        "duration_minutes": 2.85,
                        "pool_median_minutes": 0.65,
                        "ratio": 4.38,
                        "conclusion": "success",
                    },
                ],
            },
        },
    },
]


# --- Le contrat : le compte se fait par cle de job -------------------------


def test_deux_hits_sur_deux_jobs_differents_ne_signalent_pas():
    """Lent sur deux jobs differents, une fois chacun : ce n'est pas un signal.

    Le contrat c.5916600342 (point 4) compte les instances d'un MEME job.
    Deux jobs differents disent que le runner a ete lent sur deux jobs --
    la normalite d'un runner partage.
    """
    log = [_entree("2026-12-20T09:00:00Z", "runner-1", "host-1", [
        _hit("CI :: tests", 7.0, 2.0),
        _hit("CI :: lint", 9.0, 2.0),
    ])]
    assert evaluate_signals(log) == []


def test_deux_hits_sur_le_meme_job_signalent_le_runner():
    """Le meme job, deux fois : le signal est la, avec son compte."""
    log = [_entree("2026-12-20T09:00:00Z", "runner-1", "host-1", [
        _hit("CI :: tests", 7.0, 2.0),
        _hit("CI :: tests", 8.0, 2.0),
    ])]
    signals = evaluate_signals(log)
    assert len(signals) == 1
    assert signals[0]["runner"] == "runner-1"
    assert signals[0]["host"] == "host-1"
    assert signals[0]["hit_count"] == 2
    assert signals[0]["job_counts"] == {"CI :: tests": 2}


def test_le_compte_vient_du_meme_job_et_non_du_total_des_instances():
    """Trois instances sur un job, une sur un autre : le compte est 3, pas 4.

    Un total melangerait des jobs et afficherait « 4 fois » la ou le
    contrat dit « 2 fois sur un meme job ».
    """
    log = [_entree("2026-12-20T09:00:00Z", "runner-1", "host-1", [
        _hit("CI :: tests", 7.0, 2.0),
        _hit("CI :: tests", 8.0, 2.0),
        _hit("CI :: tests", 9.0, 2.0),
        _hit("CI :: lint", 9.0, 2.0),
    ])]
    signals = evaluate_signals(log)
    assert len(signals) == 1
    assert signals[0]["hit_count"] == 3
    assert signals[0]["job_counts"] == {"CI :: tests": 3}
    # L'instance du job qui n'a pas franchi le seuil ne fait pas partie
    # de la preuve du signal.
    assert [hit["job"] for hit in signals[0]["hits"]] == ["CI :: tests"] * 3


# --- Le cas reel : les deux faux positifs du 2026-12-20 --------------------


def test_le_log_reel_du_2026_12_20_ne_signale_plus_ces_deux_runners():
    """Les deux runners de l'entree reelle : aucune cle n'a deux instances.

    C'est l'entree qui a produit #33167 et #33168 le 2026-12-20T09:47Z.
    """
    signals = evaluate_signals(ENTREES_REELLES)
    assert signals == []


def test_la_decision_n_ouvre_plus_d_issue_pour_ces_deux_runners():
    """Le chemin complet : plus d'issue, plus de commentaire, plus de signal."""
    document = render_log_document(ENTREES_REELLES, {
        "myia-po-2027-linux-docker-2": 3,
        "myia-po-2027-linux-docker-5": 2,
    })
    verdict = decide([], document, NOW, _host_of)
    assert verdict["signals"] == []
    assert verdict["issues"] == []
    assert verdict["comments"] == []
    # L'ecriture du log n'est pas perdue : le log vieilli reste ecrit.
    assert verdict["log_entries"] == 2


def test_le_cas_32806_pr_gate_est_hors_du_perimetre_de_la_garde():
    """Le cas #32806 : deux instances de `PR gate :: PR gate` ne sont PLUS un signal.

    Ce temoin fixait l'ancien perimetre. La cle `PR gate :: PR gate` est un job
    d'ORCHESTRATION -- le job `gate:` attend que les jambes constitutives se
    terminent -- : sa duree est une attente de file, pas un temps de calcul
    (arbitrage du coordinateur sur #33777, 2026-12-22T19:42Z). Le seuil ne
    change pas (3x, 2 hits, 24 h) ; le PERIMETRE du comparatif, si.
    """
    log = [_entree("2026-12-18T07:10:00Z", "myia-ai-01-linux-waiter-5",
                   "myia-ai-01-linux-waiter", [
                       _hit("PR gate :: PR gate", 22.4, 1.83),
                       _hit("PR gate :: PR gate", 31.7, 1.83),
                   ])]
    assert evaluate_signals(log) == []


def test_le_meme_cas_sur_un_job_compare_reste_signale():
    """La meme forme, sur un job que la garde compare : le signal reste.

    L'exclusion ne doit pas eteindre les signaux que le contrat couvre : elle
    porte sur la CLE exclue, pas sur le runner, ni sur le job voisin.
    """
    log = [_entree("2026-12-18T07:10:00Z", "myia-ai-01-linux-waiter-5",
                   "myia-ai-01-linux-waiter", [
                       _hit("CI :: tests", 22.4, 1.83),
                       _hit("CI :: tests", 31.7, 1.83),
                   ])]
    signals = evaluate_signals(log)
    assert len(signals) == 1
    assert signals[0]["runner"] == "myia-ai-01-linux-waiter-5"
    assert signals[0]["hit_count"] == 2
    assert signals[0]["job_counts"] == {"CI :: tests": 2}


# --- Le rendu : le corps dit le job qui a franchi le seuil ----------------


def test_le_rendu_dit_le_job_qui_a_franchi_le_seuil():
    """Le corps de l'issue nomme la cle de job et le compte de CE job."""
    log = [_entree("2026-12-20T09:00:00Z", "runner-1", "host-1", [
        _hit("CI :: tests", 7.0, 2.0),
        _hit("CI :: tests", 8.0, 2.0),
    ])]
    signal = evaluate_signals(log)[0]
    body = render_issue_body(signal)
    assert "## SIGNAL runner-1 (hote host-1)" in body
    assert "2 instance(s) sur un MEME job" in body
    assert "`CI :: tests`" in body


# --- Le perimetre du comparatif : `PR gate` est un job d'orchestration ------


def _pr_gate_run(runner: str, minutes: float) -> dict:
    """Un run `PR gate` et son job `PR gate` : la cle `PR gate :: PR gate`."""
    started = datetime(2026, 12, 22, 9, 0, 0, tzinfo=timezone.utc)
    return {
        "name": "PR gate",
        "jobs": [{
            "name": "PR gate",
            "status": "completed",
            "conclusion": "cancelled",
            "started_at": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "completed_at": (started + timedelta(minutes=minutes)).strftime(
                "%Y-%m-%dT%H:%M:%SZ"),
            "runner_name": runner,
        }],
    }


#: La fenetre mesuree du 2026-12-22 (log glissant `data/runner-variance-guard`) :
#: un pool de `PR gate` a mediane ~3,35 min, et deux instances a 20,3 et 31,8 min
#: sur le MEME runner -- les deux qui produisaient le signal de #33777. Toutes
#: les instances sont en `cancelled` : le job de garde s'auto-annule en
#: STARVED quand la file de runners deborde (#13510, #27768).
FENETRE_PR_GATE = [
    _pr_gate_run("myia-ai-01-linux-waiter-1", 1.9),
    _pr_gate_run("myia-ai-01-linux-waiter-2", 2.2),
    _pr_gate_run("myia-ai-01-linux-waiter-3", 2.5),
    _pr_gate_run("myia-ai-01-linux-waiter-4", 3.0),
    _pr_gate_run("myia-ai-01-linux-waiter-6", 3.7),
    _pr_gate_run("myia-ai-01-linux-waiter-7", 4.0),
    _pr_gate_run("myia-ai-01-linux-waiter-8", 20.3),
    _pr_gate_run("myia-ai-01-linux-waiter-8", 31.8),
]


def test_la_cle_exclue_est_bien_celle_du_job_de_garde():
    """La cle exclue est `PR gate :: PR gate` -- workflow ET job, pas le job seul.

    Le nom du job ne suffit pas : la cle porte le workflow, parce que c'est
    elle que la mediane du pool partage.
    """
    assert runner_variance_decision.EXCLUDED_JOB_KEYS == frozenset(
        {"PR gate :: PR gate"})


def test_la_fixture_pr_gate_signalerait_sans_l_exclusion(monkeypatch):
    """LE TEMOIN : sans l'exclusion, cette fenetre produit bien le signal.

    C'est la contre-mesure du temoin suivant : la fixture est celle qui
    produisait le signal de #33777, et elle le reproduit quand on retire
    l'exclusion. Sans cette contre-mesure, le temoin suivant pourrait passer
    pour la mauvaise raison (une fixture qui n'aurait jamais signale).
    """
    monkeypatch.setattr(runner_variance_decision, "EXCLUDED_JOB_KEYS",
                        frozenset(), raising=False)
    lente = find_slow_instances(FENETRE_PR_GATE)
    assert "myia-ai-01-linux-waiter-8" in lente
    assert len(lente["myia-ai-01-linux-waiter-8"]) == 2
    verdict = decide(FENETRE_PR_GATE, "", NOW, _host_of)
    assert len(verdict["signals"]) == 1
    assert verdict["signals"][0]["hit_count"] == 2
    assert verdict["signals"][0]["job_counts"] == {"PR gate :: PR gate": 2}


def test_le_job_pr_gate_n_est_plus_compare():
    """La cle exclue n'entre ni au numerateur ni au pool : plus aucun signal.

    La duree du job de garde est une ATTENTE (les jambes constitutives
    doivent finir), pas un temps de calcul : la comparer a la mediane du pool
    classe des runners par nombre de tirages, pas par vitesse.
    """
    assert find_slow_instances(FENETRE_PR_GATE) == {}
    verdict = decide(FENETRE_PR_GATE, "", NOW, _host_of)
    assert verdict["signals"] == []
    assert verdict["issues"] == []
    assert verdict["window_slow_runners"] == []


def test_le_log_glissant_deja_ecrit_ne_signale_plus_pr_gate():
    """Les entrees DEJA ecrites dans le log sont ecartees aussi.

    Sans cela, la garde continuerait de signaler `PR gate` pendant toute la
    fenetre de 24 h qui suit le deploiement : le log porte les instances
    collectees avant l'exclusion.
    """
    log = [_entree("2026-12-22T09:00:00Z", "myia-ai-01-linux-waiter-8",
                   "myia-ai-01-linux-waiter", [
                       _hit("PR gate :: PR gate", 20.3, 3.35),
                       _hit("PR gate :: PR gate", 31.8, 3.35),
                   ])]
    assert evaluate_signals(log) == []


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
