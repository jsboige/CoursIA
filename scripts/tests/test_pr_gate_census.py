"""Temoins du recensement des runs du `PR gate` (#17397).

Le temoin doit couvrir les deux familles qu'un lecteur ne peut pas deduire
lui-meme :

1. **le classement** -- une conclusion pure devient une classe, et la classe
   dit ce qui MANQUE quand c'est un verdict muet ;
2. **la surface lue** -- le verdict se lit sur la **job**
   (`/actions/runs/<id>/jobs` -> `check_run_url`), jamais sur la liste des
   check-runs de la tete : le check-run d'un evenement `pull_request` est
   attache au SHA de fusion, et la liste de la tete ne le montre pas
   (mesure du 2026-12-20 : 8 runs sans verdict selon cette surface, tous
   pourvus d'un verdict complet sur la job).

Le faux positif a proteger : un verdict *present* mais non vide ne doit
jamais etre classe « muet », et un `STARVED` n'est pas un rouge de contenu.
"""

from __future__ import annotations

import pr_gate_census as census


def test_un_run_vert_est_classe_vert() -> None:
    assert census.classer("success", "PASS -- tout est settle") == census.VERT


def test_une_famine_de_parc_est_classe_starve() -> None:
    verdict = "STARVED -- every pending constituent is queued with no runner (pool saturated)"
    assert census.classer("cancelled", verdict) == census.STARVE


def test_un_runner_perdu_en_cours_de_route_est_classe_a_part() -> None:
    verdict = (
        'FAIL -- failing checks: Scripts Tests (CPU) (2) (failure, runner lost mid-step '
        'at "Run tests" -- the code was never measured: rerun the CHILD run)'
    )
    assert census.classer("failure", verdict) == census.RUNNER_PERDU


def test_le_plancher_dwell_est_classe_dwell() -> None:
    verdict = "DWELL -- tete du 2026-12-20T08:52:00Z, 9 min -- plancher 120 min"
    assert census.classer("failure", verdict) == census.DWELL


def test_le_defaut_du_gate_est_classe_a_part() -> None:
    verdict = "(aucune ligne de verdict [pr-gate] dans le log du run 1 -- defaut du gate lui-meme)"
    assert census.classer("failure", verdict) == census.DEFAUT_GATE


def test_un_resume_vide_est_un_verdict_muet() -> None:
    assert census.classer("failure", None) == census.VERDICT_ABSENT
    assert census.classer("failure", "   ") == census.VERDICT_ABSENT


def test_une_job_absente_est_un_verdict_muet() -> None:
    assert census.classer("failure", None, job_presente=False) == census.JOB_ABSENT


def test_un_verdict_qui_nome_les_rouges_est_un_rouge_nomme() -> None:
    verdict = "FAIL -- failing checks: reference (failure)"
    assert census.classer("failure", verdict) == census.ROUGE_NOMME


def test_les_classes_de_verdict_muet_sont_bien_deux() -> None:
    muets = {census.VERDICT_ABSENT, census.JOB_ABSENT}
    assert muets == set(census.CLASSES_VERDICT_MUET)


def _fake_fetch(carte: dict[str, dict]):
    def _fetch(url: str) -> dict:
        for cle, valeur in carte.items():
            if cle in url:
                return valeur
        raise AssertionError(f"URL inattendue dans le temoin : {url}")

    return _fetch


def test_le_recensement_ignore_les_runs_en_cours() -> None:
    carte = {
        "/actions/workflows/pr-gate.yml/runs": {
            "workflow_runs": [
                {"id": 1, "status": "in_progress", "conclusion": None, "head_sha": "aaa"},
                {"id": 2, "status": "completed", "conclusion": "failure", "head_sha": "bbb"},
            ]
        },
        "/actions/runs/2/jobs": {"jobs": []},
    }
    lignes = census.recenser(_fake_fetch(carte))
    assert [ligne["run_id"] for ligne in lignes] == [2]
    assert lignes[0]["classe"] == census.JOB_ABSENT


def test_le_verdict_se_lit_sur_le_check_run_de_la_job() -> None:
    carte = {
        "/actions/workflows/pr-gate.yml/runs": {
            "workflow_runs": [
                {"id": 7, "status": "completed", "conclusion": "cancelled", "head_sha": "ccc"}
            ]
        },
        "/actions/runs/7/jobs": {
            "jobs": [
                {"name": "PR gate", "conclusion": "cancelled", "check_run_url": "https://api/check-runs/1"}
            ]
        },
        "https://api/check-runs/1": {
            "name": "PR gate",
            "conclusion": "cancelled",
            "output": {"summary": "STARVED -- pool saturated"},
        },
    }
    lignes = census.recenser(_fake_fetch(carte))
    assert lignes[0]["classe"] == census.STARVE
    assert lignes[0]["verdict"].startswith("STARVED")


def test_une_job_sans_check_run_est_classee_sans_verdict() -> None:
    carte = {
        "/actions/workflows/pr-gate.yml/runs": {
            "workflow_runs": [
                {"id": 8, "status": "completed", "conclusion": "failure", "head_sha": "ddd"}
            ]
        },
        "/actions/runs/8/jobs": {
            "jobs": [{"name": "PR gate", "conclusion": "failure", "check_run_url": None}]
        },
    }
    lignes = census.recenser(_fake_fetch(carte))
    assert lignes[0]["classe"] == census.VERDICT_ABSENT


def test_le_rendu_nomme_les_effectifs_et_les_verdicts_muets() -> None:
    lignes = [
        {"run_id": 1, "classe": census.ROUGE_NOMME, "conclusion": "failure", "branche": "b", "verdict": "FAIL"},
        {"run_id": 2, "classe": census.VERDICT_ABSENT, "conclusion": "failure", "branche": "c", "verdict": ""},
    ]
    rendu = census._rendre(lignes)
    assert "verdicts muets : 1/2" in rendu
    assert "rouge_nomme=1" in rendu


def test_le_compteur_agrege_les_classes() -> None:
    lignes = [
        {"classe": census.STARVE},
        {"classe": census.STARVE},
        {"classe": census.VERT},
    ]
    assert census._compter(lignes) == {census.STARVE: 2, census.VERT: 1}
