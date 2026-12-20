"""Tests des DECISIONS de l'organe `classify_pr_gate_red.py`
(`pr_gate_red_decide.py`).

Le module extrait est **pur** : les lectures lui sont injectees. Ces tests
sont les temoins de la scission (cible T7 de #26364) -- ils prouvent que le
module decide sur ce qu'on lui donne, sans jamais lire lui-meme, et que les
deux decisions qu'il porte (les jambes rouges de la PR, l'effet du rejeu
local) gardent exactement le comportement de l'organe d'avant.

Le temoin le plus fort n'est pas ici : c'est la **sortie JSON de l'organe**,
identique octet pour octet avant et apres sur trois PRs reelles au rouge
(mesure du 2026-12-17, corps de la PR #32409).
"""

import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
MODULE = HERE / "pr_gate_red_decide.py"

sys.path.insert(0, str(HERE))
import pr_gate_red_decide as decide  # noqa: E402


def _leg(name: str, conclusion: str = "failure", job_id: int | None = 1) -> dict:
    """Un check-run : son URL porte le run et le job (comme sur GitHub)."""
    url = "https://github.com/jsboige/CoursIA/actions/runs/42/job/%s" % job_id
    if job_id is None:
        url = "https://github.com/jsboige/CoursIA/runs/4242"
    return {"name": name, "conclusion": conclusion, "details_url": url}


# --------------------------------------------------------------------------
# collect_red_legs
# --------------------------------------------------------------------------
def test_une_jambe_rouge_porte_ses_tests_et_ses_checks():
    log = (
        "FAILED scripts/ci/tests/test_x.py::test_y\n"
        "failing checks: testpaths vs CI coverage (failure, 47m29s)\n"
    )

    def read_log(job_id: int) -> str:
        assert job_id == 7
        return log

    legs = {"PR gate": _leg("PR gate", job_id=7)}
    tests, checks, jobs, cancelled = decide.collect_red_legs(
        legs, read_log, lambda job_id: {"steps": []}
    )

    assert tests == ["scripts/ci/tests/test_x.py::test_y"]
    assert [c["name"] for c in checks["failing"]] == ["testpaths vs CI coverage"]
    assert len(jobs) == 1
    assert cancelled == []
    job = jobs[0]
    assert job["name"] == "PR gate"
    assert job["job_id"] == 7
    assert job["run_id"] == 42
    assert job["journal_illisible"] is False
    assert job["raison_illisible"] == ""


def test_un_journal_illisible_ne_se_lit_pas_comme_une_absence():
    """Une lecture qui echoue rend la jambe muette, pas verte."""

    def read_log(job_id: int) -> str:
        raise RuntimeError("journal introuvable")

    legs = {"PR gate": _leg("PR gate", job_id=7)}
    tests, checks, jobs, cancelled = decide.collect_red_legs(
        legs, read_log, lambda job_id: {"steps": []}
    )

    assert tests == []
    assert checks["failing"] == []
    assert cancelled == []
    assert jobs[0]["journal_illisible"] is True
    assert "journal introuvable" in jobs[0]["raison_illisible"]


def test_une_jambe_sans_identifiant_de_job_le_dit():
    legs = {"testpaths vs CI coverage": _leg("testpaths vs CI coverage", job_id=None)}
    _tests, _checks, jobs, cancelled = decide.collect_red_legs(
        legs, lambda job_id: "", lambda job_id: {"steps": []}
    )
    assert cancelled == []
    assert jobs[0]["journal_illisible"] is True
    assert jobs[0]["raison_illisible"] == (
        "aucun identifiant de job dans l'URL du check-run"
    )


def test_une_legende_verte_ne_produit_pas_de_jambe_rouge():
    legs = {
        "PR gate": _leg("PR gate", conclusion="success"),
        "CI": _leg("CI", conclusion="neutral"),
    }
    tests, checks, jobs, cancelled = decide.collect_red_legs(
        legs, lambda job_id: "", lambda job_id: {"steps": []}
    )
    assert tests == []
    assert checks == {"failing": [], "timed_out": [], "unconcluded": []}
    assert jobs == []
    assert cancelled == []


def test_le_minuteur_de_dwell_est_relu_dans_la_jambe():
    log = (
        "##[error][pr-gate] DWELL -- tete du 2026-12-17T20:07:42Z, 28 min "
        "-- plancher 120 min, reste 92 min\n"
    )

    legs = {"PR gate": _leg("PR gate")}
    _tests, _checks, jobs, _cancelled = decide.collect_red_legs(
        legs, lambda job_id: log, lambda job_id: {"steps": []}
    )
    assert jobs[0]["dwell"]


def test_une_annulation_sans_rouge_est_nommee_avec_son_journal():
    log = "STARVED -- constituents still pending, nothing red"
    legs = {"PR gate": _leg("PR gate", conclusion="cancelled", job_id=7)}

    def read_job_payload(job_id: int) -> dict:
        raise AssertionError("une annulation seule ne lit pas la charge utile")

    tests, checks, jobs, cancelled = decide.collect_red_legs(
        legs, lambda job_id: log, read_job_payload
    )

    assert tests == []
    assert checks == {"failing": [], "timed_out": [], "unconcluded": []}
    assert jobs == []
    assert cancelled == [
        {
            "name": "PR gate",
            "job_id": 7,
            "log": log,
            "journal_illisible": False,
        }
    ]


def test_une_annulation_est_silenciee_si_un_rouge_est_deja_decrit():
    legs = {
        "PR gate": _leg("PR gate", conclusion="failure", job_id=7),
        "CI": _leg("CI", conclusion="cancelled", job_id=8),
    }

    _tests, _checks, jobs, cancelled = decide.collect_red_legs(
        legs, lambda job_id: "", lambda job_id: {"steps": []}
    )

    assert len(jobs) == 1
    assert jobs[0]["name"] == "PR gate"
    assert cancelled == []


# --------------------------------------------------------------------------
# apply_replay
# --------------------------------------------------------------------------
def _row(test: str, verdict: str, kind: str = "test") -> dict:
    return {"test": test, "kind": kind, "verdict": verdict, "raison": "", "remede": ""}


def test_le_rejeu_qui_reproduit_l_echec_herite_de_la_base():
    rows = [_row("scripts/ci/tests/test_x.py::test_y", "candidat_introduit_par_la_pr")]
    decide.apply_replay(rows, {"scripts/ci/tests/test_x.py": ["scripts/ci/tests/test_x.py::test_y"]})
    assert rows[0]["verdict"] == "herite_de_la_base"
    assert rows[0]["raison"] == "le rejeu sur la base reproduit le meme echec"
    assert rows[0]["remede"]


def test_le_rejeu_qui_ne_reproduit_rien_change_la_raison():
    rows = [_row("scripts/ci/tests/test_x.py::test_y", "candidat_introduit_par_la_pr")]
    decide.apply_replay(rows, {"scripts/ci/tests/test_x.py": []})
    assert rows[0]["verdict"] == "candidat_introduit_par_la_pr"
    assert "echoue seulement avec la PR" in rows[0]["raison"]


def test_un_check_n_est_pas_rejoue():
    rows = [_row("testpaths vs CI coverage", "candidat_introduit_par_la_pr", kind="check")]
    decide.apply_replay(rows, {"testpaths vs CI coverage": ["testpaths vs CI coverage"]})
    assert rows[0]["verdict"] == "candidat_introduit_par_la_pr"


def test_un_verdict_deja_herite_nest_pas_reecrit():
    rows = [_row("scripts/ci/tests/test_x.py::test_y", "herite_de_la_base")]
    decide.apply_replay(rows, {"scripts/ci/tests/test_x.py": ["scripts/ci/tests/test_x.py::test_y"]})
    assert rows[0]["verdict"] == "herite_de_la_base"
    assert rows[0]["raison"] == ""


# --------------------------------------------------------------------------
# Le module est pur : il n'importe JAMAIS l'organe
# --------------------------------------------------------------------------
def test_le_module_pur_nimporte_pas_lorgane():
    source = MODULE.read_text(encoding="utf-8")
    assert "import classify_pr_gate_red" not in source
    assert "from scripts.ci import classify_pr_gate_red" not in source
    assert "import subprocess" not in source
    assert "subprocess." not in source
