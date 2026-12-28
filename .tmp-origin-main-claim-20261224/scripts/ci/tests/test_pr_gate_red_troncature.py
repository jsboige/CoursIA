"""Tests de fin en fin des **deux bornes** de lecture tronquee (#32409).

Deux lectures de l'organe sont bornees, et les deux bornes etaient muettes
(revue du coordinateur sur #32409, 2026-12-17) :

1. le **budget de jobs rouges** d'un run de la base : au-dela de six jobs
   rouges lus, les autres ne l'etaient pas, et le verdict rendu ne les
   couvrait pas -- un test porte par le septieme job etait classe
   « candidat » sur une absence **non etablie** ;
2. la **population des check-runs** d'une tete : au-dela de la borne de
   pages, la lecture rendait les pages lues sans rien dire, meme quand
   `total_count` annoncait une suite.

Le contrat exige dans les deux cas : le **budget** est conserve (il n'est
pas augmente), l'incompletude est **declaree**, les **heritages positifs**
sont preserves, et le test non tranche reste **`inconnu`** -- en texte
comme en JSON.
"""

import contextlib
import io
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = HERE / "classify_pr_gate_red.py"

sys.path.insert(0, str(HERE))
import classify_pr_gate_red as organ  # noqa: E402
import pr_gate_red_checks as checks  # noqa: E402


TEST_T = "a.py::test_T"
TEST_U = "b.py::test_U"

JOURNAL_PR = (
    "=========================== short test summary info ============================\n"
    "FAILED a.py::test_T - AssertionError: boom\n"
    "FAILED b.py::test_U - AssertionError: boom\n"
)
JOURNAL_BASE_1 = "rien a signaler\n"
JOURNAL_BASE_2 = "FAILED b.py::test_U - AssertionError: boom\n"
JOURNAL_BASE_7 = "FAILED a.py::test_T - AssertionError: boom\n"

JAMBES_PR = [
    {
        "name": "PR gate",
        "conclusion": "failure",
        "details_url": "https://github.com/jsboige/CoursIA/actions/runs/1/job/2",
    }
]


def _organe(monkeypatch, *, jobs_base: list[dict], read_check_runs=None) -> list[int]:
    """Branche le reseau de l'organe sur une PR rouge et une base donnee.

    Rend la liste des journaux **lus** : elle prouve que le budget est
    respecte (le septieme job n'est pas lu) autant que le verdict.
    """
    monkeypatch.setattr(organ, "_gh_json", lambda args: {"head": {"sha": "a" * 40}})
    if read_check_runs is not None:
        monkeypatch.setattr(organ, "read_check_runs", read_check_runs)
    else:
        monkeypatch.setattr(organ, "read_check_runs", lambda sha: list(JAMBES_PR))
    monkeypatch.setattr(
        organ,
        "read_run",
        lambda run_id: {"path": ".github/workflows/scripts-tests.yml"},
    )
    monkeypatch.setattr(
        organ, "base_runs_for", lambda path, branch, before=None, **kwargs: [123]
    )
    monkeypatch.setattr(organ, "read_run_jobs", lambda run_id: list(jobs_base))
    lus: list[int] = []

    def _journal(job_id: int) -> str:
        lus.append(job_id)
        if job_id == 2:  # la jambe rouge de la PR
            return JOURNAL_PR
        if job_id == 1002:  # un job de la base qui porte l'echec herite
            return JOURNAL_BASE_2
        if job_id == 1007:  # le septieme job : hors budget, jamais lu
            return JOURNAL_BASE_7
        return JOURNAL_BASE_1

    monkeypatch.setattr(organ, "read_job_log", _journal)
    return lus


def _sept_jobs_rouges() -> list[dict]:
    return [{"id": 1000 + i, "conclusion": "failure"} for i in range(1, 8)]


def _un_job_rouge() -> list[dict]:
    return [{"id": 1001, "conclusion": "failure"}]


def _analyse(monkeypatch, **kwargs) -> dict:
    return organ.analyse(
        pr=1, base_branch="main", base_ref="origin/main", with_replay=False
    )


def _texte(result: dict) -> str:
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        organ._print_report(result)
    return buffer.getvalue()


# --------------------------------------------------------------------------
# Borne 1 -- le budget de jobs rouges
# --------------------------------------------------------------------------
def test_le_test_porte_par_un_job_hors_budget_reste_inconnu(monkeypatch):
    """Le test porte par le septieme job n'est pas impute a la PR.

    Il n'a ete lu ni dans la base (hors budget) ni ailleurs : l'absence
    n'est pas etablie, donc le verdict reste `inconnu` -- jamais
    « candidat » (revue du coordinateur sur #32409).
    """
    _organe(monkeypatch, jobs_base=_sept_jobs_rouges())
    result = _analyse(monkeypatch)
    lignes = {row["test"]: row["verdict"] for row in result["classification"]}
    assert lignes[TEST_T] == "inconnu", result["classification"]
    assert "candidat_introduit_par_la_pr" not in lignes.values()


def test_l_heritage_positif_est_preserve(monkeypatch):
    """Un test reellement lu dans la base reste herite.

    La lecture incomplete suspend l'**imputation**, pas les faits : un
    echec vu dans la base reste vu.
    """
    _organe(monkeypatch, jobs_base=_sept_jobs_rouges())
    result = _analyse(monkeypatch)
    lignes = {row["test"]: row["verdict"] for row in result["classification"]}
    assert lignes[TEST_U] == "herite_de_la_base", result["classification"]


def test_le_budget_est_conserve(monkeypatch):
    """Le budget n'est pas augmente : le septieme journal n'est pas lu.

    Le correctif declare l'incompletude, il ne la contourne pas en lisant
    tout (revue du coordinateur sur #32409 : « sans augmenter les budgets »).
    """
    lus = _organe(monkeypatch, jobs_base=_sept_jobs_rouges())
    _analyse(monkeypatch)
    assert 1006 in lus, "le sixieme job doit etre lu"
    assert 1007 not in lus, "le septieme job ne doit pas etre lu"


def test_la_lecture_incomplete_de_la_base_est_dite_en_json_et_en_texte(monkeypatch):
    """L'incompletude est **declaree** : en JSON et en texte."""
    _organe(monkeypatch, jobs_base=_sept_jobs_rouges())
    result = _analyse(monkeypatch)
    assert result["base_lecture"] == "incomplete"
    assert any("hors budget" in erreur for erreur in result["base_read_errors"]), (
        result["base_read_errors"]
    )
    texte = _texte(result)
    assert "INCOMPLETE" in texte
    assert "hors budget" in texte


def test_une_base_dans_son_budget_ne_declenche_rien(monkeypatch):
    """Une base lisible dans le budget ne porte aucune declaration."""
    _organe(monkeypatch, jobs_base=_un_job_rouge())
    result = _analyse(monkeypatch)
    assert result["base_lecture"] == "lisible"
    assert result["base_read_errors"] == []
    lignes = {row["test"]: row["verdict"] for row in result["classification"]}
    assert lignes[TEST_T] == "candidat_introduit_par_la_pr", result["classification"]


# --------------------------------------------------------------------------
# Borne 2 -- la population des check-runs
# --------------------------------------------------------------------------
def _population_tronquee(sha: str) -> list[dict]:
    raise checks.PopulationTronquee(sha, list(JAMBES_PR), 1, 250, 10)


def test_une_population_tronquee_est_dite_en_json_et_en_texte(monkeypatch):
    """La population tronquee est **declaree** : en JSON et en texte."""
    _organe(
        monkeypatch,
        jobs_base=_un_job_rouge(),
        read_check_runs=_population_tronquee,
    )
    result = _analyse(monkeypatch)
    population = result["population_check_runs"]
    assert population["tronquee"] is True
    assert "tronquee" in population["raison"]
    causes = [row.get("cause") for row in result["classification"]]
    assert "population_tronquee" in causes, result["classification"]
    verdicts = {
        row["test"]: row["verdict"]
        for row in result["classification"]
        if row.get("cause") == "population_tronquee"
    }
    assert verdicts["population des check-runs"] == "inconnu"
    texte = _texte(result)
    assert "population des check-runs INCOMPLETE" in texte
    assert "check-runs non lus" in texte


def test_une_population_complete_ne_declenche_rien(monkeypatch):
    """Une population complete ne porte aucune declaration."""
    _organe(monkeypatch, jobs_base=_un_job_rouge())
    result = _analyse(monkeypatch)
    assert result["population_check_runs"]["tronquee"] is False
    causes = [row.get("cause") for row in result["classification"]]
    assert "population_tronquee" not in causes
