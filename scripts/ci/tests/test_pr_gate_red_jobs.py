"""Tests de la lecture **paginee** des jambes d'un run (#32169).

L'endpoint « jobs d'un run » rend 100 jobs par page. Une lecture sans
pagination s'arretait a la centieme : les jambes au-dela disparaissaient de
l'inventaire, et avec elles l'echec qu'elles portaient -- l'organe
repondait « aucun test en echec » sur un run rouge (revue du coordinateur
sur #32409, 2026-12-17 : « un seul echec en 101e position disparait »).

Ces tests sont les **temoins** de la correction : ils echouent sur le code
d'avant (une seule page lue) et passent sur le code d'apres.
"""

import pathlib
import sys

import pytest

HERE = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = HERE / "classify_pr_gate_red.py"

sys.path.insert(0, str(HERE))
import pr_gate_red_jobs as jobs  # noqa: E402

import classify_pr_gate_red as organ  # noqa: E402


def _job(index: int, conclusion: str = "success") -> dict:
    return {
        "id": 1000 + index,
        "name": f"Scripts Tests (CPU) ({index})",
        "conclusion": conclusion,
    }


def _payload(indices, total=None) -> dict:
    """Une page de l'API : `total_count` est le total du RUN, pas de la page."""
    payload = {"jobs": [_job(index) for index in indices]}
    if total is not None:
        payload["total_count"] = total
    return payload


def test_la_lecture_va_au_dela_de_la_centieme_pied():
    """Un echec a la 101e position est lu comme les autres.

    Le temoin : la page 2 est demandee, et le job rouge de la 101e place
    arrive dans l'inventaire. Sur le code d'avant (une seule page), l'echec
    disparaissait.
    """
    pages: list[int] = []

    def fetch_page(run_id, page, per_page):
        pages.append(page)
        if page == 1:
            return _payload(range(100), total=101)
        return _payload(range(100, 101), total=101)

    lus = jobs.read_jobs_paged(fetch_page, 42)
    assert pages == [1, 2]
    assert len(lus) == 101
    assert lus[-1]["id"] == 1100


def test_un_inventaire_complet_ne_demande_que_les_pages_necessaires():
    """Une page partielle est la derniere : on ne demande pas la page d'apres."""
    pages: list[int] = []

    def fetch_page(run_id, page, per_page):
        pages.append(page)
        return _payload(range(0, 3), total=3)

    lus = jobs.read_jobs_paged(fetch_page, 42)
    assert pages == [1]
    assert len(lus) == 3


def test_la_troncature_a_la_borne_est_signalee():
    """Au-dela de la borne, l'inventaire est **declare** tronque.

    Un inventaire tronque ne se lit pas comme un inventaire complet : les
    jambes non lues peuvent porter l'echec.
    """
    def fetch_page(run_id, page, per_page):
        # L'API ne dit pas combien il y en a : seule la borne l'arrete.
        return _payload(range(100))

    with pytest.raises(jobs.InventaireTronque) as sortie:
        jobs.read_jobs_paged(fetch_page, 42, max_pages=3)
    assert sortie.value.lues == 300
    assert sortie.value.total is None
    assert len(sortie.value.jobs) == 300


def test_un_total_annonce_au_dela_des_pages_lues_est_une_troncature():
    """L'API dit combien il y en a : lire moins, c'est etre tronque."""
    def fetch_page(run_id, page, per_page):
        # L'API annonce 250 jambes, la page n'en rend que 10 : l'inventaire
        # est incomplet, et doit etre dit.
        return _payload(range(10), total=250)

    with pytest.raises(jobs.InventaireTronque) as sortie:
        jobs.read_jobs_paged(fetch_page, 42, max_pages=5)
    assert sortie.value.total == 250
    assert sortie.value.lues == 10


def test_une_base_tronquee_ne_rend_aucun_verdict():
    """Une base dont l'inventaire est tronque ne prouve rien.

    Le silence d'une base tronque ne vaut pas absence d'echec : le run
    porte peut-etre des jambes rouges non lues.
    """
    erreurs: list[str] = []

    class Lectures:
        REPO = "jsboige/CoursIA"

        @staticmethod
        def read_run_jobs(run_id):
            raise jobs.InventaireTronque(42, [_job(1, "failure")], 1, 200, 20)

        @staticmethod
        def read_job_log(job_id):
            return "FAILED a.py::test_x - boom"

    tests, verdict, checks = jobs.run_evidence(Lectures(), 42, errors=erreurs)
    assert verdict is False
    assert erreurs and "tronque" in erreurs[0]


def test_l_organe_lit_les_pages_du_run(monkeypatch):
    """L'organe passe bien par la lecture paginee (et non par une page unique)."""
    pages: list[int] = []

    def faux_gh(args):
        pages.append(int(args[0].split("&page=")[1]))
        if pages[-1] == 1:
            return _payload(range(100), total=101)
        return _payload(range(100, 101), total=101)

    monkeypatch.setattr(organ, "_gh_json", faux_gh)
    lus = organ.read_run_jobs(42)
    assert pages == [1, 2]
    assert len(lus) == 101
