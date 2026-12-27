"""Tests de la lecture **paginee** des check-runs (`pr_gate_red_checks.py`).

L'endpoint « check-runs d'une tete » rend 100 check-runs par page. La
lecture lit les pages **jusqu'a la derniere** ; mais au-dela de la borne de
pages, ou des que `total_count` annonce plus de check-runs que lus, la
population lue est **declaree** tronquee (`PopulationTronquee`).

Ces tests sont les **temoins** de la declaration : sur le code d'avant, la
lecture rendait les dix pages et se taisait, meme quand `total_count`
indiquait une suite (revue du coordinateur sur #32409, 2026-12-17). Une
population partielle rendue comme complete est un silence presente comme une
population entiere.
"""

import pathlib
import sys

import pytest

HERE = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = HERE / "classify_pr_gate_red.py"

sys.path.insert(0, str(HERE))
import pr_gate_red_checks as checks  # noqa: E402


def _run(index: int, name: str = "PR gate") -> dict:
    return {
        "id": 1000 + index,
        "name": name,
        "conclusion": "failure",
    }


def _page(indices, total=None) -> dict:
    """Une page de l'API : `total_count` est le total de la TETE, pas de la page."""
    payload = {"check_runs": [_run(index) for index in indices]}
    if total is not None:
        payload["total_count"] = total
    return payload


class _Lectures:
    """Lectures factices : une suite de pages, servies dans l'ordre."""

    REPO = "jsboige/CoursIA"

    def __init__(self, pages: list[dict]) -> None:
        self.pages = pages
        self.demandes: list[int] = []

    def _gh_json(self, args: list[str]) -> dict:
        page = int(args[0].split("&page=")[1])
        self.demandes.append(page)
        return self.pages[page - 1]


def test_une_population_complete_est_rendue_sans_declaration():
    """Une tete qui tient en deux pages : la population est rendue, entiere."""
    lectures = _Lectures([_page(range(100), total=132), _page(range(100, 132), total=132)])
    population = checks.read_check_runs(lectures, "a" * 40)
    assert lectures.demandes == [1, 2]
    assert len(population) == 132


def test_une_page_partiale_est_la_derniere():
    """Une page courte signifie qu'il n'y en a pas d'autre : on s'arrete."""
    lectures = _Lectures([_page(range(3), total=3)])
    population = checks.read_check_runs(lectures, "a" * 40)
    assert lectures.demandes == [1]
    assert len(population) == 3


def test_un_total_annonce_au_dela_des_pages_lues_est_une_troncature():
    """L'API dit combien il y en a : lire moins, c'est etre tronque.

    Témoin du défaut : la lecture rendait les pages lues **sans rien dire**,
    alors que `total_count` annoncait une suite.
    """
    lectures = _Lectures([_page(range(100), total=250)] + [_page([], total=250)] * 10)
    with pytest.raises(checks.PopulationTronquee) as sortie:
        checks.read_check_runs(lectures, "a" * 40)
    assert sortie.value.total == 250
    assert sortie.value.lues == 100
    assert len(sortie.value.runs) == 100


def test_la_borne_de_pages_declenche_la_troncature():
    """Au-dela de la borne, la population est **declaree** tronquee.

    L'API ne dit rien du total : seule la borne arrete la lecture, et elle
    doit le dire.
    """
    pages = [_page(range(100)) for _ in range(10)]
    lectures = _Lectures(pages)
    with pytest.raises(checks.PopulationTronquee) as sortie:
        checks.read_check_runs(lectures, "a" * 40)
    assert sortie.value.pages == 10
    assert sortie.value.lues == 1000
    assert sortie.value.total is None
    assert len(sortie.value.runs) == 1000


def test_la_troncature_porte_les_check_runs_lus():
    """L'exception porte ce qui a ete lu : l'organe peut classer les check-runs
    lus, et doit dire que la population est incomplete."""
    lectures = _Lectures([_page(range(100), total=250)] + [_page([], total=250)] * 10)
    with pytest.raises(checks.PopulationTronquee) as sortie:
        checks.read_check_runs(lectures, "a" * 40)
    assert sortie.value.runs[0]["name"] == "PR gate"
    assert "tronquee" in str(sortie.value)
