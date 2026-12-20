"""Tests de la simulation du budget de creation — perimetre « flotte ».

Hors reseau : `_run` est remplace par un double qui sert des reponses
`gh` preparees. Le point verifie est le **perimetre** : une PR portee par
une identite d'App de lane est de la flotte (mesure du 14/12 : 36 PRs
ouvertes sur 93), une PR etudiante ne l'est pas.
"""
from __future__ import annotations

import datetime as dt
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "ci"))
sys.path.insert(0, str(ROOT))

import simulate_creation_budget as sim  # noqa: E402

DEBUT = dt.datetime(2026, 12, 1, tzinfo=dt.timezone.utc)
FIN = dt.datetime(2026, 12, 14, tzinfo=dt.timezone.utc)


def _pr(number: int, login: str, body: str = "aucune issue servie") -> dict:
    return {
        "number": number,
        "author": {"login": login},
        "createdAt": "2026-12-10T10:00:00Z",
        "body": body,
        "files": [{"path": "cours/Serie-01/carnet.ipynb"}],
    }


def _double_run(prs: list[dict]):
    def _run(cmd: list[str], timeout: int = 300) -> str:
        if cmd[:3] == ["gh", "pr", "list"]:
            return json.dumps(prs)
        if cmd[:2] == ["gh", "api"] and cmd[2].startswith("repos/jsboige/CoursIA/pulls/"):
            return json.dumps([{"filename": "cours/Serie-01/carnet.ipynb",
                                "status": "added"}])
        raise AssertionError(f"appel inattendu : {cmd}")

    return _run


def test_une_pr_d_app_de_lane_compte_dans_la_simulation(monkeypatch):
    """Une PR d'App de lane est de la flotte : la simulation doit la compter.

    Avant le correctif, le predicat `startswith(("jsboige", "myia-"))` la
    rangeait hors flotte : la simulation annonçait 0 PR de flotte avec un
    carnet neuf, alors que la garde reelle (corrigee par #32132) en compte.
    """
    prs = [_pr(1, "app/coursia-lane-po-2028")]
    monkeypatch.setattr(sim, "_run", _double_run(prs))
    rapport = sim.garde_provenance(DEBUT, FIN)
    assert rapport["prs_flotte_avec_carnet_neuf"] == 1
    assert rapport["signalees"] == 1
    assert rapport["detail"]["sans_issue_servie"] == 1


def test_une_pr_etudiante_reste_hors_perimetre(monkeypatch):
    """La porte reste fail-CLOSED cote etudiants."""
    prs = [_pr(2, "etudiant-epita"), _pr(3, "LBD-014")]
    monkeypatch.setattr(sim, "_run", _double_run(prs))
    rapport = sim.garde_provenance(DEBUT, FIN)
    assert rapport["prs_flotte_avec_carnet_neuf"] == 0
    assert rapport["signalees"] == 0


def test_le_compte_de_la_flotte_melange_les_quatre_formes(monkeypatch):
    """Les quatre formes d'un login de flotte sont acceptees, une seule fois."""
    prs = [
        _pr(10, "jsboige"),
        _pr(11, "myia-po-2023"),
        _pr(12, "app/coursia-lane-po-2027"),
        _pr(13, "coursia-lane-po-2026[bot]"),
    ]
    monkeypatch.setattr(sim, "_run", _double_run(prs))
    rapport = sim.garde_provenance(DEBUT, FIN)
    assert rapport["prs_flotte_avec_carnet_neuf"] == 4
