#!/usr/bin/env python3
"""Temoins de la COMPLETUDE du recensement de l'organe #20183 (#20185).

**Ce qui est mesure.** La recherche GraphQL de l'organe ne rend pas plus de
**1 000 resultats** par type de noeud : au-dela, la pagination s'arrete et le
reste de la population disparait **en silence**. Mesure du 2026-12-16 sur la
fenetre `updated:>=2026-09-01` : `issueCount = 5378`, **1 000** noeuds lus. Le
recensement ne portait donc que **18,5 %** de la population, et rien ne le
disait : la liste parait complete.

**Ce que le correctif fait.** La population totale est demandee a la recherche
(`issueCount`), mesuree, et PUBLIEE avec l'etat `COMPLET` / `TRONQUE`. La
troncature devient un etat visible, decision de la campagne comprise, au lieu
d'un ecart invisible entre la liste et la realite.

**Ce que le correctif ne fait pas.** Il ne change pas la population recensee :
une fenetre lue reste une fenetre lue. Il rend l'ecart mesurable et publie.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CI = HERE.parent / "ci"
if str(CI) not in sys.path:
    sys.path.insert(0, str(CI))

import issue_concerns_analyse as module  # noqa: E402

import importlib.util  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "check_issue_concerns_population", CI / "check_issue_concerns.py")
organe = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = organe
_spec.loader.exec_module(organe)


# --- La mesure pure ---

def test_le_document_graphql_demande_la_population():
    """La requete porte `issueCount` : sans lui, la population est inconnue."""
    assert "issueCount" in module.GRAPHQL_SEARCH


def test_la_population_se_lit_dans_la_page_de_recherche():
    assert module.search_total({"search": {"issueCount": 5378}}) == 5378


def test_une_page_sans_population_rend_zero_et_non_moins():
    """Une reponse sans le champ ne doit jamais passer pour « tout est lu »."""
    assert module.search_total({"search": {"nodes": []}}) == 0
    assert module.search_total({}) == 0
    assert module.search_total({"search": {"issueCount": "beaucoup"}}) == 0


def test_une_population_superieure_a_la_lue_est_une_troncature():
    assert module.truncation_verdict(5378, 1000) == "TRONQUE"


def test_une_population_egale_a_la_lue_est_complete():
    assert module.truncation_verdict(1000, 1000) == "COMPLET"


def test_une_liste_incomplete_meme_sous_le_plafond_est_une_troncature():
    """Lire 380 sur 400 est une troncature : le verdict ne depend pas du
    plafond, il mesure l'ecart entre la population et la liste lue."""
    assert module.truncation_verdict(400, 380) == "TRONQUE"


def test_sans_mesure_de_population_le_verdict_est_inconnu():
    """Pas de mesure = aucun verdict prononce (ni `COMPLET` ni `TRONQUE`).

    Faux vert mesure le 2026-12-16 (P2 de la revue NanoClaw) : une population
    non mesuree rendait `COMPLET`, ce qui est exactement le silence que cet
    etat existe pour supprimer.
    """
    assert module.truncation_verdict(0, 1000) == "INCONNU"
    assert module.truncation_verdict(0, 0) == "INCONNU"


def test_une_population_egale_a_zero_ne_dit_jamais_complet():
    """Le controle de non-regression explicite du faux vert."""
    assert module.truncation_verdict(0, 1000) != "COMPLET"
    assert module.truncation_verdict(0, 1000) != "TRONQUE"


def test_le_plafond_de_pagination_est_nomme():
    """Le plafond est une CONSTANTE nommee, pas un nombre ecrit en dur."""
    assert module.SEARCH_CEILING == 1000


# --- L'organe : la sortie publie l'etat ---

def _serve_population(fake_total: int, nodes: int):
    """Un `gh_json` de substitution : une page de recherche avec sa population."""
    def fake(args):
        return {
            "data": {
                "search": {
                    "issueCount": fake_total,
                    "nodes": [{"number": n} for n in range(1, nodes + 1)],
                    "pageInfo": {"hasNextPage": False, "endCursor": None},
                }
            }
        }
    return fake


def test_le_recensement_publie_une_population_tronquee(capsys):
    """L'organe publie `TRONQUE` quand la population depasse la liste lue."""
    _orig_gh = organe.gh_json
    _orig_load = organe.load_issue
    try:
        organe.gh_json = _serve_population(5378, 2)
        organe.load_issue = lambda number, fp=None, classes=None, cutoff=None: (
            [], "open", None)
        code = organe.main(["--state", "all", "--since", "2026-09-01",
                             "--issues-only", "--json"])
    finally:
        organe.gh_json = _orig_gh
        organe.load_issue = _orig_load
    assert code == 0
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["population_totale"] == 5378
    assert sortie["recensement"] == "TRONQUE"
    assert sortie["issues_scanned"] == 2


def test_le_recensement_publie_une_population_complete(capsys):
    """Une population mesuree egale a la liste lue est `COMPLET`."""
    _orig_gh = organe.gh_json
    _orig_load = organe.load_issue
    try:
        organe.gh_json = _serve_population(2, 2)
        organe.load_issue = lambda number, fp=None, classes=None, cutoff=None: (
            [], "open", None)
        code = organe.main(["--state", "all", "--since", "2026-09-01",
                             "--issues-only", "--json"])
    finally:
        organe.gh_json = _orig_gh
        organe.load_issue = _orig_load
    assert code == 0
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["population_totale"] == 2
    assert sortie["recensement"] == "COMPLET"


def test_une_liste_explicite_publie_un_recensement_inconnu(capsys):
    """`--issues` : la population de la fenetre n'est pas mesuree.

    Rejeu du faux vert de la revue NanoClaw (16/12) : `main(["--issues",
    "123", "--json"])` publiait `population_totale: 0` **et**
    `recensement: COMPLET`.
    """
    _orig_gh = organe.gh_json
    _orig_load = organe.load_issue
    try:
        organe.gh_json = _serve_population(0, 0)
        organe.load_issue = lambda number, fp=None, classes=None, cutoff=None: (
            [], "open", None)
        code = organe.main(["--issues", "123", "--json"])
    finally:
        organe.gh_json = _orig_gh
        organe.load_issue = _orig_load
    assert code == 0
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["population_totale"] == 0
    assert sortie["recensement"] == "INCONNU"


def test_une_reponse_sans_issue_count_publie_un_recensement_inconnu(capsys):
    """La recherche qui ne rend pas `issueCount` ne dit pas « tout est lu »."""
    def fake(args):
        return {
            "data": {
                "search": {
                    "nodes": [{"number": 1}, {"number": 2}],
                    "pageInfo": {"hasNextPage": False, "endCursor": None},
                }
            }
        }
    _orig_gh = organe.gh_json
    _orig_load = organe.load_issue
    try:
        organe.gh_json = fake
        organe.load_issue = lambda number, fp=None, classes=None, cutoff=None: (
            [], "open", None)
        code = organe.main(["--state", "all", "--since", "2026-09-01",
                             "--issues-only", "--json"])
    finally:
        organe.gh_json = _orig_gh
        organe.load_issue = _orig_load
    assert code == 0
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["population_totale"] == 0
    assert sortie["recensement"] == "INCONNU"


def test_le_limit_ne_porte_pas_sur_le_verdict_de_la_recherche(capsys):
    """Le `--limit` restreint l'analyse, il ne tronque pas la recherche.

    P3 de la revue NanoClaw : `lus` est pris **avant** la coupe du `--limit`,
    donc `recensement` qualifie la lecture de la recherche. Les deux
    nombres sont desormais publies et nommes.
    """
    _orig_gh = organe.gh_json
    _orig_load = organe.load_issue
    try:
        organe.gh_json = _serve_population(500, 20)
        organe.load_issue = lambda number, fp=None, classes=None, cutoff=None: (
            [], "open", None)
        code = organe.main(["--state", "all", "--since", "2026-09-01",
                             "--issues-only", "--limit", "5", "--json"])
    finally:
        organe.gh_json = _orig_gh
        organe.load_issue = _orig_load
    assert code == 0
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["population_lue"] == 20, "la recherche a rendu 20 noeuds"
    assert sortie["issues_scanned"] == 5, "le limit a restreint l'analyse"
    assert sortie["recensement"] == "TRONQUE", (
        "la recherche a lu 20 noeuds sur une population de 500 : c'est la "
        "recherche qui est tronquee, pas l'analyse")
    assert sortie["population_totale"] == 500


def test_l_organe_nomme_le_plafond_de_pagination():
    """Le plateau est une constante nommee, importee par l'organe."""
    assert organe.SEARCH_CEILING == 1000
