#!/usr/bin/env python3
"""Tests de l'organe de resilience des lanes (#28115).

Aucune requete reseau : le runner GitHub est injecte, la serie horaire est
synthetique. Les seuils sont verifies sur une serie construite a la main --
une alerte prouvee par un calcul, pas par une esperience.

Les trois garanties de mesure (reponses a la revue du 22/12) sont figees ici :
la lecture des PRs suit le curseur jusqu'a la derniere page, une lecture
incomplete leve, et les claims sont lus dans les COMMENTAIRES des issues
(jamais dans leur corps).
"""

from __future__ import annotations

import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.coordination import lane_resilience  # noqa: E402

LANE = "myia-ai-01:CoursIA-2"
AUTRE_LANE = "myia-po-2026:CoursIA-2"
MAINTENANT = datetime(2026, 12, 22, 12, 30, tzinfo=timezone.utc)


# --- L'attribution de la lane ------------------------------------------------


def test_le_tag_grain_attribue_la_lane():
    corps = (
        "Grain: DEEP/notebook-python — lane myia-ai-01:CoursIA-2 — "
        "prev: MED/guard #33754\n\nUne PR de contenu.\n"
    )
    assert lane_resilience.attribuer_lane(corps) == LANE


def test_une_mention_sans_tag_n_attribue_rien():
    corps = "Cette PR reprend le travail de lane myia-po-2026:CoursIA-2, merci.\n"
    assert lane_resilience.attribuer_lane(corps) is None


def test_le_tag_attribue_la_lane_qui_y_est_nommee():
    corps = f"Grain: DEEP/lean — lane {AUTRE_LANE} — prev: MED/guard #1\n"
    assert lane_resilience.attribuer_lane(corps) == AUTRE_LANE


def test_un_corps_vide_n_attribue_rien():
    assert lane_resilience.attribuer_lane(None) is None
    assert lane_resilience.attribuer_lane("") is None


def test_le_premier_tag_grain_gagne():
    corps = (
        f"Grain: DEEP/lean — lane {AUTRE_LANE} — prev: MED/guard #1\n"
        f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #2\n"
    )
    assert lane_resilience.attribuer_lane(corps) == AUTRE_LANE


def test_une_lane_mentionnee_dans_la_prose_ne_vaut_pas_attribution():
    """La lane du TAG fait foi, pas celle citee dans la prose."""
    corps = (
        f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #1\n\n"
        f"Merci a lane {AUTRE_LANE} pour la relecture.\n"
    )
    assert lane_resilience.attribuer_lane(corps) == LANE


# --- Les heures -------------------------------------------------------------


def test_une_horodatage_iso_donne_l_heure_utc():
    assert lane_resilience._heure("2026-12-22T10:24:31Z") == "2026-12-22T10"


def test_un_horodatage_naif_est_lu_en_utc():
    assert lane_resilience._heure("2026-12-22T10:24:31") == "2026-12-22T10"


def test_un_horodatage_illisible_rend_none():
    assert lane_resilience._heure("pas une date") is None
    assert lane_resilience._heure(None) is None


def test_la_fenetre_exclut_l_heure_en_cours():
    """L'heure en cours est partielle : elle ne compte pas comme une heure."""
    heures = lane_resilience._bornes(MAINTENANT, 26)
    assert len(heures) == 26
    assert heures[0] == "2026-12-21T10"
    assert heures[-1] == "2026-12-22T11"
    assert "2026-12-22T12" not in heures


# --- La serie horaire --------------------------------------------------------


def test_une_heure_sans_evenement_compte_zero():
    heures = ["2026-12-22T10", "2026-12-22T11"]
    series = lane_resilience._replier_heures([("ouvertes", "2026-12-22T11")], heures)
    assert series["2026-12-22T10"] == {"ouvertes": 0, "fusionnees": 0, "claims": 0}
    assert series["2026-12-22T11"]["ouvertes"] == 1


def test_un_evenement_hors_fenetre_est_ignore():
    heures = ["2026-12-22T10", "2026-12-22T11"]
    series = lane_resilience._replier_heures([("ouvertes", "2026-12-20T11")], heures)
    assert all(valeurs["ouvertes"] == 0 for valeurs in series.values())


# --- La surveillance ---------------------------------------------------------


def _series(compte_reference: int, compte_recent: int) -> dict:
    """Une serie : `compte_reference` par heure de reference, `compte_recent` sur les 2 heures vues.

    La reference couvre les 24 heures COMPLETES precedant les deux heures
    surveillees (21/12 10:00 .. 22/12 09:00) ; les heures surveillees sont
    les deux dernieres (22/12 10:00 et 11:00).
    """
    series = {}
    for heure in [f"2026-12-21T{h:02d}" for h in range(10, 24)] + [
        f"2026-12-22T{h:02d}" for h in range(0, 10)
    ]:
        series[heure] = {"ouvertes": compte_reference, "fusionnees": compte_reference, "claims": 0}
    series["2026-12-22T10"] = {"ouvertes": compte_recent, "fusionnees": compte_recent, "claims": 0}
    series["2026-12-22T11"] = {"ouvertes": compte_recent, "fusionnees": compte_recent, "claims": 0}
    return series


def _reference(series: dict) -> list[str]:
    """Les 24 heures de reference de la serie de test."""
    return [heure for heure in series if heure not in ("2026-12-22T10", "2026-12-22T11")]


def test_le_seuil_est_franchi_au_dessous_de_la_moitie_de_la_moyenne():
    series = _series(compte_reference=4, compte_recent=0)
    verdict = lane_resilience.surveiller(
        series, "ouvertes", ["2026-12-22T10", "2026-12-22T11"], _reference(series)
    )
    assert verdict["seuil_franchi"] is True
    assert verdict["moyenne_reference"] == 4.0
    assert "sous la moitie" in verdict["raison"]


def test_le_seuil_n_est_pas_franchi_au_dessus_de_la_moitie():
    series = _series(compte_reference=4, compte_recent=4)
    verdict = lane_resilience.surveiller(
        series, "ouvertes", ["2026-12-22T10", "2026-12-22T11"], _reference(series)
    )
    assert verdict["seuil_franchi"] is False


def test_une_serie_sans_referentiel_ne_forge_pas_d_alerte():
    series = _series(compte_reference=0, compte_recent=0)
    verdict = lane_resilience.surveiller(
        series, "ouvertes", ["2026-12-22T10", "2026-12-22T11"], _reference(series)
    )
    assert verdict["seuil_franchi"] is False
    assert verdict["moyenne_reference"] == 0.0


def test_un_signal_trop_faible_ne_declenche_pas_d_alerte():
    """0,54 fusion/h sur 2 h fait 1,08 attendu : pas de panne, pas d'alerte."""
    series = _series(compte_reference=0, compte_recent=0)
    # une reference de 0,54/h sur 24 h : 13 fusions reparties
    for index, heure in enumerate(_reference(series)):
        series[heure]["fusionnees"] = 1 if index < 13 else 0
    verdict = lane_resilience.surveiller(
        series, "fusionnees", ["2026-12-22T10", "2026-12-22T11"], _reference(series)
    )
    assert verdict["attendu"] < verdict["attendu_mini"]
    assert verdict["signal_faible"] is True
    assert verdict["seuil_franchi"] is False
    assert "pas d'alerte" in verdict["raison"]


def test_le_minimum_de_signal_est_configurable():
    series = _series(compte_reference=0, compte_recent=0)
    for index, heure in enumerate(_reference(series)):
        series[heure]["fusionnees"] = 1 if index < 13 else 0
    verdict = lane_resilience.surveiller(
        series,
        "fusionnees",
        ["2026-12-22T10", "2026-12-22T11"],
        _reference(series),
        attendu_mini=0.5,
    )
    assert verdict["signal_faible"] is False


# --- Le rapport ---------------------------------------------------------------


def test_la_ligne_de_rapport_porte_la_lane_et_le_verdict():
    verdicts = [
        {
            "serie": "ouvertes",
            "recent": 0,
            "heures_surveillees": 2,
            "moyenne_reference": 4.0,
            "heures_reference": 24,
            "seuil_franchi": True,
        },
        {
            "serie": "fusionnees",
            "recent": 3,
            "heures_surveillees": 2,
            "moyenne_reference": 2.0,
            "heures_reference": 24,
            "seuil_franchi": False,
        },
    ]
    ligne = lane_resilience.ligne_rapport(LANE, verdicts)
    assert LANE in ligne
    assert "ouvertes=0/2h" in ligne
    assert "ALERTE" in ligne
    assert "fusionnees=3/2h" in ligne


# --- La lecture des PRs -------------------------------------------------------


def _pr(numero: int, corps: str, cree: str = "2026-12-22T10:00:00Z",
        fusionnee: str | None = None) -> dict:
    return {
        "number": numero,
        "createdAt": cree,
        "mergedAt": fusionnee,
        "body": corps,
        "url": f"https://example.invalid/{numero}",
    }


def _runner_pages(pages: list[dict]):
    """Un runner GraphQL qui rend les pages donnees, dans l'ordre."""
    appels: list[list[str]] = []

    def runner(argv, args):
        appels.append(list(args))
        page = pages[min(len(appels) - 1, len(pages) - 1)]
        return 0, json.dumps({"data": {"search": page}}), ""

    return runner, appels


def test_la_lecture_suit_le_curseur_jusqu_a_la_derniere_page():
    pages = [
        {
            "issueCount": 2,
            "nodes": [_pr(1, f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #1\n")],
            "pageInfo": {"hasNextPage": True, "endCursor": "CURSEUR1"},
        },
        {
            "issueCount": 2,
            "nodes": [_pr(2, f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #2\n")],
            "pageInfo": {"hasNextPage": False, "endCursor": None},
        },
    ]
    runner, appels = _runner_pages(pages)
    noeuds = lane_resilience.chercher_prs(26, MAINTENANT, runner=runner)
    assert [noeud["number"] for noeud in noeuds] == [1, 2]
    assert len(appels) == 2
    assert "after=CURSEUR1" in appels[1]


def test_une_recherche_tronquee_leve():
    """La recherche GitHub plafonne a 1 000 resultats : une troncature muette leve."""
    pages = [
        {
            "issueCount": 1200,
            "nodes": [_pr(1, f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #1\n")],
            "pageInfo": {"hasNextPage": False, "endCursor": None},
        },
    ]
    runner, _ = _runner_pages(pages)
    with pytest.raises(RuntimeError):
        lane_resilience.chercher_prs(26, MAINTENANT, runner=runner)


def test_la_recherche_est_bornee_par_les_dates_et_triee():
    captures: list[str] = []

    def runner_capture(argv, args):
        captures.append(" ".join(argv))
        return 0, json.dumps({"data": {"search": {"nodes": [], "pageInfo": {"hasNextPage": False}}}}), ""

    lane_resilience.chercher_prs(26, MAINTENANT, runner=runner_capture)
    assert "updated:" in captures[0]
    assert "sort:updated-desc" in captures[0]


def test_une_lecture_incomplete_leve_au_lieu_de_forger_un_verdict():
    pages = [{"nodes": [], "pageInfo": {"hasNextPage": True, "endCursor": "C"}}]
    runner, _ = _runner_pages(pages)
    with pytest.raises(RuntimeError) as exc:
        lane_resilience.chercher_prs(26, MAINTENANT, runner=runner, pages_max=2)
    assert "incomplete" in str(exc.value)


def test_un_curseur_absent_leve():
    pages = [{"nodes": [], "pageInfo": {"hasNextPage": True, "endCursor": None}}]
    runner, _ = _runner_pages(pages)
    with pytest.raises(RuntimeError) as exc:
        lane_resilience.chercher_prs(26, MAINTENANT, runner=runner)
    assert "endCursor" in str(exc.value)


def test_une_requete_qui_echoue_ne_forge_pas_de_verdict():
    def runner(argv, args):
        return 1, "", "boom"

    with pytest.raises(RuntimeError):
        lane_resilience.chercher_prs(26, MAINTENANT, runner=runner)


# --- La lecture des claims ----------------------------------------------------


def _commentaire(corps: str, cree: str = "2026-12-22T10:15:00Z") -> dict:
    return {
        "body": corps,
        "createdAt": cree,
        "updatedAt": cree,
        "author": {"login": "jsboige"},
        "url": "https://example.invalid/c",
    }


def test_un_claim_est_lu_dans_le_commentaire():
    commentaires = {
        10: [_commentaire(f"[CLAIMED] lane {LANE} — un grain\n")],
    }
    evenements, ouverts = lane_resilience.claims_de_la_lane(LANE, commentaires, MAINTENANT)
    assert ouverts == 1
    assert ("claims", "2026-12-22T10") in evenements


def test_un_claim_livre_ne_compte_plus():
    commentaires = {
        11: [
            _commentaire(f"[CLAIMED] lane {LANE} — un grain\n"),
            _commentaire(f"[DELIVERED] lane {LANE} — PR #1\n", "2026-12-22T11:00:00Z"),
        ],
    }
    evenements, ouverts = lane_resilience.claims_de_la_lane(LANE, commentaires, MAINTENANT)
    assert ouverts == 0
    # le claim reste un evenement de production : il a ete ouvert
    assert ("claims", "2026-12-22T10") in evenements


def test_un_claim_perime_ne_compte_plus():
    commentaires = {
        12: [_commentaire(f"[CLAIMED] lane {LANE} — un grain\n", "2026-12-19T10:00:00Z")],
    }
    _evenements, ouverts = lane_resilience.claims_de_la_lane(LANE, commentaires, MAINTENANT)
    assert ouverts == 0


def test_le_claim_d_une_autre_lane_ne_compte_pas():
    commentaires = {
        13: [_commentaire(f"[CLAIMED] lane {AUTRE_LANE} — un grain\n")],
    }
    evenements, ouverts = lane_resilience.claims_de_la_lane(LANE, commentaires, MAINTENANT)
    assert ouverts == 0
    assert evenements == []


def test_le_claim_est_lu_dans_le_commentaire_et_pas_dans_le_corps_de_l_issue():
    """Un claim est un commentaire : un corps d'issue n'en porte jamais."""
    commentaires = {
        14: [_commentaire("une issue sans claim\n")],
    }
    _evenements, ouverts = lane_resilience.claims_de_la_lane(LANE, commentaires, MAINTENANT)
    assert ouverts == 0


def test_une_issue_fermee_est_exclue():
    """Une issue fermee ne porte plus de claim : elle est ecartee entierement."""
    commentaires = {
        15: [_commentaire(f"[CLAIMED] lane {LANE} — un grain\n")],
    }
    evenements, ouverts = lane_resilience.claims_de_la_lane(
        LANE, commentaires, MAINTENANT, issues_ouvertes={16},
    )
    assert ouverts == 0
    assert evenements == []


def test_une_issue_ouverte_est_comptee():
    """Meme commentaire, issue encore ouverte : le claim compte."""
    commentaires = {
        15: [_commentaire(f"[CLAIMED] lane {LANE} — un grain\n")],
    }
    evenements, ouverts = lane_resilience.claims_de_la_lane(
        LANE, commentaires, MAINTENANT, issues_ouvertes={15},
    )
    assert ouverts == 1
    assert ("claims", "2026-12-22T10") in evenements


# --- La lecture complete ------------------------------------------------------


def test_lire_evenements_attribue_les_evenements_a_la_lane():
    pages = [
        {
            "nodes": [
                _pr(1, f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #2\n",
                    cree="2026-12-22T11:00:00Z"),
                _pr(2, f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #3\n",
                    cree="2026-12-22T10:00:00Z", fusionnee="2026-12-22T11:30:00Z"),
                _pr(3, f"Grain: DEEP/guard — lane {AUTRE_LANE} — prev: MED/guard #4\n",
                    cree="2026-12-22T10:00:00Z"),
            ],
            "pageInfo": {"hasNextPage": False, "endCursor": None},
        }
    ]
    runner, _ = _runner_pages(pages)
    commentaires = {
        10: [_commentaire(f"[CLAIMED] lane {LANE} — un grain\n")],
        11: [
            _commentaire(f"[CLAIMED] lane {LANE} — un grain\n"),
            _commentaire(f"[DELIVERED] lane {LANE} — PR #2\n", "2026-12-22T11:00:00Z"),
        ],
        12: [_commentaire("une issue sans claim\n")],
    }
    prs_lues, claims, claims_ouverts = lane_resilience.lire_evenements(
        LANE,
        maintenant=MAINTENANT,
        runner=runner,
        fetch_comments=lambda repo, now, peremption_heures=0.0: commentaires,
        fetch_issues=lambda repo: {10: {}, 11: {}, 12: {}},
    )
    assert ("ouvertes", "2026-12-22T11") in prs_lues
    assert ("fusionnees", "2026-12-22T11") in prs_lues
    assert ("ouvertes", "2026-12-22T10") in prs_lues
    assert len(prs_lues) == 3
    assert ("claims", "2026-12-22T10") in claims
    assert claims_ouverts == 1


def test_lire_evenements_ecarte_un_claim_sur_une_issue_fermee():
    """Le filtre des issues ouvertes est branche sur la lecture complete."""
    pages = [
        {
            "nodes": [],
            "pageInfo": {"hasNextPage": False, "endCursor": None},
        }
    ]
    runner, _ = _runner_pages(pages)
    commentaires = {
        10: [_commentaire(f"[CLAIMED] lane {LANE} — un grain\n")],
    }
    _prs_lues, claims, claims_ouverts = lane_resilience.lire_evenements(
        LANE,
        maintenant=MAINTENANT,
        runner=runner,
        fetch_comments=lambda repo, now, peremption_heures=0.0: commentaires,
        fetch_issues=lambda repo: {11: {}},
    )
    assert claims == []
    assert claims_ouverts == 0


def test_lire_evenements_leve_si_la_lecture_des_prs_est_incomplete():
    pages = [{"nodes": [], "pageInfo": {"hasNextPage": True, "endCursor": "C"}}]
    runner, _ = _runner_pages(pages)
    with pytest.raises(RuntimeError):
        lane_resilience.lire_evenements(
            LANE,
            maintenant=MAINTENANT,
            runner=runner,
            pages_max=2,
            fetch_comments=lambda repo, now, peremption_heures=0.0: {},
            fetch_issues=lambda repo: {},
        )


# --- La commande --------------------------------------------------------------


class _HorlogeFixe(datetime):
    """Un `datetime` fige : la commande se mesure sur une heure connue."""

    @classmethod
    def now(cls, tz=None):
        return MAINTENANT


def test_la_commande_rend_0_sans_alerte(monkeypatch, capsys):
    def fake_lire(lane, **kwargs):
        return ([], [], 0)

    monkeypatch.setattr(lane_resilience, "lire_evenements", fake_lire)
    monkeypatch.setattr(lane_resilience, "datetime", _HorlogeFixe)
    code = lane_resilience.main(["--lane", LANE])
    assert code == 0
    assert LANE in capsys.readouterr().out


def test_la_commande_rend_2_quand_le_seuil_est_franchi(monkeypatch):
    def fake_lire(lane, **kwargs):
        # 4 PRs par heure sur les 24 h COMPLETES de reference, puis silence
        # sur les deux heures surveillees.
        evenements = []
        for heures in range(3, 27):
            moment = MAINTENANT.replace(minute=0, second=0, microsecond=0)
            moment = moment - lane_resilience.timedelta(hours=heures)
            for _ in range(4):
                evenements.append(("ouvertes", moment.strftime("%Y-%m-%dT%H")))
        return (evenements, [], 3)

    monkeypatch.setattr(lane_resilience, "lire_evenements", fake_lire)
    monkeypatch.setattr(lane_resilience, "datetime", _HorlogeFixe)
    code = lane_resilience.main(["--lane", LANE])
    assert code == 2


def test_la_commande_rend_1_si_la_mesure_echoue(monkeypatch):
    def fake_lire(lane, **kwargs):
        raise RuntimeError("reseau muet")

    monkeypatch.setattr(lane_resilience, "lire_evenements", fake_lire)
    monkeypatch.setattr(lane_resilience, "datetime", _HorlogeFixe)
    assert lane_resilience.main(["--lane", LANE]) == 1


def test_le_rapport_json_porte_la_fenetre_mesuree(monkeypatch, capsys):
    def fake_lire(lane, **kwargs):
        return ([], [], 0)

    monkeypatch.setattr(lane_resilience, "lire_evenements", fake_lire)
    monkeypatch.setattr(lane_resilience, "datetime", _HorlogeFixe)
    lane_resilience.main(["--lane", LANE, "--json"])
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["fenetre_heures"] == 26
    assert rapport["heures_surveillees"] == 2
    assert rapport["heures_reference"] == 24
    assert len(rapport["series"]) == 26
    assert "2026-12-22T12" not in rapport["series"]


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
