#!/usr/bin/env python3
"""Tests de l'organe de resilience des lanes (#28115).

Aucune requete reseau : le runner GitHub est injecte, la serie horaire est
synthetique. Les seuils sont verifies sur une serie construite a la main --
une alerte prouvee par un calcul, pas par une esperience.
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


# --- Les heures -------------------------------------------------------------


def test_une_horodatage_iso_donne_l_heure_utc():
    assert lane_resilience._heure("2026-12-22T10:24:31Z") == "2026-12-22T10"


def test_un_horodatage_naif_est_lu_en_utc():
    assert lane_resilience._heure("2026-12-22T10:24:31") == "2026-12-22T10"


def test_un_horodatage_illisible_rend_none():
    assert lane_resilience._heure("pas une date") is None
    assert lane_resilience._heure(None) is None


# --- La serie horaire --------------------------------------------------------


def test_la_serie_n_a_pas_de_trou():
    evenements = [("ouvertes", "2026-12-22T11"), ("ouvertes", "2026-12-22T11")]
    series = lane_resilience._replier_heures(evenements, MAINTENANT, 4)
    assert len(series) == 4
    assert series["2026-12-22T11"]["ouvertes"] == 2
    assert series["2026-12-22T10"]["ouvertes"] == 0
    assert set(series) == {
        "2026-12-22T09",
        "2026-12-22T10",
        "2026-12-22T11",
        "2026-12-22T12",
    }


def test_un_evenement_hors_fenetre_est_ignore():
    series = lane_resilience._replier_heures(
        [("ouvertes", "2026-12-20T10")], MAINTENANT, 4
    )
    assert sum(ligne["ouvertes"] for ligne in series.values()) == 0


def test_la_reference_exclut_les_heures_surveillees():
    series = {
        "2026-12-22T09": {"ouvertes": 6},
        "2026-12-22T10": {"ouvertes": 6},
        "2026-12-22T11": {"ouvertes": 0},
        "2026-12-22T12": {"ouvertes": 0},
    }
    # Reference de 2 h se terminant 2 h avant maintenant : les heures 09 et
    # 10 -- l'activite d'avant la chute -- et non les heures surveillees.
    moyenne = lane_resilience.moyenne_serie(
        series, "ouvertes", MAINTENANT, heures_reference=2, exclure_heures=2
    )
    assert moyenne == 6.0
    # Sans exclusion, la reference porte les heures surveillees : la chute
    # s'annulerait elle-meme dans sa propre reference.
    moyenne_avec = lane_resilience.moyenne_serie(
        series, "ouvertes", MAINTENANT, heures_reference=2, exclure_heures=0
    )
    assert moyenne_avec == 0.0


# --- Le seuil d'alerte -------------------------------------------------------


def _series_constantes(valeur: int, heures: int = 26) -> dict[str, dict[str, int]]:
    return {
        (MAINTENANT.replace(minute=0, second=0, microsecond=0)
         - lane_resilience.timedelta(hours=heures - 1 - i)).strftime("%Y-%m-%dT%H"):
        {"ouvertes": valeur}
        for i in range(heures)
    }


def test_une_chute_franchit_le_seuil():
    series = _series_constantes(4)
    for heure in ("2026-12-22T11", "2026-12-22T12"):
        series[heure]["ouvertes"] = 0
    verdict = lane_resilience.surveiller(series, "ouvertes", MAINTENANT)
    assert verdict["seuil_franchi"] is True
    assert verdict["recent"] == 0
    assert verdict["recent_par_heure"] == 0
    assert verdict["moyenne_reference"] == 4.0
    assert "moitie" in verdict["raison"]


def test_une_serie_saine_ne_franchit_pas_le_seuil():
    series = _series_constantes(4)
    verdict = lane_resilience.surveiller(series, "ouvertes", MAINTENANT)
    assert verdict["seuil_franchi"] is False
    assert verdict["raison"] == ""


def test_une_serie_sans_referenciaire_ne_forge_pas_d_alerte():
    series = _series_constantes(0)
    verdict = lane_resilience.surveiller(series, "ouvertes", MAINTENANT)
    assert verdict["moyenne_reference"] == 0
    assert verdict["seuil_franchi"] is False


def test_le_seuil_est_configurable():
    series = _series_constantes(4)
    for heure in ("2026-12-22T11", "2026-12-22T12"):
        series[heure]["ouvertes"] = 1
    # 1 / h sur les heures surveillees, reference 4 / h : 1 < 0,5 * 4.
    verdict = lane_resilience.surveiller(series, "ouvertes", MAINTENANT)
    assert verdict["seuil_franchi"] is True
    assert verdict["seuil"] == 0.5


def test_la_comparaison_se_fait_entre_rythmes_et_non_entre_un_total_et_une_moyenne():
    # 3 evenements sur 2 h surveillees = 1,5 / h ; reference 4 / h -> 1,5 < 2.
    series = _series_constantes(4)
    series["2026-12-22T11"]["ouvertes"] = 0
    series["2026-12-22T12"]["ouvertes"] = 3
    verdict = lane_resilience.surveiller(series, "ouvertes", MAINTENANT)
    assert verdict["recent"] == 3
    assert verdict["recent_par_heure"] == 1.5
    assert verdict["seuil_franchi"] is True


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


# --- La lecture des faits ----------------------------------------------------


def _runner_factice(reponses: dict[str, dict]):
    def runner(argv, args):
        requete = ""
        for element in argv:
            if element.startswith("q="):
                requete = element[2:]
        for clef, noeuds in reponses.items():
            if clef in requete:
                return 0, json.dumps({"data": {"search": {"nodes": noeuds}}}), ""
        return 0, json.dumps({"data": {"search": {"nodes": []}}}), ""

    return runner


def test_la_lecture_attribue_les_evenements_a_la_lane():
    prs = [
        {
            "number": 1,
            "createdAt": "2026-12-22T11:00:00Z",
            "mergedAt": None,
            "body": f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #2\n",
            "url": "https://example.invalid/1",
        },
        {
            "number": 2,
            "createdAt": "2026-12-22T10:00:00Z",
            "mergedAt": "2026-12-22T11:30:00Z",
            "body": f"Grain: DEEP/guard — lane {LANE} — prev: MED/guard #3\n",
            "url": "https://example.invalid/2",
        },
        {
            "number": 3,
            "createdAt": "2026-12-22T10:00:00Z",
            "mergedAt": None,
            "body": f"Grain: DEEP/guard — lane {AUTRE_LANE} — prev: MED/guard #4\n",
            "url": "https://example.invalid/3",
        },
    ]
    issues = [
        {
            "number": 10,
            "createdAt": "2026-12-22T10:15:00Z",
            "body": f"[CLAIMED] lane {LANE} — un grain\n",
            "url": "https://example.invalid/10",
        },
        {
            "number": 11,
            "createdAt": "2026-12-22T10:20:00Z",
            "body": f"[CLAIMED] lane {LANE} — un grain\n[DELIVERED] lane {LANE}\n",
            "url": "https://example.invalid/11",
        },
        {
            "number": 12,
            "createdAt": "2026-12-22T10:30:00Z",
            "body": "une issue sans claim\n",
            "url": "https://example.invalid/12",
        },
    ]
    runner = _runner_factice({"is:pr": prs, "is:issue": issues})
    prs_lues, claims, claims_ouverts = lane_resilience.lire_evenements(
        LANE, runner=runner, pages=1
    )
    assert ("ouvertes", "2026-12-22T11") in prs_lues
    assert ("fusionnees", "2026-12-22T11") in prs_lues
    assert ("ouvertes", "2026-12-22T10") in prs_lues
    assert len(prs_lues) == 3
    assert claims == [("claims", "2026-12-22T10"), ("claims", "2026-12-22T10")]
    assert claims_ouverts == 1


def test_une_requete_qui_echoue_ne_forge_pas_de_verdict():
    def runner(argv, args):
        return 1, "", "boom"

    with pytest.raises(RuntimeError):
        lane_resilience.lire_evenements(LANE, runner=runner, pages=1)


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
        # 4 PRs par heure sur les 24 h de reference, puis silence.
        evenements = []
        for heures in range(2, 26):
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


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
