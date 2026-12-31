"""Tests de l'organe Sante v1 (#32605, pli 2).

Couvre le classement par titre (ordre de precedence, accents, frontieres
de mots), la clef de tirage, l'echantillonnage (quotas, compléments, pas
de doublon), la comparaison des issues ouvertes et la trajectoire
d'une issue synthetique.
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts" / "ci"))

import sante_v1_capture  # noqa: E402
from sante_v1_capture import (  # noqa: E402
    FENETRES,
    agreger,
    classer,
    cle_tirage,
    comparaison_ouvertes,
    echantillonner,
    etendue,
    evenements,
    mediane,
    normaliser,
    trajectoire,
)


def test_normaliser_accents_et_casse() -> None:
    assert normaliser("  RÉNOMMAGE  du   Dossier ") == "renommage du dossier"


def test_classement_precedence_portages_avant_gouvernance() -> None:
    # "portage" (famile 1) gagne sur "script" (famille 2)
    assert classer("Portage Rust d'un script") == "Portages"


def test_classement_frontiere_de_mot_ci() -> None:
    assert classer("recit du projet") == "Hors motif"
    assert classer("CI au long cours") == "Gouvernance"
    assert classer("le harnais de CI") == "Gouvernance"


def test_classement_familles() -> None:
    assert classer("Migration du dossier") == "Consolidation"
    assert classer("Theoreme de Lean") == "Recherche"
    assert classer("Nouveau carnet capstone") == "Creation pedagogique"
    assert classer("Cafe") == "Hors motif"


def test_cle_tirage_est_sha256_du_protocole() -> None:
    assert cle_tirage(42) == hashlib.sha256(b"coursia-sante-v1:42").hexdigest()
    assert len(cle_tirage(1)) == 64


def _issue(numero: int, fenetre: str, titre: str = "Portage Rust numero") -> dict:
    return {
        "number": numero,
        "title": f"{titre} {numero}",
        "created_at": "2026-09-02T00:00:00Z",
        "closed_at": "2026-09-05T00:00:00Z",
        "state": "closed",
        "state_reason": "completed",
        "comments": 2,
        "_fenetre": fenetre,
    }


def test_echantillon_quotas_et_pas_de_doublon() -> None:
    issues = [
        _issue(numero, "2026-09-01..2026-09-07") for numero in range(1, 61)
    ]
    tirage = echantillonner(issues)
    assert tirage["total_tire"] == 10
    assert len({i["number"] for i in tirage["echantillon"]}) == 10
    # septembre : 3 cas, dans l'ordre croissant des empreintes
    attendus = sorted(issues, key=lambda i: cle_tirage(i["number"]))[:3]
    obtenus = [
        i
        for i in tirage["echantillon"]
        if i["fenetre"] == "2026-09-01..2026-09-07"
    ]
    assert [i["number"] for i in obtenus] == [i["number"] for i in attendus]


def test_echantillon_completion_hors_periode() -> None:
    # seulement 2 candidats pour septembre : 3 pris, 1 complete hors periode
    issues = [
        _issue(1, "2026-09-01..2026-09-07"),
        _issue(2, "2026-09-01..2026-09-07"),
        *[_issue(n, "2026-10-19..2026-10-25") for n in range(3, 13)],
        *[_issue(n, "2026-12-01..2026-12-07") for n in range(13, 21)],
    ]
    tirage = echantillonner(issues)
    assert tirage["total_tire"] == 10
    assert len({i["number"] for i in tirage["echantillon"]}) == 10
    septembre = [
        i for i in tirage["echantillon"] if i["fenetre"] == "2026-09-01..2026-09-07"
    ]
    assert len([i for i in septembre if not i["complement"]]) == 2
    assert len([i for i in septembre if i["complement"]]) == 1


def test_comparaison_ouvertes_premier_cas_par_famille() -> None:
    issues = [
        {**_issue(11, "2026-09-01..2026-09-07"), "state": "open"},
        {**_issue(12, "2026-09-01..2026-09-07"), "state": "open"},
    ]
    cases = comparaison_ouvertes(issues)
    assert len(cases) == 1
    assert cases[0]["famille"] == "Portages"
    assert cases[0]["number"] == sorted(
        issues, key=lambda i: cle_tirage(i["number"])
    )[0]["number"]


def test_mediane_et_etendue() -> None:
    assert mediane([1.0, 2.0, 3.0]) == 2.0
    assert mediane([1.0, 2.0, 3.0, 4.0]) == 2.5
    assert mediane([]) is None
    assert etendue([1.0, 5.0]) == 4.0
    assert etendue([]) is None


def test_trajectoire_reprises_inactivite_et_bots() -> None:
    issue = {
        "number": 1,
        "title": "x",
        "created_at": "2026-09-01T00:00:00Z",
        "closed_at": "2026-09-10T00:00:00Z",
        "state_reason": "completed",
        "famille": "Portages",
        "fenetre": "2026-09-01..2026-09-07",
    }
    evenements = {
        "commentaires": [
            ("2026-09-01T01:00:00Z", "myia-po-2023", "[CLAIMED] lane x"),
            ("2026-09-08T01:00:00Z", "github-actions[bot]", "CI ok"),
        ],
        "prs": {
            12: {
                "numero": 12,
                "state": "closed",
                "merged_at": "2026-09-09T00:00:00Z",
                "titre": "pr",
            }
        },
    }
    t = trajectoire(issue, evenements)
    assert t["reprises"] == 1
    assert t["inactivite_totale_h"] > 24
    assert t["commentaires_bot"] == 1
    assert t["commentaires_fond"] == 1
    assert t["prs_merged"] == 1
    assert t["marqueurs"]["CLAIMED"] == 1
    assert t["couverture"]["delivered"] is False
    assert t["derive_fermeture_h"] == 47.0


def test_agreger_mediane_par_famille() -> None:
    lot = [
        {
            "famille": "Portages",
            "delai_total_h": 10.0,
            "derive_fermeture_h": 1.0,
            "inactivite_totale_h": 5.0,
            "reprises": 0,
            "commentaires": 2,
            "commentaires_bot": 0,
            "prs_referencees": 1,
            "couverture": {"commentaire": True, "pr_referencee": True, "delivered": True},
            "state_reason": "completed",
        },
        {
            "famille": "Portages",
            "delai_total_h": 20.0,
            "derive_fermeture_h": 3.0,
            "inactivite_totale_h": 9.0,
            "reprises": 2,
            "commentaires": 4,
            "commentaires_bot": 1,
            "prs_referencees": 3,
            "couverture": {"commentaire": True, "pr_referencee": True, "delivered": False},
            "state_reason": "not_planned",
        },
    ]
    agg = agreger(lot)["Portages"]
    assert agg["effectif"] == 2
    assert agg["delai_total_median_h"] == 15.0
    assert agg["closes_completed"] == 1
    assert agg["couverture_delivered"] == 1


def test_fenetres_quotas_du_protocole() -> None:
    assert [quota for _d, _f, quota in FENETRES] == [3, 3, 4]


def test_evenements_ecarte_les_renvois_venus_d_une_issue(monkeypatch) -> None:
    # GitHub range sous "cross-referenced" les renvois d'une PR ET d'une issue
    renvois = [
        {"num": 101, "est_pr": True, "state": "closed", "merged": "2026-09-03T00:00:00Z"},
        {"num": 102, "est_pr": True, "state": "closed", "merged": None},
        {"num": 103, "est_pr": False, "state": "open", "merged": None},
    ]

    def faux_gh(args: list[str]) -> str:
        if any("timeline" in a for a in args):
            return "\n".join(json.dumps(r) for r in renvois)
        return ""

    monkeypatch.setattr(sante_v1_capture, "_gh", faux_gh)
    prs = evenements(7)["prs"]
    assert sorted(prs) == [101, 102]
    assert prs[101]["merged_at"] is not None
