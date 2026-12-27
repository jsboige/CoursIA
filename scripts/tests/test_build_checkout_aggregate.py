"""Le generateur d'agregat de la mesure du checkout (#29743).

L'agregat de reference du 2026-11-30 avait ete ecrit a la main a partir de
la sortie de l'instrument : une enveloppe ecrite a la main n'est pas
rejouable, et la relecture de l'artefact restait une inference. Ces tests
couvrent le generateur qui remplace cette construction.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import build_checkout_aggregate as bca


def _instrument() -> dict:
    """Un rapport de l'instrument, avec la ventilation workflow x pool."""
    return {
        "repo": "jsboige/CoursIA",
        "measured_at": "2026-12-01T10:00:00Z",
        "window_requested_hours": 24,
        "window_created_since": "2026-11-29T21:55:00Z",
        "window_created_until": "2026-11-30T21:55:00Z",
        "window_complete": True,
        "window_complete_note": "Toutes les pages filtrees ont ete lues.",
        "event_filter": "pull_request",
        "seuil_checkout_lent_min": 3.0,
        "checkouts_lents": 1,
        "checkouts_lents_detail": [{"workflow": "A", "checkout_min": 4.55}],
        "window_covered": {
            "from": "2026-11-29T22:05:05Z",
            "to": "2026-11-30T21:49:07Z",
        },
        "selection": {
            "methode": "tirage_aleatoire_sans_remise",
            "runs_dans_la_fenetre": 11666,
            "runs_inspectes": 80,
            "note": "Les sommes par workflow se lisent a l'echelle de l'echantillon.",
        },
        "part_du_checkout": {
            "definition": "duree de l'etape de checkout / duree du job",
            "critere": {"verdict": "NON ATTEINT", "statut": "ETABLI"},
            "par_workflow_pool": {
                "definition": "ventilation workflow x pool",
                "colonnes": list(bca.COLONNES_WORKFLOW_POOL),
                "lignes": [
                    {
                        "workflow": "A",
                        "pool": "hebergement",
                        "jobs_vus": 5,
                        "jobs": 3,
                        "mediane": 0.8,
                        "p90": 0.9,
                        "checkout_min_somme": 8.0,
                        "job_min_somme": 10.0,
                        "part_du_temps_total": 0.8,
                        "ic95_mediane": [0.5, 0.9],
                    },
                    {
                        "workflow": "A",
                        "pool": "self-hosted",
                        "jobs_vus": 7,
                        "jobs": 4,
                        "mediane": 0.1,
                        "p90": 0.2,
                        "checkout_min_somme": 2.0,
                        "job_min_somme": 20.0,
                        "part_du_temps_total": 0.1,
                        "ic95_mediane": [0.05, 0.2],
                    },
                ],
            },
        },
        "rows": [
            {
                "workflow": "A",
                "jobs": 12,
                "checkout_med_min": 0.1,
                "checkout_p90_min": 0.9,
                "checkout_max_min": 0.9,
                "checkout_min_somme": 10.0,
                "job_min_somme": 30.0,
                "checkout_share_du_temps": 0.333,
            },
            {
                "workflow": "B",
                "jobs": 1,
                "checkout_med_min": 0.2,
                "checkout_p90_min": 0.2,
                "checkout_max_min": 0.2,
                "checkout_min_somme": 1.0,
                "job_min_somme": 5.0,
                "checkout_share_du_temps": 0.2,
            },
        ],
    }


def test_l_agregat_expose_la_ventilation_workflow_pool():
    """La ventilation est dans l'agregat, avec ses colonnes et sa definition."""
    agregat = bca.agregat(_instrument(), "artifact", "#22469", "lane", "commande")
    ventilation = agregat["par_workflow_pool"]
    assert ventilation["colonnes"] == list(bca.COLONNES_WORKFLOW_POOL)
    assert "workflow x pool" in ventilation["definition"]
    # Les cellules sont classees par cout de checkout cumule, decroissant.
    assert [ligne[0] for ligne in ventilation["lignes"]] == ["A", "A"]
    assert [ligne[1] for ligne in ventilation["lignes"]] == ["hebergement", "self-hosted"]
    # La cellule porte le pool ET le workflow : l'association se lit.
    assert ventilation["lignes"][0][0:2] == ["A", "hebergement"]
    assert ventilation["lignes"][0][3] == 3


def test_l_agregat_conserve_la_fenetre_le_declencheur_et_le_critere():
    agregat = bca.agregat(_instrument(), "artifact", "#22469", "lane", "commande")
    assert agregat["artifact"] == "artifact"
    assert agregat["issue"] == "#22469"
    assert agregat["lane"] == "lane"
    assert agregat["produit_par"] == "commande"
    fenetre = agregat["fenetre"]
    assert fenetre["heures"] == 24
    assert fenetre["depuis"] == "2026-11-29T21:55:00Z"
    assert fenetre["jusqu_a"] == "2026-11-30T21:55:00Z"
    assert fenetre["runs_dans_la_fenetre"] == 11666
    assert fenetre["runs_inspectes"] == 80
    # Le declencheur Actions fait partie de la population mesuree.
    assert fenetre["evenement"] == "pull_request"
    # Le verdict du critere est celui de l'instrument, avec son statut.
    assert agregat["part_du_checkout"]["critere"]["verdict"] == "NON ATTEINT"
    assert agregat["part_du_checkout"]["critere"]["statut"] == "ETABLI"
    # Le tableau par workflow garde ses colonnes et se classe par cout.
    assert agregat["par_workflow"]["colonnes"] == list(bca.COLONNES_WORKFLOW)
    assert agregat["par_workflow"]["lignes"][0][0] == "A"


def test_le_generateur_refuse_un_rapport_incomplet(tmp_path, capsys):
    """Un rapport sans la ventilation n'est pas un rapport d'instrument a jour."""
    rapport = _instrument()
    del rapport["part_du_checkout"]["par_workflow_pool"]
    source = tmp_path / "rapport.json"
    source.write_text(json.dumps(rapport), encoding="utf-8")
    code = bca.main(
        [
            "--instrument",
            str(source),
            "--artifact",
            "a",
            "--lane",
            "l",
            "--commande",
            "c",
        ]
    )
    assert code == 2
    assert "ventilation" in capsys.readouterr().err


def test_le_generateur_ecrit_un_agregat_rejouable(tmp_path, capsys):
    source = tmp_path / "rapport.json"
    source.write_text(json.dumps(_instrument()), encoding="utf-8")
    destination = tmp_path / "agregat.json"
    code = bca.main(
        [
            "--instrument",
            str(source),
            "--artifact",
            "checkout_22469_routing_2026-12-01",
            "--issue",
            "#22469",
            "--lane",
            "myia-ai-01:CoursIA-2",
            "--commande",
            "scripts/ci/measure_checkout_p90.py --hours 24 --sample 80",
            "--out",
            str(destination),
        ]
    )
    assert code == 0
    assert destination.exists()
    agregat = json.loads(destination.read_text(encoding="utf-8"))
    assert agregat["artifact"] == "checkout_22469_routing_2026-12-01"
    assert agregat["par_workflow_pool"]["lignes"]
    # Le meme rapport donne le meme agregat : la generation est pure.
    second = tmp_path / "agregat2.json"
    bca.main(
        [
            "--instrument",
            str(source),
            "--artifact",
            "checkout_22469_routing_2026-12-01",
            "--issue",
            "#22469",
            "--lane",
            "myia-ai-01:CoursIA-2",
            "--commande",
            "scripts/ci/measure_checkout_p90.py --hours 24 --sample 80",
            "--out",
            str(second),
        ]
    )
    assert second.read_text(encoding="utf-8") == destination.read_text(encoding="utf-8")
