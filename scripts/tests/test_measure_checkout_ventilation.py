"""Tests de la ventilation du checkout par runner et par famille de slots.

Ce fichier existe parce que `test_measure_checkout_p90.py` atteignait 854
lignes -- au-dessus du plafond des 800 lignes que le cliquet des scripts
neufs (#26364) oppose. La ventilation a sa place ici : elle est la SEULE
partie du rapport qui parle d'hote, et son test est un test de bout en bout
(le rapport entier), pas un test de la couche pure.

La couche pure elle-meme (les fonctions sans reseau) a ses tests dans
`test_checkout_mesure.py`.
"""
from __future__ import annotations

import sys
import urllib.parse
from datetime import datetime, timedelta, timezone
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import measure_checkout_p90 as mcp  # noqa: E402


def _job(job_id, checkout_min, job_min):
    """Un job de `job_min` minutes ; `checkout_min=None` = sans etape de checkout."""
    base = datetime(2026, 11, 1, tzinfo=timezone.utc)
    steps = (
        [
            {
                "name": "Checkout repository",
                "started_at": base.strftime(mcp.FMT),
                "completed_at": (base + timedelta(minutes=checkout_min)).strftime(mcp.FMT),
            }
        ]
        if checkout_min is not None
        else []
    )
    return {
        "id": job_id,
        "started_at": base.strftime(mcp.FMT),
        "completed_at": (base + timedelta(minutes=job_min)).strftime(mcp.FMT),
        "steps": steps,
    }


def _job_runner(job_id, checkout_min, job_min, runner):
    """Un job comme `_job`, avec le runner qui l'a porte."""
    job = _job(job_id, checkout_min, job_min)
    job["labels"] = ["self-hosted"]
    job["runner_name"] = runner
    return job


def test_le_rapport_ventile_le_checkout_par_runner_et_par_hote(monkeypatch, capsys):
    """La duree de checkout se lit PAR QUI l'a payee, pas seulement par pool.

    Le pool dit ce que le job a demande ; il ne dit pas si un hote est lent.
    Un pool peut melanger un runner lent et des runners rapides : sans la
    ventilation par runner, la question "quel hote est le point chaud" n'a
    pas de reponse dans l'artefact.

    La ventilation ne doit surtout pas couter un appel de plus : les donnees
    sont celles du meme passage.
    """
    import json

    now = datetime.now(timezone.utc).replace(microsecond=0)
    runs = [
        {
            "id": 1,
            "name": "Garde",
            "event": "pull_request",
            "created_at": (now - timedelta(seconds=40)).strftime(mcp.FMT),
        },
        {
            "id": 2,
            "name": "Garde",
            "event": "pull_request",
            "created_at": (now - timedelta(seconds=30)).strftime(mcp.FMT),
        },
        {
            "id": 3,
            "name": "Garde",
            "event": "pull_request",
            "created_at": (now - timedelta(seconds=20)).strftime(mcp.FMT),
        },
        {
            "id": 4,
            "name": "Garde",
            "event": "pull_request",
            "created_at": (now - timedelta(seconds=10)).strftime(mcp.FMT),
        },
    ]
    jobs = {
        # Deux slots du meme hote WSL : le deuxieme est lent.
        1: [_job_runner(11, 8.0, 10.0, "myia-po-2026-wsl-3")],
        2: [_job_runner(12, 4.0, 10.0, "myia-po-2026-wsl-4")],
        # Un autre hote, rapide.
        3: [_job_runner(13, 1.0, 10.0, "myia-ai-01-wsl-1")],
        # Un job qui n'a jamais demarre : pas de runner, pas une duree nulle.
        4: [_job_runner(14, 2.0, 10.0, None)],
    }
    appels = []

    def api(url):
        appels.append(url)
        if "/jobs?" in url:
            run_id = int(url.split("/runs/")[1].split("/")[0])
            return {"total_count": 1, "jobs": jobs[run_id]}
        # La liste des runs est paginee : la page 2 est vide, comme le rend
        # l'API quand la liste est epuisee.
        params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
        page = int(params.get("page", ["1"])[0])
        return {
            "total_count": len(runs),
            "workflow_runs": runs if page == 1 else [],
        }

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "4"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    ventilation = report["ventilation_par_runner"]

    # Aucun appel de plus pour la ventilation : les pages de listing sont
    # celles que la mesure fait de toute facon (la fenetre est bornee cote
    # client, donc la liste est parcourue jusqu'a sa page vide), et un seul
    # appel de jobs par run.
    assert len([url for url in appels if "/jobs?" in url]) == 4
    assert len([url for url in appels if "/jobs?" not in url]) == 2

    par_runner = {ligne["cle"]: ligne for ligne in ventilation["par_runner"]}
    assert par_runner["myia-po-2026-wsl-3"]["mediane"] == 0.8
    assert par_runner["myia-po-2026-wsl-3"]["checkout_med_min"] == 8.0
    assert par_runner["myia-po-2026-wsl-4"]["checkout_med_min"] == 4.0
    # Un job sans runner est un runner `inconnu` : il ne disparait pas.
    assert "inconnu" in par_runner

    # La famille de slots regroupe les slots d'un meme hote : c'est a cette
    # echelle qu'un geste se prend.
    par_hote = {ligne["cle"]: ligne for ligne in ventilation["par_hote"]}
    hote_po_2026 = par_hote["myia-po-2026-wsl"]
    assert hote_po_2026["jobs_vus"] == 2
    assert hote_po_2026["jobs"] == 2
    assert hote_po_2026["checkout_med_min"] == 6.0
    assert hote_po_2026["part_du_temps_total"] == 0.6

    # Les lignes sont classees par temps total consomme : l'ordre qui rend
    # la liste decidable sans la trier a la main.
    parts = [ligne["part_du_temps_total"] for ligne in ventilation["par_hote"]]
    assert parts == sorted(parts, reverse=True)

    # La ventilation est la MEME mesure que `par_pool`, pas une autre.
    par_pool = report["part_du_checkout"]["par_pool"]["self-hosted"]
    somme_par_runner = sum(
        ligne["checkout_min_somme"] for ligne in ventilation["par_runner"]
    )
    assert par_pool["checkout_min_somme"] == somme_par_runner
