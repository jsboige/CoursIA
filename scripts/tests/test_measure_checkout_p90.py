"""Tests de l'instrument de mesure de la duree du checkout (P1 du plan).

L'instrument ne se teste pas en l'executant contre l'API -- ce serait une
mesure, pas un test. Ce qui est teste ici, c'est ce qui **decide** de la
mesure :

1. **Le filtre de fenetre est reellement applique.** La forme
   `created%3E={since}` se decode en une cle `created>` que l'API ignore :
   l'instrument mesurait alors n'importe quelle fenetre, pendant que son
   rapport annoncait la fenetre demandee. Mesure du 2026-11-09 : 2 500 runs
   non filtres contre 733 filtres sur la meme fenetre de 2 h. Le test
   verifie la **chaine construite**, decodee par le parseur de requete.
2. **L'etape de heal est reconnue**, et pas seulement celle du checkout :
   c'est l'etape que la phase P1 deplace le cout vers, et un instrument qui
   ne la verrait pas lirait ce deplacement comme un gain.
3. **Les fonctions pures** (percentile, minutes, detection d'etape) ont un
   comportement explicite sur les cas limites.
4. **L'echantillon porte sur toute la fenetre**, et la part mediane du
   checkout est rendue sous les deux populations que le critere de #22469
   peut viser. La mesure du 2026-11-12 lisait une mediane nulle sur les seuls
   1 000 runs les plus recents (3 h 16 sur 24) ; la base de comparaison de
   l'audit (21 %) venait, elle, d'un echantillon de 4,2 % des jobs.
"""

from __future__ import annotations

import sys
import urllib.parse

import pytest
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import measure_checkout_p90 as mcp  # noqa: E402


# --- Le filtre de fenetre ---------------------------------------------------


def test_le_filtre_de_fenetre_est_reellement_applique() -> None:
    url = mcp.runs_url("2026-11-09T20:00:00Z", 1)
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    # La cle attendue par l'API Actions est `created`, avec l'operateur `>=`
    # dans la valeur. C'est ce qui rend le filtre operant.
    assert params["created"] == [">=2026-11-09T20:00:00Z"]


def test_la_forme_que_l_api_ignore_n_est_plus_utilisee() -> None:
    # `created%3E=` se decode en une cle `created>` : l'API ignore cette
    # cle, et le filtre ne porte alors sur rien.
    url = mcp.runs_url("2026-11-09T20:00:00Z", 1)
    assert "created%3E=" not in url
    assert "created=%3E%3D" in url


def test_l_url_porte_le_declencheur_la_page_et_la_fenetre() -> None:
    url = mcp.runs_url("2026-11-09T20:00:00Z", 3)
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    assert params["event"] == ["pull_request"]
    assert params["page"] == ["3"]
    assert params["per_page"] == ["100"]


# --- Les fonctions pures ----------------------------------------------------


def test_percentile_interpole_sur_une_liste_triee() -> None:
    # La regle de l'instrument est `index = int(fraction * (n - 1))`, donc
    # un p90 sur quatre valeurs est la **troisieme** (index 2), et un median
    # la deuxieme (index 1). Elle n'est pas changee ici : la changer
    # rendrait les mesures anterieures non comparables.
    assert mcp.percentile([1.0, 2.0, 3.0, 4.0], 0.9) == 3.0
    assert mcp.percentile([1.0, 2.0, 3.0, 4.0], 0.5) == 2.0


def test_percentile_ordonne_avant_de_prendre() -> None:
    # Sans tri, l'index 1 de [1, 4, 2, 3] rendrait 4.0 ; avec le tri, il
    # rend 2.0. C'est le tri qui rend la mesure juste.
    assert mcp.percentile([1.0, 4.0, 2.0, 3.0], 0.5) == 2.0


def test_percentile_d_une_liste_vide_vaut_zero() -> None:
    assert mcp.percentile([], 0.9) == 0.0


def test_minutes_calcule_la_duree_entre_deux_horodatages() -> None:
    assert mcp.minutes("2026-11-09T20:00:00Z", "2026-11-09T20:01:30Z") == 1.5


def test_minutes_rend_none_si_la_fin_precede_le_debut() -> None:
    assert mcp.minutes("2026-11-09T20:05:00Z", "2026-11-09T20:00:00Z") is None


def test_minutes_rend_none_sans_horodatage() -> None:
    assert mcp.minutes(None, "2026-11-09T20:00:00Z") is None
    assert mcp.minutes("2026-11-09T20:00:00Z", None) is None


# --- La detection des etapes ------------------------------------------------


def _step(name: str, start: str, end: str) -> dict:
    return {"name": name, "started_at": start, "completed_at": end}


def test_l_etape_de_checkout_est_reconnue() -> None:
    steps = [_step("Checkout repository", "2026-11-09T20:00:00Z", "2026-11-09T20:01:00Z")]
    assert mcp.step_minutes(steps, mcp.CHECKOUT_NAMES) == 1.0


def test_l_etape_de_heal_est_reconnue() -> None:
    steps = [
        _step(
            "Purger un work dir reutilise au graphe incomplet (#15387)",
            "2026-11-09T20:00:00Z",
            "2026-11-09T20:02:00Z",
        )
    ]
    assert mcp.step_minutes(steps, mcp.HEAL_NAMES) == 2.0


def test_le_nom_de_heal_sans_son_numero_d_issue_est_reconnu() -> None:
    # le marqueur est le debut du nom : la queue peut changer sans que la
    # mesure perde son objet.
    steps = [
        _step(
            "Purger un work dir reutilise",
            "2026-11-09T20:00:00Z",
            "2026-11-09T20:02:00Z",
        )
    ]
    assert mcp.step_minutes(steps, mcp.HEAL_NAMES) == 2.0


def test_une_etape_inconnue_rend_none() -> None:
    steps = [_step("Set up Python", "2026-11-09T20:00:00Z", "2026-11-09T20:00:30Z")]
    assert mcp.step_minutes(steps, mcp.CHECKOUT_NAMES) is None
    assert mcp.step_minutes(steps, mcp.HEAL_NAMES) is None


def test_une_liste_d_etapes_vide_rend_none() -> None:
    assert mcp.step_minutes([], mcp.CHECKOUT_NAMES) is None
    assert mcp.step_minutes(None, mcp.HEAL_NAMES) is None

# --- Pagination temporelle -------------------------------------------------


def _fake_actions(runs):
    """API triee de la plus recente a la plus ancienne, plafonnee a 1000."""
    calls = []

    def api(url):
        params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
        lo, hi = params["created"][0].split("..")
        page = int(params["page"][0])
        calls.append((lo, hi, page))
        eligible = sorted(
            (r for r in runs if lo <= r["created_at"] <= hi),
            key=lambda r: (r["created_at"], r["id"]), reverse=True,
        )
        capped = eligible[:1000]
        return {"total_count": len(eligible), "workflow_runs": capped[(page - 1) * 100:page * 100]}

    return api, calls


def _run(run_id, second, name="A"):
    from datetime import datetime, timedelta, timezone

    time = datetime(2026, 11, 1, tzinfo=timezone.utc) + timedelta(seconds=second)
    return {"id": run_id, "name": name, "created_at": time.strftime(mcp.FMT)}


def _bounds(last=1499):
    return mcp.ts(_run(0, 0)["created_at"]), mcp.ts(_run(0, last)["created_at"])


def test_1500_runs_sont_collectes_sans_trou_ni_doublon(monkeypatch):
    runs = [_run(i, i) for i in range(1500)]
    api, calls = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds(), 4000)
    assert complete
    assert [r["id"] for r in actual] == list(range(1499, -1, -1))
    assert len(calls) > 10
    assert calls[1][0] == _run(0, 750)["created_at"]
    assert any(lo == _run(0, 0)["created_at"] and hi == _run(0, 749)["created_at"] for lo, hi, _ in calls)


def test_plafond_exact_et_timestamps_identiques(monkeypatch):
    runs = [_run(i, 0) for i in range(1000)]
    api, calls = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds(0), 1000)
    assert complete and len(actual) == 1000
    assert len({r["id"] for r in actual}) == 1000
    assert len(calls) == 10


def test_plafond_indivisible_est_une_erreur(monkeypatch):
    import pytest

    api, _ = _fake_actions([_run(i, 0) for i in range(1001)])
    monkeypatch.setattr(mcp, "gh", api)
    with pytest.raises(RuntimeError, match="meme seconde"):
        mcp.collect_runs(*_bounds(0), 4000)


def test_limite_apres_filtre_workflow_et_temoin_de_troncature(monkeypatch):
    runs = [_run(i, i, "A" if i % 2 else "B") for i in range(1500)]
    api, _ = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds(), 10, "B")
    assert not complete
    assert [r["id"] for r in actual] == list(range(1498, 1478, -2))
    actual, complete = mcp.collect_runs(*_bounds(), 750, "B")
    assert complete and len(actual) == 750


def test_reponse_incomplete_et_erreur_api_ne_sont_pas_masquees(monkeypatch):
    import pytest

    monkeypatch.setattr(mcp, "gh", lambda url: {"total_count": 2, "workflow_runs": [_run(1, 0)]})
    with pytest.raises(RuntimeError, match="nombre de runs incoherent"):
        mcp.collect_runs(*_bounds(0), 5)

    def fail(url):
        raise RuntimeError("API indisponible")

    monkeypatch.setattr(mcp, "gh", fail)
    with pytest.raises(RuntimeError, match="API indisponible"):
        mcp.collect_runs(*_bounds(0), 5)
    with pytest.raises(RuntimeError, match="API indisponible"):
        mcp.collect_jobs(1)


def test_toutes_les_pages_de_jobs_sont_lues(monkeypatch):
    jobs = [{"id": i} for i in range(1, 106)]

    def api(url):
        page = int(urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["page"][0])
        return {"total_count": len(jobs), "jobs": jobs[(page - 1) * 100:page * 100]}

    monkeypatch.setattr(mcp, "gh", api)
    assert mcp.collect_jobs(9) == jobs


def test_rapport_cli_signale_la_limite_et_filtre_avant_le_compte(monkeypatch, capsys):
    import json
    from datetime import datetime, timedelta, timezone

    now = datetime.now(timezone.utc).replace(microsecond=0)
    runs = [
        {"id": i, "name": "cible" if i % 2 else "autre",
         "created_at": (now - timedelta(seconds=i)).strftime(mcp.FMT)}
        for i in range(6)
    ]
    api, _ = _fake_actions(runs)
    job_calls = []

    def dispatch(url):
        if "/jobs?" in url:
            job_calls.append(url)
            return {"total_count": 0, "jobs": []}
        return api(url)

    monkeypatch.setattr(mcp, "gh", dispatch)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "2", "--workflow", "cible"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    assert report["window_complete"] is False
    assert report["runs_inspectes"] == 2
    assert report["workflow_filter"] == "cible"
    assert len(job_calls) == 2 and "/runs/1/" in job_calls[0] and "/runs/3/" in job_calls[1]


def test_un_double_run_et_une_page_de_jobs_vide_sont_refuses(monkeypatch):
    import pytest

    monkeypatch.setattr(mcp, "gh", lambda url: {"total_count": 2, "workflow_runs": [_run(1, 0)] * 2})
    with pytest.raises(RuntimeError, match="duplique"):
        mcp.collect_runs(*_bounds(0), 5)
    monkeypatch.setattr(mcp, "gh", lambda url: {"total_count": 1, "jobs": []})
    with pytest.raises(RuntimeError, match="incomplete"):
        mcp.collect_jobs(1)


def test_jobs_dupliques_entre_pages_interrompent_le_rapport(monkeypatch, tmp_path, capsys):
    import pytest
    from datetime import datetime, timezone

    run = {"id": 42, "name": "A", "created_at": datetime.now(timezone.utc).strftime(mcp.FMT)}
    output = tmp_path / "rapport.json"

    def api(url):
        if "/jobs?" not in url:
            return {"total_count": 1, "workflow_runs": [run]}
        page = int(urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["page"][0])
        ids = range(1, 101) if page == 1 else [100]
        return {"total_count": 101, "jobs": [{"id": i} for i in ids]}

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--out", str(output)])
    with pytest.raises(RuntimeError, match="job duplique"):
        mcp.main()
    assert not output.exists()
    assert not capsys.readouterr().out


@pytest.mark.parametrize("job", [{}, {"id": None}, {"id": "42"}, {"id": True}, {"id": 0}, {"id": -1}, None])
def test_identifiant_de_job_invalide_est_refuse(monkeypatch, job):
    import pytest

    monkeypatch.setattr(mcp, "gh", lambda url: {"total_count": 1, "jobs": [job]})
    with pytest.raises(RuntimeError, match="ID de job invalide"):
        mcp.collect_jobs(42)


# --- Echantillon, populations et declencheur --------------------------------


def _job(job_id, checkout_min, job_min):
    """Un job de `job_min` minutes ; `checkout_min=None` = sans etape de checkout."""
    from datetime import datetime, timedelta, timezone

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


def _api_echantillon(nb_runs):
    """`nb_runs` runs dans l'heure passee, un job par run.

    Un run d'ID impair a une etape de checkout de 10 min sur un job de 20 min
    (part 0,5) ; un run d'ID pair n'a pas d'etape de checkout et dure 5 min.
    """
    from datetime import datetime, timedelta, timezone

    now = datetime.now(timezone.utc).replace(microsecond=0)
    runs = [
        {
            "id": i,
            "name": "A" if i % 2 else "B",
            "created_at": (now - timedelta(seconds=nb_runs - i)).strftime(mcp.FMT),
        }
        for i in range(1, nb_runs + 1)
    ]
    jobs = {
        r["id"]: [_job(10 * r["id"], 10.0 if r["id"] % 2 else None, 20.0 if r["id"] % 2 else 5.0)]
        for r in runs
    }
    listing, _ = _fake_actions(runs)
    job_calls = []

    def api(url):
        if "/jobs?" in url:
            run_id = int(url.split("/runs/")[1].split("/")[0])
            job_calls.append(run_id)
            return {"total_count": 1, "jobs": jobs[run_id]}
        return listing(url)

    return api, job_calls


def test_sans_limite_tous_les_runs_de_la_fenetre_sont_rendus(monkeypatch):
    runs = [_run(i, i) for i in range(1500)]
    api, _ = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds(), None)
    assert complete
    assert [r["id"] for r in actual] == list(range(1499, -1, -1))


def test_le_tirage_est_sans_remise_et_reproductible() -> None:
    runs = [_run(i, i) for i in range(100)]
    premier = mcp.draw_sample(runs, 10, 1)
    assert [r["id"] for r in premier] == [r["id"] for r in mcp.draw_sample(runs, 10, 1)]
    assert [r["id"] for r in premier] != [r["id"] for r in mcp.draw_sample(runs, 10, 2)]
    assert len({r["id"] for r in premier}) == 10
    # Un tirage plus grand que la population rend toute la population.
    assert len(mcp.draw_sample(runs, 100, 1)) == 100
    assert len(mcp.draw_sample(runs, 500, 1)) == 100
    assert mcp.draw_sample([], 5, 1) == []


def test_la_part_mediane_est_rendue_sous_les_deux_populations(monkeypatch, capsys):
    import json

    api, _ = _api_echantillon(40)
    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--sample", "100", "--seed", "7"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    assert report["window_complete"] is True
    assert report["runs_limit"] is None
    assert report["event_filter"] == "pull_request"
    selection = report["selection"]
    assert selection["methode"] == "tirage_aleatoire_sans_remise"
    assert selection["graine"] == 7
    assert selection["runs_dans_la_fenetre"] == 40
    assert selection["runs_inspectes"] == 40
    assert selection["taux_inspection"] == 1.0
    assert selection["facteur_extrapolation"] == 1.0
    parts = report["part_du_checkout"]
    # 20 jobs a 10 min de checkout sur 20 min, 20 jobs sans checkout sur 5 min.
    assert parts["tous_les_jobs"]["jobs"] == 40
    assert parts["tous_les_jobs"]["mediane"] == 0.25
    assert parts["tous_les_jobs"]["part_du_temps_total"] == 0.4
    assert parts["tous_les_jobs"]["ic95_mediane"] is None
    assert parts["jobs_avec_etape_checkout"]["jobs"] == 20
    assert parts["jobs_avec_etape_checkout"]["mediane"] == 0.5
    assert parts["jobs_avec_etape_checkout"]["p90"] == 0.5
    assert parts["jobs_avec_etape_checkout"]["part_du_temps_total"] == 0.5
    assert parts["jobs_avec_etape_checkout"]["ic95_mediane"] is None
    assert parts["jobs_avec_checkout_sans_duree_de_job"] == 0
    assert parts["jobs_sans_duree_valide"] == 0
    assert parts["jobs_sans_duree_par_etat"] == {}
    assert parts["jobs_mesures_par_conclusion"] == {"?": 40}
    assert parts["parts_superieures_a_1"] == 0
    # Les sommes par workflow suivent : les runs A seuls ont un checkout.
    rows = {row["workflow"]: row for row in report["rows"]}
    assert rows["A"]["checkout_min_somme"] == 200.0
    assert rows["A"]["checkout_share_du_temps"] == 0.5
    assert rows["B"]["checkout_min_somme"] == 0.0
    assert rows["B"]["checkout_share_du_temps"] == 0.0


def test_le_tirage_est_reproductible_et_porte_sur_toute_la_fenetre(monkeypatch, capsys):
    import json

    vu = []
    for _ in range(2):
        api, job_calls = _api_echantillon(300)
        monkeypatch.setattr(mcp, "gh", api)
        monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--sample", "60", "--seed", "3"])
        assert mcp.main() == 0
        vu.append((job_calls, json.loads(capsys.readouterr().out)))
    (appels, rapport), (autres_appels, _) = vu
    assert appels == autres_appels
    # Seuls les runs tires paient un appel /jobs, et un run n'est pas tire deux fois.
    assert len(appels) == 60 == len(set(appels))
    selection = rapport["selection"]
    assert selection["runs_dans_la_fenetre"] == 300
    assert selection["runs_inspectes"] == 60
    assert selection["taux_inspection"] == 0.2
    assert selection["facteur_extrapolation"] == 5.0
    # Un tirage sur toute la fenetre en couvre les deux bouts, alors que les
    # 60 runs les plus recents couvriraient les seules 60 dernieres secondes.
    covered = rapport["window_covered"]
    etendue = mcp.ts(covered["to"]) - mcp.ts(covered["from"])
    assert etendue.total_seconds() >= 240
    assert rapport["part_du_checkout"]["tous_les_jobs"]["jobs"] == 60
    parts = rapport["part_du_checkout"]["jobs_avec_etape_checkout"]
    assert parts["mediane"] == 0.5
    assert parts["ic95_mediane"][0] <= parts["mediane"] <= parts["ic95_mediane"][1]


def test_aucun_filtre_de_declencheur_est_inscrit_au_rapport(monkeypatch, capsys):
    import json

    url = mcp.runs_url("2026-11-09T20:00:00Z", 1, "")
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    assert "event" not in params
    assert params["created"] == [">=2026-11-09T20:00:00Z"]

    api, _ = _api_echantillon(6)
    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "6", "--event", "all"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    assert report["event_filter"] is None
    assert report["runs_limit"] == 6
    assert report["selection"]["methode"] == "plus_recents"
    assert report["selection"]["graine"] is None
    # Les plus recents ne sont pas un echantillon : aucune marge n'est annoncee.
    assert "ic95_mediane" not in report["part_du_checkout"]["tous_les_jobs"]


def test_un_job_avec_checkout_sans_duree_de_job_est_compte_a_part(monkeypatch, capsys):
    import json
    from datetime import datetime, timezone

    run = {"id": 1, "name": "A", "created_at": datetime.now(timezone.utc).strftime(mcp.FMT)}

    def api(url):
        if "/jobs?" in url:
            job = _job(7, 2.0, 10.0)
            job["completed_at"] = None
            return {"total_count": 1, "jobs": [job]}
        return {"total_count": 1, "workflow_runs": [run]}

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "5"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    parts = report["part_du_checkout"]
    assert report["rows"][0]["checkout_min_somme"] == 2.0
    assert report["rows"][0]["checkout_share_du_temps"] is None
    assert parts["tous_les_jobs"]["jobs"] == 0
    assert parts["tous_les_jobs"]["mediane"] is None
    assert parts["jobs_avec_etape_checkout"]["jobs"] == 0
    assert parts["jobs_avec_checkout_sans_duree_de_job"] == 1
    assert parts["jobs_sans_duree_valide"] == 1
    assert parts["jobs_sans_duree_par_etat"] == {"?:?": 1}
    assert parts["jobs_mesures_par_conclusion"] == {}


def test_un_job_annule_avec_checkout_est_compte_a_l_etat_reel(monkeypatch, capsys):
    """Le cas reel de #26468 : un checkout accroche jusqu'au timeout, le job est
    `cancelled`. L'etat rendu est alors `completed:cancelled` (PAS le marqueur
    d'absence `?:?` du test ci-dessus), le job est exclu du p90 (aucune duree
    mesurable) mais compte dans le compteur dedie. Le contraste est avec un job
    mesure du meme run : lui, il est mesure, pas compte comme sans duree."""
    import json
    from datetime import datetime, timezone

    run = {"id": 1, "name": "A", "created_at": datetime.now(timezone.utc).strftime(mcp.FMT)}

    def api(url):
        if "/jobs?" in url:
            annule = _job(7, 2.0, 10.0)
            annule["completed_at"] = None  # accroche : demarre, ne termine jamais
            annule["status"] = "completed"
            annule["conclusion"] = "cancelled"
            mesure = _job(8, 1.0, 5.0)  # checkout 1 min dans un job de 5 min
            mesure["conclusion"] = "success"
            return {"total_count": 2, "jobs": [annule, mesure]}
        return {"total_count": 1, "workflow_runs": [run]}

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "5"])
    assert mcp.main() == 0
    parts = json.loads(capsys.readouterr().out)["part_du_checkout"]
    # L'etat rendu est le reel, pas le marqueur d'absence `?:?` :
    assert parts["jobs_sans_duree_par_etat"] == {"completed:cancelled": 1}
    assert parts["jobs_avec_checkout_sans_duree_de_job"] == 1
    assert parts["jobs_sans_duree_valide"] == 1
    # Le contraste : le job mesure du meme run est mesure, pas compte comme sans duree.
    assert parts["jobs_mesures_par_conclusion"] == {"success": 1}


def test_checkout_inacheve_n_est_pas_compte_comme_zero(monkeypatch, capsys):
    import json
    from datetime import datetime, timezone

    run = {"id": 1, "name": "A", "created_at": datetime.now(timezone.utc).strftime(mcp.FMT)}
    job = _job(7, 2.0, 10.0)
    job["steps"][0]["completed_at"] = None
    monkeypatch.setattr(mcp, "gh", lambda url: {"total_count": 1, "jobs": [job]} if "/jobs?" in url else {"total_count": 1, "workflow_runs": [run]})
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1"])
    assert mcp.main() == 0
    parts = json.loads(capsys.readouterr().out)["part_du_checkout"]
    assert parts["tous_les_jobs"]["jobs"] == 0
    assert parts["jobs_checkout_sans_duree_valide"] == 1


def test_sample_et_runs_ne_se_combinent_pas(monkeypatch):
    import pytest

    monkeypatch.setattr(sys, "argv", ["measure", "--sample", "10", "--runs", "20"])
    with pytest.raises(SystemExit):
        mcp.main()
    monkeypatch.setattr(sys, "argv", ["measure", "--sample", "0"])
    with pytest.raises(SystemExit):
        mcp.main()


def test_l_intervalle_bootstrap_est_reproductible_et_encadre_la_mediane() -> None:
    import statistics

    per_run = [[0.1, 0.2], [0.3], [0.5, 0.4], [0.2]]
    mediane = statistics.median([value for group in per_run for value in group])
    premier = mcp.bootstrap_median_ci(per_run, 11)
    assert premier == mcp.bootstrap_median_ci(per_run, 11)
    assert premier[0] <= mediane <= premier[1]
    assert mcp.bootstrap_median_ci([[0.5]], 11) is None
    assert mcp.bootstrap_median_ci([[], []], 11) is None


def test_une_erreur_serveur_isolee_est_rejouee_pas_un_quota_epuise(monkeypatch):
    import json
    from types import SimpleNamespace

    import pytest

    reponses = iter(
        [
            SimpleNamespace(returncode=1, stdout="", stderr="gh: Internal Server Error (HTTP 500)"),
            SimpleNamespace(returncode=1, stdout="", stderr="gh: Bad Gateway (HTTP 502)"),
            SimpleNamespace(returncode=0, stdout=json.dumps({"total_count": 0}), stderr=""),
        ]
    )
    pauses = []
    monkeypatch.setattr(mcp.subprocess, "run", lambda *a, **k: next(reponses))
    monkeypatch.setattr(mcp.time, "sleep", pauses.append)
    assert mcp.gh("/x") == {"total_count": 0}
    assert pauses == [1.0, 2.0]

    monkeypatch.setattr(
        mcp.subprocess,
        "run",
        lambda *a, **k: SimpleNamespace(returncode=1, stdout="", stderr="gh: Server Error (HTTP 503)"),
    )
    pauses.clear()
    with pytest.raises(RuntimeError, match="gh api failed"):
        mcp.gh("/x")
    assert len(pauses) == mcp.ESSAIS - 1

    appels = []

    def quota(*a, **k):
        appels.append(1)
        return SimpleNamespace(returncode=1, stdout="", stderr="gh: API rate limit exceeded")

    pauses.clear()
    monkeypatch.setattr(mcp.subprocess, "run", quota)
    with pytest.raises(RuntimeError, match="rate limit"):
        mcp.gh("/x")
    assert pauses == []
    assert len(appels) == 1

    appels.clear()

    def interdit(*a, **k):
        appels.append(1)
        return SimpleNamespace(returncode=1, stdout="", stderr="gh: Forbidden (HTTP 403)")

    monkeypatch.setattr(mcp.subprocess, "run", interdit)
    with pytest.raises(RuntimeError, match="403"):
        mcp.gh("/x")
    assert len(appels) == 1
    assert pauses == []


# --- Pool de runners et verdict du critere (dispatch c0200, #22469) ---------


def _job_pool(job_id, checkout_min, job_min, labels):
    """Un job comme `_job`, avec les `labels` de runner qu'il a demandes."""
    job = _job(job_id, checkout_min, job_min)
    job["labels"] = labels
    return job


def test_le_pool_de_job_se_lit_dans_les_labels_et_non_dans_le_nom_du_runner():
    # Le `runner_name` porte le nom AFFICHE du runner ; il disparait ou
    # change de forme. Le `labels` porte la REQUETE de runner : c'est ce qui
    # dit si le job a demande le parc local ou l'offre hebergee.
    assert mcp.pool_de_job({"labels": ["self-hosted", "coursia-ephemeral"]}) == "self-hosted"
    assert mcp.pool_de_job({"labels": ["ubuntu-latest"]}) == "hebergement"
    assert mcp.pool_de_job({"labels": []}) == "inconnu"
    assert mcp.pool_de_job({}) == "inconnu"
    assert mcp.pool_de_job({"labels": None}) == "inconnu"
    # Un runner affiche "GitHub Actions" mais qui demande le parc local :
    # c'est la requete qui fait foi.
    assert (
        mcp.pool_de_job({"labels": ["self-hosted"], "runner_name": "GitHub Actions 123"})
        == "self-hosted"
    )
    # La casse ne change pas le verdict.
    assert mcp.pool_de_job({"labels": ["Self-Hosted"]}) == "self-hosted"


def test_le_verdict_du_critere_distingue_un_seuil_franchi_d_un_seuil_franchissable():
    # Mediane sous le seuil -> atteint, et un IC95 qui l'exclut rend le
    # verdict solide.
    assert mcp.verdict_critere(0.05, 0.10, [0.02, 0.08])["verdict"] == "ATTEINT"
    assert "tient" in mcp.verdict_critere(0.05, 0.10, [0.02, 0.08])["robustesse"]
    # Mediane au-dessus du seuil -> non atteint.
    assert mcp.verdict_critere(0.32, 0.10, [0.19, 0.63])["verdict"] == "NON ATTEINT"
    # L'IC95 EXCLUT le seuil par le haut (sa borne basse est au-dessus du
    # seuil) : le verdict "non atteint" est alors solide, meme si la mediane
    # est proche. C'est le cas mesure le 30/11 sur les jobs qui ont une
    # etape de checkout : mediane 32,1 %, IC95 [19,4 % ; 63,5 %], seuil
    # 10 % -- la borne basse vaut presque le double du seuil.
    solide = mcp.verdict_critere(0.32, 0.10, [0.194, 0.635])
    assert solide["verdict"] == "NON ATTEINT"
    assert "par le haut" in solide["robustesse"]
    assert "tient" in solide["robustesse"]
    # L'IC95 CONTIENT le seuil : le verdict ne tient dans aucun sens. C'est
    # le cas de la population "tous les jobs" le 30/11 : mediane 10,8 %,
    # IC95 [0 % ; 19 %] contre un seuil de 10 %.
    flou = mcp.verdict_critere(0.108, 0.10, [0.0, 0.19])
    assert flou["verdict"] == "NON ATTEINT"
    assert "ne tient pas" in flou["robustesse"]
    # Aucune part mesuree -> indetermponible, jamais un vert par defaut.
    assert mcp.verdict_critere(None, 0.10)["verdict"] == "INDETERMINABLE"
    assert mcp.verdict_critere(None, 0.10)["statut_conclusion"] == "INDETERMINABLE"
    # Sans IC95 et sans contexte, la mediane se lit mais la conclusion n'est
    # pas etablie : la robustesse le dit au lieu de disparaitre.
    sans_ic95 = mcp.verdict_critere(0.05, 0.10, None)
    assert sans_ic95["verdict"] == "ATTEINT"
    assert sans_ic95["statut_conclusion"] == "NON ETABLI"
    assert "aucun IC95" in sans_ic95["robustesse"]
    assert sans_ic95["lecture_mediane_seule"] == "ATTEINT"


def test_le_critere_distingue_une_population_exhaustive_d_une_population_trop_petite():
    """Les deux lectures OPPOSEES de l'absence d'intervalle (#29743).

    Sans intervalle, le verdict seul ne disait pas si le critere etait
    decidable (population exhaustive) ou s'il ne l'etait pas (population trop
    petite). La fonction rend maintenant la distinction, et la robustesse
    l'ecrit.
    """
    # Population EXHAUSTIVE : la mediane est celle de toute la population,
    # le critere est decidable, aucun IC95 n'est requis.
    exhaustif = mcp.verdict_critere(
        0.05, 0.10, None, population_exhaustive=True, taille_population=1
    )
    assert exhaustif["verdict"] == "ATTEINT"
    assert exhaustif["statut_conclusion"] == "ETABLI"
    assert "exhaustive" in exhaustif["robustesse"]

    # Population TROP PETITE : une seule part ne conclut rien, et la sortie
    # le dit. Le verdict ne peut pas laisser croire a une mesure etablie.
    petit = mcp.verdict_critere(0.05, 0.10, None, taille_population=1)
    assert petit["verdict"] == "INDETERMINABLE"
    assert petit["statut_conclusion"] == "NON ETABLI"
    assert "trop petite" in petit["robustesse"]
    # La lecture mediane reste lisible, sans se faire passer pour une
    # conclusion.
    assert petit["lecture_mediane_seule"] == "ATTEINT"

    # Deux parts suffisent a la lecture, meme sans IC95 : le verdict porte
    # alors sur la mediane, et c'est le statut qui dit qu'il n'est pas etabli.
    deux = mcp.verdict_critere(0.32, 0.10, None, taille_population=2)
    assert deux["verdict"] == "NON ATTEINT"
    assert deux["statut_conclusion"] == "NON ETABLI"


def test_un_rapport_avec_une_seule_part_donne_un_critere_non_etabli(monkeypatch, capsys):
    """La sortie du rapport dit qu'une population minimale ne conclut rien."""
    import json
    from datetime import datetime, timedelta, timezone

    now = datetime.now(timezone.utc).replace(microsecond=0)
    runs = [
        {
            "id": 1,
            "name": "Garde",
            "created_at": (now - timedelta(seconds=10)).strftime(mcp.FMT),
        }
    ]
    jobs = {1: [_job(11, 5.0, 10.0)]}

    def api(url):
        if "/jobs?" in url:
            return {"total_count": 1, "jobs": jobs[1]}
        return {"total_count": 1, "workflow_runs": runs}

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "1"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    critere = report["part_du_checkout"]["critere"]

    assert critere["statut"] == "NON ETABLI"
    assert critere["verdict"] == "INDETERMINABLE"
    population = critere["populations"]["jobs_avec_etape_checkout"]
    assert population["taille_population"] == 1
    assert "trop petite" in population["robustesse"]


def test_la_ventilation_workflow_pool_regroupe_sans_appel_api_supplementaire(
    monkeypatch, capsys
):
    """La cellule (workflow, pool) se lit dans l'artefact, sans inférence.

    Suite de #29743 : les deux marges (par workflow, par pool) ne disent rien
    de leur articulation, et l'association "workflow a part elevee = offre
    hebergee" restait une inference. La ventilation ne doit surtout pas
    couter un appel de plus : les parts sont celles du meme passage.
    """
    import json
    from datetime import datetime, timedelta, timezone

    now = datetime.now(timezone.utc).replace(microsecond=0)
    runs = [
        {
            "id": 1,
            "name": "Garde locale",
            "created_at": (now - timedelta(seconds=30)).strftime(mcp.FMT),
        },
        {
            "id": 2,
            "name": "Garde hebergee",
            "created_at": (now - timedelta(seconds=20)).strftime(mcp.FMT),
        },
        {
            "id": 3,
            "name": "Garde hebergee",
            "created_at": (now - timedelta(seconds=10)).strftime(mcp.FMT),
        },
    ]
    jobs = {
        # Workflow local sur le parc local : part 0,1.
        1: [_job_pool(11, 1.0, 10.0, ["self-hosted"])],
        # Meme famille de workflow, mais sur l'offre hebergee : part 0,8.
        2: [_job_pool(12, 8.0, 10.0, ["ubuntu-latest"])],
        # Un job sans etape de checkout : il compte dans l'activite, pas
        # dans les parts.
        3: [_job_pool(13, None, 5.0, ["ubuntu-latest"])],
    }
    appels = []

    def api(url):
        appels.append(url)
        if "/jobs?" in url:
            run_id = int(url.split("/runs/")[1].split("/")[0])
            return {"total_count": 1, "jobs": jobs[run_id]}
        return {"total_count": 3, "workflow_runs": runs}

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "3"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    ventilation = report["part_du_checkout"]["par_workflow_pool"]

    # Aucun appel de plus : un listing des runs, un appel de jobs par run
    # inspecte. La ventilation ne lit rien que l'instrument n'ait pas lu.
    assert len([url for url in appels if "/jobs?" in url]) == 3
    assert len([url for url in appels if "/jobs?" not in url]) == 1

    cellules = {(ligne["workflow"], ligne["pool"]): ligne for ligne in ventilation["lignes"]}
    assert cellules[("Garde locale", "self-hosted")]["mediane"] == 0.1
    assert cellules[("Garde hebergee", "hebergement")]["mediane"] == 0.8
    # La meme cellule porte l'activite ET les parts mesurees : le job sans
    # etape de checkout y compte pour l'activite, pas pour la part.
    assert cellules[("Garde hebergee", "hebergement")]["jobs_vus"] == 2
    assert cellules[("Garde hebergee", "hebergement")]["jobs"] == 1

    # Les cellules sont coherentes avec les deux marges : c'est la meme
    # mesure, pas une autre.
    par_pool = report["part_du_checkout"]["par_pool"]
    assert (
        par_pool["hebergement"]["checkout_min_somme"]
        == cellules[("Garde hebergee", "hebergement")]["checkout_min_somme"]
    )
    lignes = {row["workflow"]: row for row in report["rows"]}
    assert (
        lignes["Garde locale"]["checkout_min_somme"]
        == cellules[("Garde locale", "self-hosted")]["checkout_min_somme"]
    )


def test_le_rapport_separe_les_pools_et_verdict_le_critere(monkeypatch, capsys):
    """Deux pools, deux couts de checkout, une seule mediane qui les melange.

    C'est la mesure fondatrice du dispatch c0200 : sans la repartition par
    pool, un job local (checkout 1 min dans un job de 10 min) et un job
    heberge (checkout 10 min dans un job de 20 min) se moyennent en une part
    unique qui ne dit rien du cout reel de chaque pool.
    """
    import json
    from datetime import datetime, timedelta, timezone

    now = datetime.now(timezone.utc).replace(microsecond=0)
    runs = [
        {
            "id": i,
            "name": "Garde",
            "created_at": (now - timedelta(seconds=10 - i)).strftime(mcp.FMT),
        }
        for i in (1, 2)
    ]
    jobs = {
        # Job local : checkout 1 min dans un job de 10 min -> part 0,1.
        1: [_job_pool(11, 1.0, 10.0, ["self-hosted", "coursia-ephemeral"])],
        # Job heberge : checkout 10 min dans un job de 20 min -> part 0,5.
        2: [_job_pool(12, 10.0, 20.0, ["ubuntu-latest"])],
    }

    def api(url):
        if "/jobs?" in url:
            run_id = int(url.split("/runs/")[1].split("/")[0])
            return {"total_count": 1, "jobs": jobs[run_id]}
        return {"total_count": 2, "workflow_runs": runs}

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "2"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    parts = report["part_du_checkout"]

    # La repartition d'activite : les DEUX jobs sont comptes, checkout ou non.
    assert parts["par_pool"]["jobs_par_pool"] == {"hebergement": 1, "self-hosted": 1}
    # La repartition des parts : chaque pool a SA mediane.
    assert parts["par_pool"]["self-hosted"]["mediane"] == 0.1
    assert parts["par_pool"]["hebergement"]["mediane"] == 0.5
    # La mediane globale ne les confond pas (0,1 et 0,5 -> 0,3).
    assert parts["jobs_avec_etape_checkout"]["mediane"] == 0.3

    # Le verdict du critere porte sur la population de reference.
    critere = parts["critere"]
    assert critere["seuil"] == 0.1
    assert critere["population_de_reference"] == "jobs_avec_etape_checkout"
    assert critere["verdict"] == "NON ATTEINT"
    assert critere["populations"]["jobs_avec_etape_checkout"]["mediane"] == 0.3
    # Sans echantillon, aucun IC95 n'est annonce : la robustesse est absente,
    # pas un vert par defaut.
    assert critere["populations"]["jobs_avec_etape_checkout"]["ic95_mediane"] is None
    # Ce que le verdict vaut comme preuve est dit a cote du verdict : sans
    # IC95, la mediane est lue mais la conclusion n'est pas etablie.
    assert critere["statut"] == "NON ETABLI"
    assert critere["populations"]["jobs_avec_etape_checkout"]["statut_conclusion"] == "NON ETABLI"
    assert critere["populations"]["jobs_avec_etape_checkout"]["taille_population"] == 2


def test_le_seuil_du_critere_est_configurable_et_valide(monkeypatch):
    import pytest

    monkeypatch.setattr(sys, "argv", ["measure", "--criterion-share", "0"])
    with pytest.raises(SystemExit):
        mcp.main()
    monkeypatch.setattr(sys, "argv", ["measure", "--criterion-share", "1.5"])
    with pytest.raises(SystemExit):
        mcp.main()
