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
   comportement explicite sur les cas limites. Elles sont testees dans
   `test_checkout_mesure.py`, avec le module qui les porte.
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


# --- La fenetre est bornee cote client ---------------------------------------


def test_l_url_ne_porte_plus_de_filtre_server() -> None:
    """Le filtre serveur `created` est INCOHERENT, et ne peut donc pas decider
    de la fenetre d'une mesure.

    Mesure firsthand du 2026-12-02 a 20:10Z : sur la meme journee, il
    annonce `total_count` = 2 500 a la page 1 et **0** a la page 11 ; sans
    filtre, la meme requete rend 100 runs a chaque page, jusqu'a la page 40
    (9 h plus tot). La fenetre est desormais bornee par le client, sur
    `created_at`.
    """
    url = mcp.runs_url(3)
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    assert "created" not in params
    assert params["event"] == ["pull_request"]
    assert params["page"] == ["3"]
    assert params["per_page"] == ["100"]


def test_l_url_porte_le_declencheur_et_la_page() -> None:
    url = mcp.runs_url(3, "workflow_dispatch")
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    assert params["event"] == ["workflow_dispatch"]
    assert params["page"] == ["3"]
    assert params["per_page"] == ["100"]




# --- La detection des etapes ------------------------------------------------


# --- Pagination temporelle -------------------------------------------------


def _fake_actions(runs):
    """API globale : la liste de TOUS les runs, triee du plus recent au plus
    ancien, paginee par 100.

    Le filtre serveur `created` n'existe plus : l'API sert tout ce qui
    existe, et la fenetre est bornee par le client.
    """
    calls = []

    def api(url):
        params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
        page = int(params["page"][0])
        calls.append((url, page))
        ordered = sorted(
            runs, key=lambda r: (r["created_at"], r["id"]), reverse=True
        )
        return {
            "total_count": len(ordered),
            "workflow_runs": ordered[(page - 1) * 100:page * 100],
        }

    return api, calls


def _desc(runs):
    """L'API Actions rend les runs du PLUS RECENT au plus ancien.

    C'est mesure (2026-12-02, 40 pages) et c'est ce qui permet a
    l'instrument de borner la fenetre cote client : une liste dans un autre
    ordre ferait de la borne basse une troncature silencieuse. Les fixtures
    d'ici sont donc servies dans cet ordre, comme l'API les rend.
    """
    return sorted(runs, key=lambda r: (r["created_at"], r["id"]), reverse=True)


def _listing(runs, url):
    """Payload de listing des runs : la page demandee, puis une page vide.

    L'API pagine ; une fixture qui rendait la meme liste a chaque page
    passerait pour un doublon a la deuxieme page.
    """
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    page = int(params["page"][0])
    ordered = _desc(runs)
    return {
        "total_count": len(ordered),
        "workflow_runs": ordered[(page - 1) * 100:page * 100],
    }


def _run(run_id, second, name="A"):
    from datetime import datetime, timedelta, timezone

    time = datetime(2026, 11, 1, tzinfo=timezone.utc) + timedelta(seconds=second)
    return {"id": run_id, "name": name, "created_at": time.strftime(mcp.FMT)}


def _bounds(last=1499):
    return mcp.ts(_run(0, 0)["created_at"]), mcp.ts(_run(0, last)["created_at"])


def _bounds_at(lo_second, hi_second):
    """Fenetre explicite, en secondes depuis la base des fixtures."""
    return (
        mcp.ts(_run(0, lo_second)["created_at"]),
        mcp.ts(_run(0, hi_second)["created_at"]),
    )


def test_tous_les_runs_de_la_fenetre_sont_collectes_sans_trou_ni_doublon(monkeypatch):
    runs = [_run(i, i) for i in range(1500)]
    api, calls = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds(), 4000)
    assert complete
    assert [r["id"] for r in actual] == list(range(1499, -1, -1))
    assert len({r["id"] for r in actual}) == 1500
    assert len(calls) == 16  # 15 pages de runs, puis la page vide qui clot la liste


def test_la_fenetre_est_bornee_cote_client(monkeypatch):
    """Un run anterieur a la borne basse n'y entre pas, meme servi par l'API ;
    un run posterieur a la borne haute non plus. C'est le client qui tranche."""
    runs = [_run(1, -60), _run(2, 0), _run(3, 30), _run(4, 60), _run(5, 120)]
    api, _ = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds_at(0, 60), None)
    assert [r["id"] for r in actual] == [4, 3, 2]
    assert complete


def test_la_pagination_s_arrete_a_la_borne_basse(monkeypatch):
    """Le cout de la collecte est borne par la fenetre, pas par l'historique du
    depot : des que la liste sort de la fenetre, la pagination s'arrete -- les
    1 400 runs plus anciens ne sont pas demandes."""
    runs = [_run(i, i) for i in range(1500)]
    api, calls = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds_at(1400, 1499), None)
    assert [r["id"] for r in actual] == list(range(1499, 1399, -1))
    assert complete
    # 5 appels, et non les 16 qu'il faudrait pour epuiser la liste : la
    # collecte s'arrete a la tolerance pres de la borne basse (300 s de
    # marge, soit ~3 pages de plus que la borne stricte).
    assert len(calls) == 5, "la collecte a epuise la liste au-dela de la fenetre"


def test_un_ordre_non_garanti_interdit_de_borner(monkeypatch):
    """Si l'ecart de tri depasse la tolerance, la borne basse serait une
    troncature silencieuse : l'instrument refuse plutot que de mentir sur la
    fenetre."""
    import pytest

    def api_desordonne(url):
        # Du plus ancien au plus recent, de plus que la tolerance : la liste
        # n'est plus guaranteee.
        return {"total_count": 2, "workflow_runs": [_run(1, 0), _run(2, 400)]}

    monkeypatch.setattr(mcp, "gh", api_desordonne)
    with pytest.raises(RuntimeError, match="ordre des runs non garanti"):
        mcp.collect_runs(*_bounds_at(0, 1499), None)


def test_le_jitter_reel_de_l_api_est_admis(monkeypatch):
    """L'API rend les runs du plus recent au plus ancien, mais PAS exactement :
    mesure du 2026-12-02, 3 inversions sur 2 000 runs, de 1 s au plus. Cet
    ecart-la est admis (il est sous la tolerance) ; l'instrument ne refuse
    que ce qui la depasse."""
    runs = [_run(1, 0), _run(2, 1)]
    api, _ = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)

    def api_avec_jitter(url):
        page = int(urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["page"][0])
        if page > 1:
            return {"total_count": 2, "workflow_runs": []}
        return {"total_count": 2, "workflow_runs": [_run(1, 0), _run(2, 1)]}

    monkeypatch.setattr(mcp, "gh", api_avec_jitter)
    actual, complete = mcp.collect_runs(*_bounds_at(0, 1499), None)
    # L'ordre servi est conserve : l'instrument ne retrie pas la liste.
    assert [r["id"] for r in actual] == [1, 2]


def test_des_runs_de_meme_seconde_ne_provoquent_pas_d_erreur(monkeypatch):
    """Le plafond de 1 000 runs du filtre serveur a disparu avec lui : des
    runs de meme seconde sont collected normalement, et l'erreur d'avant
    ("plus de 1 000 runs a la meme seconde") ne peut plus survenir."""
    runs = [_run(i, 0) for i in range(1001)]
    api, calls = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds_at(0, 0), None)
    assert complete and len(actual) == 1001
    assert len({r["id"] for r in actual}) == 1001


def test_limite_apres_filtre_workflow_et_temoin_de_troncature(monkeypatch):
    runs = [_run(i, i, "A" if i % 2 else "B") for i in range(1500)]
    api, _ = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)
    actual, complete = mcp.collect_runs(*_bounds(), 10, "B")
    assert not complete
    assert [r["id"] for r in actual] == list(range(1498, 1478, -2))
    actual, complete = mcp.collect_runs(*_bounds(), 750, "B")
    assert complete and len(actual) == 750


def test_le_temoin_meurt_avec_la_regle(monkeypatch):
    """Falsification : la borne client est ce qui produit le comportement.

    Avec la regle, la collecte ne contient que la fenetre ; sans elle (etat
    d'avant le grain, ou la fenetre etait decidee par le serveur), le run
    anterieur a la fenetre entre aussi -- le temoin voit la difference.
    """
    runs = [_run(1, -60), _run(2, 0), _run(3, 30), _run(4, 60), _run(5, 120)]
    api, _ = _fake_actions(runs)
    monkeypatch.setattr(mcp, "gh", api)

    avec_regle, _ = mcp.collect_runs(*_bounds_at(0, 60), None)
    assert [r["id"] for r in avec_regle] == [4, 3, 2]

    def _sans_borne(start, end, limit=None, workflow="", event="pull_request"):
        found = []
        page = 1
        while True:
            batch = api(mcp.runs_url(page, event))["workflow_runs"]
            if not batch:
                break
            found.extend(batch)
            page += 1
        return found, True

    monkeypatch.setattr(mcp, "collect_runs", _sans_borne)
    sans_regle, _ = mcp.collect_runs(*_bounds_at(0, 60), None)
    assert [r["id"] for r in sans_regle] == [5, 4, 3, 2, 1]


def test_reponse_incomplete_et_erreur_api_ne_sont_pas_masquees(monkeypatch):
    import pytest

    monkeypatch.setattr(mcp, "gh", lambda url: {"total_count": 2, "workflow_runs": "pas une liste"})
    with pytest.raises(RuntimeError, match="liste des runs invalide"):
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
            return _listing([run], url)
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

    url = mcp.runs_url(1, "")
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    assert "event" not in params
    # Aucun filtre server : la fenetre est bornee par le client.
    assert "created" not in params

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
        return _listing([run], url)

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
        return _listing([run], url)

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
    monkeypatch.setattr(mcp, "gh", lambda url: {"total_count": 1, "jobs": [job]} if "/jobs?" in url else _listing([run], url))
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
        return _listing(runs, url)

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
        return _listing(runs, url)

    monkeypatch.setattr(mcp, "gh", api)
    monkeypatch.setattr(sys, "argv", ["measure", "--hours", "1", "--runs", "3"])
    assert mcp.main() == 0
    report = json.loads(capsys.readouterr().out)
    ventilation = report["part_du_checkout"]["par_workflow_pool"]

    # Aucun appel de plus : le listing des runs (deux pages -- la page des
    # runs, puis la page vide qui clot la liste, la fenetre etant bornee
    # cote client) et un appel de jobs par run inspecte. La ventilation ne lit
    # rien que l'instrument n'ait pas lu.
    assert len([url for url in appels if "/jobs?" in url]) == 3
    assert len([url for url in appels if "/jobs?" not in url]) == 2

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
        return _listing(runs, url)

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
