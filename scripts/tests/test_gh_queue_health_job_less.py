#!/usr/bin/env python3
"""La preuve « sans job » prouvee par le watch lui-meme (#26357).

Le watch (`gh_queue_health.py --watch`) alarme sur un run en file depuis
plus de `--stale-hours` qu'il ne connait pas. Jusqu'ici, la seule facon de
reconnaitre un stock de runs MORTS etait l'IDENTITE : un jeu d'ids de run
curate a la main, un par soir d'incident (les 37 du 13/09, les 82 du
11/11). Tout nouveau stock alarme donc jusqu'a ce qu'un humain le range.

Ce PR rend la preuve STRUCTURELLE : le watch sonde SES PROPRES candidats
stale (un appel API par candidat stale, jamais sur toute la file) et
classe comme fantome les runs dont la liste de jobs est VIDE -- le run n'a
jamais ete admis a un runner, il ne porte donc aucun check-run.

Mesure du 24/12 sur `jsboige/CoursIA` : 5 runs en file depuis le
2026-12-07 19:22-19:28Z, tous a 0 job, tous refuses en 409 « has not been
queued yet » sur `cancel` -- non annulables, donc dead padding.

Ce que ces tests tiennent :

1. **Controle positif** -- un candidat stale sans job est classe fantome :
   le watch rend OK (exit 0) et la preuve est publiee dans le payload ;
2. **Controle negatif** -- un candidat stale AVEC des jobs reste vivant : le
   watch continue d'alerter dessus (exit 1) ;
3. **Controle negatif de la sonde** -- une sonde ILLISIBLE (l'API ne repond
   pas) laisse le run VIVANT : la classe exige une preuve, jamais une
   absence de preuve (fail-CLOSED) ;
4. **La sonde est bornee** -- seuls les candidats stale sont sondes ; un
   run frais (backlog d'un pool sature) ne coute aucun appel API ;
5. **Le replay ne sonde rien** -- un snapshot ne porte pas l'etat de job :
   l'identite reste la seule voie, et le verdict d'alerte ne change pas.

Run: python -m pytest scripts/tests/test_gh_queue_health_job_less.py -q
"""
from __future__ import annotations

import datetime as dt
import json
import sys
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent.parent / "ci" / "gh_queue_health.py"


def _mod():
    sys.path.insert(0, str(SCRIPT.parent))
    import gh_queue_health as mod  # noqa: WPS433 (import after path insert)
    return mod


def _il_y_a(nb_heures: float) -> str:
    """Un `created_at` il y a `nb_heures` heures, en UTC."""
    moment = dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=nb_heures)
    return moment.strftime("%Y-%m-%dT%H:%M:%SZ")


def _run_stale(run_id: int, heures: float = 30.0, event: str = "push") -> dict:
    """Un run en file, age de `heures` (donec stale pour le seuil de 24 h)."""
    return {
        "id": run_id,
        "name": f"stale-{run_id}",
        "created_at": _il_y_a(heures),
        "event": event,
        "head_branch": "main",
        "html_url": f"https://gh/stale/{run_id}",
    }


def _plancher() -> list[dict]:
    """Les 18 fantomes historiques du 2026-08-19 (avant le cutoff).

    Sans eux, le verdict de mesure serait CLEAN (0 fantome) et le watch ne
    pourrait jamais distinguishre une derive : la derive exige un plancher
    explique ET une file vive qui ne draine pas.
    """
    return [
        {"id": 900 + i, "name": f"ghost-{i}",
         "created_at": "2026-08-19T03:%02d:00Z" % i,
         "event": "push", "head_branch": "main",
         "html_url": f"https://gh/ghost/{i}"}
        for i in range(18)
    ]


def _monkey(monkeypatch, runs: list[dict], jobs: dict[int, list | None]) -> None:
    """Neutralise l'API : la file est fixee, l'etat de job est un choix."""
    mod = _mod()
    monkeypatch.setattr(mod, "fetch_queued_runs", lambda repo: list(runs))
    monkeypatch.setattr(mod, "fetch_pr_states", lambda repo, branches: {})
    monkeypatch.setattr(
        mod,
        "fetch_run_jobs",
        lambda repo, run_id: jobs.get(run_id),
    )


def _watch(monkeypatch, capsys, runs: list[dict],
           jobs: dict[int, list | None],
           extra: list[str] | None = None) -> tuple[int, dict]:
    """Joue `--watch --repo` sur une file fixee et rend (exit, payload)."""
    _monkey(monkeypatch, runs, jobs)
    mod = _mod()
    code = mod.main(["--repo", "jsboige/CoursIA", "--watch", "--stale-hours", "24",
                     *(extra or [])])
    payload = json.loads(capsys.readouterr().out)
    return code, payload


# ---------------------------------------------------------------------------
# 1. controle positif -- la preuve structurelle
# ---------------------------------------------------------------------------


def test_le_watch_classe_un_candidat_stale_sans_job(monkeypatch, capsys) -> None:
    """Un candidat stale dont la liste de jobs est VIDE sort de la derive."""
    run = _run_stale(47900240244, 400.0, event="push")
    code, payload = _watch(monkeypatch, capsys, _plancher() + [run], {47900240244: []})
    assert code == 0, json.dumps(payload, indent=2)
    assert payload["verdict_watch"] == "OK"
    # la preuve est publiee : mode, ids, et le compte de sondes
    assert payload["job_less_stale"]["mode"] == "live-probe"
    assert payload["job_less_stale"]["ids"] == [47900240244]
    assert payload["job_less_stale"]["job_less"] == 1
    # le run est dans le plancher explique, avec sa raison
    raisons = {g.get("reason"): g.get("id") for g in payload["ghosts"]}
    assert raisons["no-job"] == 47900240244
    # et il n'est plus dans le seau des runs vivants
    assert [r["id"] for r in payload["stale_live"]] == []


def test_la_sonde_ne_compte_que_les_candidats_stale(monkeypatch, capsys) -> None:
    """Un run frais (backlog d'un pool sature) ne coute aucun appel API."""
    stale = _run_stale(47900240244, 400.0)
    fresh = _run_stale(47900240245, 0.1)
    code, payload = _watch(monkeypatch, capsys, _plancher() + [stale, fresh],
                           {47900240244: [], 47900240245: []})
    assert code == 0, json.dumps(payload, indent=2)
    assert payload["job_less_stale"]["probed"] == 1
    assert payload["job_less_stale"]["ids"] == [47900240244]
    # le run frais reste dans le seau frais, il n'a pas ete sonde
    assert payload["counts"]["fresh_live"] == 1


def test_la_sonde_est_bornee_par_un_plafond(monkeypatch, capsys) -> None:
    """Au-dela du plafond, les candidats restants ne sont PAS sondes.

    Ils restent donc VIVANTS, et le watch alerte : une sonde bornee borne
    le cout, elle ne peut pas transformer une derive en silence.
    """
    runs = [_run_stale(47900240240 + i, 400.0 + i) for i in range(3)]
    jobs = {r["id"]: [] for r in runs}
    code, payload = _watch(monkeypatch, capsys, _plancher() + runs, jobs,
                           extra=["--job-less-probe-limit", "1"])
    assert code == 1, json.dumps(payload, indent=2)
    assert payload["verdict_watch"] == "DRIFT"
    sonde = payload["job_less_stale"]
    assert sonde["candidates"] == 3
    assert sonde["probed"] == 1
    assert sonde["not_probed"] == 2
    # les deux candidats non sondes sont toujours vivants
    assert len(payload["stale_live"]) == 2


# ---------------------------------------------------------------------------
# 2. controles negatifs -- la preuve n'est pas une excuse
# ---------------------------------------------------------------------------


def test_un_candidat_stale_avec_des_jobs_reste_vivant(monkeypatch, capsys) -> None:
    """Un run qui porte des jobs attend un runner : le watch alerte encore."""
    run = _run_stale(47900240244, 400.0)
    jobs = [{"id": "job-1", "status": "queued"}]
    code, payload = _watch(monkeypatch, capsys, _plancher() + [run], {47900240244: jobs})
    assert code == 1, json.dumps(payload, indent=2)
    assert payload["verdict_watch"] == "DRIFT"
    assert [r["id"] for r in payload["stale_live"]] == [47900240244]
    assert payload["job_less_stale"]["job_less"] == 0
    assert payload["job_less_stale"]["with_jobs"] == 1


def test_une_sonde_illisible_laisse_le_run_vivant(monkeypatch, capsys) -> None:
    """Sonde illisible : le run n'est ni prouve sans job ni prouve vivant.

    Il reste donc VIVANT, et le watch alerte : la classe exige une preuve,
    jamais une absence de preuve.
    """
    run = _run_stale(47900240244, 400.0)
    code, payload = _watch(monkeypatch, capsys, _plancher() + [run], {47900240244: None})
    assert code == 1, json.dumps(payload, indent=2)
    assert payload["verdict_watch"] == "DRIFT"
    assert [r["id"] for r in payload["stale_live"]] == [47900240244]
    assert payload["job_less_stale"]["unknown"] == 1
    assert payload["job_less_stale"]["job_less"] == 0


def test_un_run_stale_hors_classe_ne_sonde_pas_de_job(monkeypatch, capsys) -> None:
    """La sonde ne porte que sur les candidats : le run connu n'est pas sonde."""
    mod = _mod()
    connu = sorted(mod.KNOWN_ZOMBIE_IDS)[0]
    run = _run_stale(connu, 400.0, event="issue_comment")
    _monkey(monkeypatch, _plancher() + [run], {})
    code = mod.main(["--repo", "jsboige/CoursIA", "--watch", "--stale-hours", "24"])
    payload = json.loads(capsys.readouterr().out)
    assert code == 0, json.dumps(payload, indent=2)
    # le run connu ne fait pas partie des candidats : 0 sonde
    assert payload["job_less_stale"]["probed"] == 0
    assert payload["job_less_stale"]["mode"] == "no-candidate"


# ---------------------------------------------------------------------------
# 3. le replay -- la seule voie hors ligne reste l'identite
# ---------------------------------------------------------------------------


def test_un_rejeu_de_snapshot_ne_sonde_rien(monkeypatch, capsys, tmp_path) -> None:
    """Un snapshot ne porte pas l'etat de job : rien n'est sondable.

    Le verdict du replay ne change donc pas : l'identite reste la seule
    voie de reconnaissance hors ligne, et un run stale inconnu alerte
    comme avant.
    """
    run = _run_stale(47900240244, 400.0)
    snapshot = tmp_path / "snapshot.json"
    snapshot.write_text(json.dumps({"workflow_runs": _plancher() + [run]}),
                         encoding="utf-8")
    mod = _mod()
    code = mod.main(["--watch", "--input", str(snapshot)])
    payload = json.loads(capsys.readouterr().out)
    assert code == 1, json.dumps(payload, indent=2)
    assert payload["verdict_watch"] == "DRIFT"
    assert payload["job_less_stale"]["mode"] == "replay"
    assert payload["job_less_stale"]["probed"] == 0


# ---------------------------------------------------------------------------
# 4. la sonde elle-meme
# ---------------------------------------------------------------------------


def test_la_sonde_separe_les_trois_populations(monkeypatch) -> None:
    """Trois issues possibles : sans job, avec job, sonde illisible."""
    mod = _mod()
    monkeypatch.setattr(
        mod,
        "fetch_run_jobs",
        lambda repo, run_id: {1: [], 2: [{"id": "j"}], 3: None}.get(run_id),
    )
    rapport = mod.probe_job_less_runs("jsboige/CoursIA", [1, 2, 3])
    assert rapport["ids"] == {1}
    assert rapport["probed"] == 3
    assert rapport["job_less"] == 1
    assert rapport["with_jobs"] == 1
    assert rapport["unknown"] == 1


def test_la_sonde_ne_sonde_rien_sans_candidat(monkeypatch) -> None:
    """Sans candidat, la sonde ne consomme aucun appel API."""
    mod = _mod()

    def _jamais(appel: str, run_id: int):
        raise AssertionError("la sonde n'a pas d'appel a faire")

    monkeypatch.setattr(mod, "fetch_run_jobs", _jamais)
    rapport = mod.probe_job_less_runs("jsboige/CoursIA", [])
    assert rapport == {"ids": set(), "probed": 0, "job_less": 0,
                       "with_jobs": 0, "unknown": 0}
