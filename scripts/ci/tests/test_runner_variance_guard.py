"""Tests des deux defauts mesures par le suivi #18763 (24 runs -> 12 echecs).

Deux causes distinctes, deux proprietes verrouillees :

  1. course de pagination de `_collect_run_slice` : un run cree dans la
     fenetre pendant la pagination rend le `total_count` de la premiere page
     une borne basse stale (`total_count=459, collected=460` mesure le
     03/12). Le sur-ensemble est maintenant tolere ; le fail-loud reste sur
     la page vide avant le total ;
  2. `403 API rate limit exceeded for installation` : etat transitoire de la
     plateforme, pas un instrument casse. `gh_api` le classe en
     `RateLimitError` (sous-classe de `MeasurementError`, les gestionnaires
     fail-loud existants continuent de l'attraper) et la garde rend un
     verdict degrade `measured: false` avec exit 0, jamais un rouge.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import parse_qs, urlsplit

CI_DIR = Path(__file__).resolve().parents[1]


def _load(name: str, filename: str) -> object:
    spec = importlib.util.spec_from_file_location(name, CI_DIR / filename)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


# Le module de mesure d'abord, sous son nom canonique : `check_runner_variance`
# le reimporte ensuite depuis `sys.modules` (une seule classe partout).
measure = _load("measure_runner_demand", "measure_runner_demand.py")
check = _load("check_runner_variance", "check_runner_variance.py")

NOW = datetime(2026, 12, 3, 12, 0, tzinfo=timezone.utc)
REPO = "jsboige/CoursIA"


def _iso(stamp: datetime) -> str:
    return stamp.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


# --- 1. Classification du rate limit dans gh_api -------------------------


def test_rate_limit_is_measurement_subclass() -> None:
    assert issubclass(measure.RateLimitError, measure.MeasurementError)


class _FakeCompleted:
    def __init__(self, stderr: str) -> None:
        self.returncode = 1
        self.stderr = stderr
        self.stdout = ""


def test_gh_api_classifies_rate_limit(monkeypatch) -> None:
    monkeypatch.setattr(
        measure.subprocess, "run",
        lambda *a, **k: _FakeCompleted(
            "gh: API rate limit exceeded for installation (rate limit is "
            "5000/hour for user x) (https://docs.github.com/rest)"),
    )
    try:
        measure.gh_api("repos/o/r/actions/runs?page=1")
        raise AssertionError("gh_api n'a pas leve d'erreur")
    except measure.RateLimitError:
        pass


def test_gh_api_other_failure_stays_plain_measurement_error(monkeypatch) -> None:
    monkeypatch.setattr(
        measure.subprocess, "run",
        lambda *a, **k: _FakeCompleted("gh: HTTP 404: Not Found (https://api.github.com)"),
    )
    try:
        measure.gh_api("repos/o/r/actions/runs?page=1")
        raise AssertionError("gh_api n'a pas leve d'erreur")
    except measure.RateLimitError:
        raise AssertionError("un 404 n'est pas un rate limit")
    except measure.MeasurementError:
        pass


# --- 2. Course de pagination : le sur-ensemble est toleré -----------------


def _run_row(rid: int, offset: int) -> dict:
    created = NOW - timedelta(minutes=30) + timedelta(seconds=offset)
    return {"id": rid, "name": "wf", "created_at": _iso(created)}


class _PagedRuns:
    """Simule le listing `actions/runs` : `total_count` fige a la valeur de la
    page 1 (snapshot), les pages suivantes servent le jeu GROSSI (un run cree
    pendant la pagination) -- exactement la course mesuree dans #18763.
    """

    def __init__(self, rows: list[dict], stale_total: int) -> None:
        self.rows = rows
        self.stale_total = stale_total

    def fetch(self, endpoint: str) -> dict:
        query = parse_qs(urlsplit(endpoint).query)
        page = int(query["page"][0])
        chunk = self.rows[(page - 1) * 100: page * 100]
        return {"total_count": self.stale_total, "workflow_runs": chunk}


def test_pagination_superset_drift_is_tolerated() -> None:
    # 460 runs dans la fenetre ; la page 1 a declare total_count=459.
    rows = [_run_row(1000 + i, i) for i in range(460)]
    paged = _PagedRuns(rows, stale_total=459)
    collected = measure.collect_runs(REPO, NOW - timedelta(minutes=60), NOW, paged.fetch)
    assert len(collected) == 460


def test_pagination_empty_page_still_fail_loud() -> None:
    rows = [_run_row(1000 + i, i) for i in range(200)]

    def fetch(endpoint: str) -> dict:
        query = parse_qs(urlsplit(endpoint).query)
        page = int(query["page"][0])
        if page == 3:
            return {"total_count": 250, "workflow_runs": []}
        chunk = rows[(page - 1) * 100: page * 100]
        return {"total_count": 250, "workflow_runs": chunk}

    try:
        measure.collect_runs(REPO, NOW - timedelta(minutes=60), NOW, fetch)
        raise AssertionError("une page vide avant le total doit rester fail-loud")
    except measure.MeasurementError:
        pass


# --- 3. La garde : verdict degrade au lieu d'un rouge ----------------------


def _main_output(monkeypatch, collect_runs: object, capsys) -> tuple[int, dict | None]:
    monkeypatch.setattr(check, "collect_runs", collect_runs)
    code = check.main(["--now", _iso(NOW), "--window-minutes", "60", "--json"])
    out = capsys.readouterr().out
    return code, json.loads(out) if out.strip() else None


def test_variance_main_rate_limited_is_degraded_verdict(monkeypatch, capsys) -> None:
    def raise_limited(repo: str, since: datetime, until: datetime) -> None:
        raise check.RateLimitError(
            "gh api rate-limited for repos/o/r/actions/runs: gh: API rate "
            "limit exceeded for installation")

    code, verdict = _main_output(monkeypatch, raise_limited, capsys)
    assert code == 0
    assert verdict["measured"] is False
    assert verdict["reason"] == "installation rate limit"


def test_variance_main_broken_instrument_still_exit_2(monkeypatch, capsys) -> None:
    def raise_broken(repo: str, since: datetime, until: datetime) -> None:
        raise check.MeasurementError("actions/runs response has no workflow_runs list")

    code, _ = _main_output(monkeypatch, raise_broken, capsys)
    assert code == 2


def test_variance_main_measured_verdict_unchanged(monkeypatch, capsys) -> None:
    # Fenetre vide : aucun appel jobs a contrefaire, le verdict mesure sa forme.
    def fake_collect(repo: str, since: datetime, until: datetime) -> list[dict]:
        return []

    code, verdict = _main_output(monkeypatch, fake_collect, capsys)
    assert code == 0
    assert "measured" not in verdict  # le workflow lit `.measured // true`
    assert verdict["runs_measured"] == 0
