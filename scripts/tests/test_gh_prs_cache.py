"""La lecture des PRs par le cache partage, sans re-payer le credit gh (#29027).

Tiers de `gh_prs_cache.lire_prs_partagees` :
  1. cache de lecture du tapis frais  -> zero appel gh ;
  2. cache PRs dedie frais            -> zero appel gh ;
  3. ni l'un ni l'autre               -> le reseau une fois, puis le cache pose.

Run : python -m pytest scripts/tests/test_gh_prs_cache.py
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import gh_prs_cache  # noqa: E402

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")


def _page(n: int = 2) -> str:
    """Une page REST de PRs (moins de 100 : une seule page suffit)."""
    return json.dumps([
        {"number": i, "title": f"pr {i}", "body": "",
         "created_at": "2026-11-28T00:00:00Z", "updated_at": "2026-11-28T00:00:00Z",
         "draft": False, "merged_at": None,
         "head": {"ref": f"b{i}"}, "user": {"login": "lane"}}
        for i in range(1, n + 1)
    ])


def _run_factory(appeles: list):
    """Un `run` qui compte ses appels et rend une page de PRs."""
    def run(argv: list[str], timeout: int) -> str:
        appeles.append(argv)
        return _page()
    return run


def test_etage1_cache_tapis_frais_zero_appel(tmp_path):
    """Un cache de lecture du tapis frais : les PRs y sont, zero appel gh."""
    dossier = tmp_path / "cache"
    dossier.mkdir()
    (dossier / "lecture-45j.json").write_text(
        json.dumps({"prs": [{"number": 7}], "issues": [], "citations": {},
                     "_epoch": time.time()}), encoding="utf-8")
    appeles: list = []
    prs = gh_prs_cache.lire_prs_partagees(_run_factory(appeles), jours=45,
                                           dossier_cache=dossier)
    assert prs == [{"number": 7}]
    assert appeles == [], "l'etage 1 ne doit pas toucher le reseau"


def test_etage2_cache_prs_dedie_frais_zero_appel(tmp_path):
    """Pas de cache tapis, mais un cache PRs dedie frais : zero appel gh."""
    dossier = tmp_path / "cache"
    dossier.mkdir()
    (dossier / "prs-ouvertes.json").write_text(
        json.dumps({"prs": [{"number": 9}], "_epoch": time.time()}),
        encoding="utf-8")
    appeles: list = []
    prs = gh_prs_cache.lire_prs_partagees(_run_factory(appeles),
                                           dossier_cache=dossier)
    assert prs == [{"number": 9}]
    assert appeles == [], "l'etage 2 ne doit pas toucher le reseau"


def test_etage3_reseau_une_fois_puis_cache(tmp_path):
    """Ni cache tapis ni cache PRs : le reseau une fois, le cache PRs pose."""
    dossier = tmp_path / "cache"
    dossier.mkdir()
    appeles: list = []
    prs = gh_prs_cache.lire_prs_partagees(_run_factory(appeles),
                                           dossier_cache=dossier)
    assert [p["number"] for p in prs] == [1, 2]
    assert len(appeles) == 1, "le reseau est paye une seule fois"
    dedie = json.loads((dossier / "prs-ouvertes.json").read_text(encoding="utf-8"))
    assert [p["number"] for p in dedie["prs"]] == [1, 2]


def test_apres_reseau_la_seconde_lecture_passe_par_le_cache(tmp_path):
    """Apres un passage reseau, la lecture suivante passe par le cache dedie."""
    dossier = tmp_path / "cache"
    dossier.mkdir()
    appeles: list = []
    run = _run_factory(appeles)
    gh_prs_cache.lire_prs_partagees(run, dossier_cache=dossier)  # etage 3
    n1 = len(appeles)
    gh_prs_cache.lire_prs_partagees(run, dossier_cache=dossier)  # etage 2
    assert len(appeles) == n1, "la seconde lecture ne repasse pas au reseau"
