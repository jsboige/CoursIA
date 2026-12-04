"""Tests de l'organe `census_series_progression` (#29557, fille de #29556).

Le fixture est un repo git temporaire portant :
- une série `Alpha` en désordre : un trou (03), une séquence d'accrétions
  04a..04h (8 lettres), une sous-série descendue `Deep` avec son capstone
  (06, renommé depuis le chemin principal) + un carnet créé en place (07),
  et une sous-série minuscule `Solo` d'un seul carnet (08) ;
- une série `Beta` propre (01..03) : contrôle négatif, rien à signaler.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

from census_series_progression import census  # noqa: E402


def _git(repo: Path, *args: str) -> None:
    r = subprocess.run(["git", "-C", str(repo), *args],
                       capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise RuntimeError("git %s -> %s" % (args, r.stderr.strip()))


def _nb(p: Path) -> None:
    # Contenu distinct (le basename) : la detection de rename de git est
    # basee sur la similarite de contenu — des fichiers vides identiques
    # feraient apparier la suppression au mauvais ajout.
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(p.name)


def _build_repo(base: Path) -> Path:
    repo = base / "repo"
    repo.mkdir(parents=True, exist_ok=True)
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")

    # Série Alpha — chemin principal : 01, 02, 04 (nu), 04a..04h, 05.
    for n in ("01", "02", "04", "05"):
        _nb(repo / "Alpha" / f"Alpha-{n}.ipynb")
    for L in "abcdefgh":
        _nb(repo / "Alpha" / f"Alpha-04{L}.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "alpha chemin principal")

    # 06 d'abord au chemin principal...
    _nb(repo / "Alpha" / "Alpha-06.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "alpha 06 au principal")

    # ...puis descendu dans la sous-série Deep (capstone) + 07 créé en place.
    (repo / "Alpha" / "Deep").mkdir(parents=True, exist_ok=True)
    _git(repo, "mv", "Alpha/Alpha-06.ipynb", "Alpha/Deep/Alpha-06.ipynb")
    _nb(repo / "Alpha" / "Deep" / "Alpha-07.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "descente Deep")

    # Sous-série minuscule Solo (un carnet, créé en place).
    _nb(repo / "Alpha" / "Solo" / "Alpha-08.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "solo")

    # Série Beta — propre, contrôle négatif.
    for n in ("01", "02", "03"):
        _nb(repo / "Beta" / f"Beta-{n}.ipynb")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "beta propre")
    return repo


@pytest.fixture()
def repo(tmp_path: Path) -> Path:
    return _build_repo(tmp_path)


@pytest.fixture()
def reports(repo: Path) -> dict:
    return {r.series: r for r in census(repo)}


def test_capstone_repere_la_descente(repo: Path, reports: dict) -> None:
    alpha = reports["Alpha"]
    assert [c.current_number for c in alpha.capstones] == ["06"]
    cap = alpha.capstones[0]
    assert cap.origin_number == "06"
    assert cap.origin_path == "Alpha/Alpha-06.ipynb"
    assert cap.path == "Alpha/Deep/Alpha-06.ipynb"


def test_sequenced_accretions_flaguee(repo: Path, reports: dict) -> None:
    alpha = reports["Alpha"]
    assert [a.number for a in alpha.accretion_runs] == ["04"]
    assert alpha.accretion_runs[0].count == 8
    assert alpha.accretion_runs[0].letters == list("abcdefgh")


def test_trou_de_numerotation(repo: Path, reports: dict) -> None:
    # 03 nu absent (04 présent au nu, donc pas compté comme trou) : trou unique.
    assert reports["Alpha"].holes == [3]


def test_sous_series_minuscules(repo: Path, reports: dict) -> None:
    alpha = reports["Alpha"]
    tiny = {t.path: t.notebook_count for t in alpha.tiny_subseries}
    assert tiny == {"Alpha/Deep": 2, "Alpha/Solo": 1}


def test_severite_somme_des_quatre_lens(repo: Path, reports: dict) -> None:
    # 1 capstone + 1 run d'accrétions + 1 trou + 2 sous-séries minuscules.
    assert reports["Alpha"].severity == 5


def test_beta_propre_contrale_negatif(repo: Path, reports: dict) -> None:
    beta = reports["Beta"]
    assert beta.severity == 0
    assert beta.synthesis() == "serie propre"
    assert beta.capstones == []
    assert beta.accretion_runs == []
    assert beta.holes == []
    assert beta.tiny_subseries == []


def test_tri_par_severite(repo: Path) -> None:
    ordered = census(repo)
    sevs = [r.severity for r in ordered]
    assert sevs == sorted(sevs, reverse=True)
    assert ordered[0].series == "Alpha"
