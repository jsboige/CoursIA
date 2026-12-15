"""Tests de l'organe `census_series_progression` (#29557, fille de #29556).

Le fixture est un repo git temporaire portant :
- une série `Alpha` en désordre : un trou (03), une séquence d'accrétions
  04a..04h (8 lettres), une sous-série descendue `Deep` avec son capstone
  (06, renommé depuis le chemin principal) + un carnet créé en place (07),
  et une sous-série minuscule `Solo` d'un seul carnet (08) ;
- une série `Beta` propre (01..03) : contrôle négatif, rien à signaler.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

from census_series_progression import census, last_content_commit, _normalize_renamed_refs  # noqa: E402
from subseries_forms import (  # noqa: E402
    FORME_A,
    FORME_B,
    FORME_MIXTE,
    escalier_admis,
    forme_de,
)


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


def _commit_at(repo: Path, message: str, date: str) -> None:
    _git(repo, "add", "-A")
    env = dict(os.environ, GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
    subprocess.run(["git", "-C", str(repo), "commit", "-qm", message], env=env, check=True)


def test_date_de_contenu_suit_rename_et_ignore_sorties(tmp_path: Path) -> None:
    repo = tmp_path / "dates"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    notebook = {"cells": [{"cell_type": "code", "source": ["print(1)"], "outputs": []}]}
    path = repo / "old.ipynb"
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "creation", "2026-01-01T12:00:00+00:00")
    notebook["cells"][0]["source"] = ["print(2)"]
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "une lecon", "2026-01-02T12:00:00+00:00")
    _git(repo, "mv", "old.ipynb", "new.ipynb")
    _commit_at(repo, "renommage", "2026-01-03T12:00:00+00:00")
    path = repo / "new.ipynb"
    notebook["cells"][0]["outputs"] = [{"output_type": "stream", "text": "2"}]
    notebook["metadata"] = {"execution": "nouvelle"}
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "sorties et metadonnees", "2026-01-04T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-02T12:00:00")
    notebook["cells"][0]["source"] = ["print(3)"]
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "densite pedagogique", "2026-01-05T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-05T12:00:00")
    notebook["cells"].append({"cell_type": "markdown", "source": ["Une nouvelle explication"]})
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "densite de probabilite", "2026-01-06T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-06T12:00:00")
    notebook["cells"].append({"cell_type": "markdown", "source": ["Bilan de la seance"]})
    path.write_text(json.dumps(notebook))
    _commit_at(repo, "Add(audio,#13410): densite pedagogique", "2026-01-07T12:00:00+00:00")
    assert last_content_commit(repo, "new.ipynb").startswith("2026-01-06T12:00:00")


def test_remplacement_de_reference_ne_masque_pas_une_autre_modification(tmp_path: Path) -> None:
    repo = tmp_path / "references"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    target = repo / "cible.ipynb"
    target.write_text("une cible assez longue pour etre reconnue par git")
    path = repo / "lecon.ipynb"

    def write(source: str) -> None:
        path.write_text(json.dumps({"cells": [{"cell_type": "code", "source": [source]}]}))

    write('nom = "cible"\nvaleur = 1')
    _commit_at(repo, "creation", "2026-01-01T12:00:00Z")
    _git(repo, "mv", "cible.ipynb", "nouvelle.ipynb")
    write('nom = "nouvelle"\nvaleur = 2')
    _commit_at(repo, "renomme et change la lecon", "2026-01-02T12:00:00Z")
    date = subprocess.check_output(["git", "-C", str(repo), "log", "-1", "--format=%cI"],
                                   text=True, encoding="utf-8", errors="replace").strip()
    assert last_content_commit(repo, "lecon.ipynb") == date


# --- bornage de la mesure par `--series` (#30722) ---------------------------
#
# Avant le correctif, `main()` mesurait tout l'arbre puis filtrait l'affichage :
# chaque carnet de sous-serie coutant un `git log --follow`, une requete bornee
# payait la totalite du recensement (mesure du 2026-12-09 : trente minutes sans
# une ligne de sortie sur `--series Sudoku`). Ces tests verrouillent le fait que
# les prefixes non demandes ne sont *jamais mesures*, sans mesurer de duree.


def test_prefixe_demande_est_la_seule_serie_mesuree(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    vus: list[str] = []
    vrai = mod.census_series

    def espion(r: Path, prefix: str, paths: list[str]):
        vus.append(prefix)
        return vrai(r, prefix, paths)

    monkeypatch.setattr(mod, "census_series", espion)
    rapports = mod.census(repo, {"Beta"})
    assert vus == ["Beta"]
    assert [r.series for r in rapports] == ["Beta"]


def test_borne_ne_perd_aucune_mesure_de_la_serie(repo: Path) -> None:
    (alpha,) = census(repo, {"Alpha"})
    assert alpha.series == "Alpha"
    assert [c.current_number for c in alpha.capstones] == ["06"]
    assert [a.number for a in alpha.accretion_runs] == ["04"]
    assert alpha.holes == [3]
    assert alpha.severity == 5


def test_prefixe_inconnu_ne_mesure_rien_et_rend_vide(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    vus: list[str] = []
    monkeypatch.setattr(mod, "census_series",
                        lambda r, p, ps: vus.append(p) or None)
    assert mod.census(repo, {"Gamma"}) == []
    assert vus == []


def test_deux_prefixes_demandes_sont_mesures_ensemble(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    vus: list[str] = []
    vrai = mod.census_series

    def espion(r: Path, prefix: str, paths: list[str]):
        vus.append(prefix)
        return vrai(r, prefix, paths)

    monkeypatch.setattr(mod, "census_series", espion)
    assert sorted(r.series for r in mod.census(repo, {"Alpha", "Beta"})) == ["Alpha", "Beta"]
    assert sorted(vus) == ["Alpha", "Beta"]


def test_rename_sans_rapport_ne_masque_pas_un_lien_qualifie(tmp_path: Path) -> None:
    repo = tmp_path / "liens"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.com")
    _git(repo, "config", "user.name", "Test")
    (repo / "serie" / "unrelated").mkdir(parents=True)
    (repo / "serie" / "unrelated" / "old.ipynb").write_text("carnet ancien assez distinct")
    path = repo / "lecon.ipynb"

    def write(link: str) -> None:
        path.write_text(json.dumps({"cells": [{"cell_type": "markdown", "source": [link]}]}))

    write("[lecon](other/old.ipynb)")
    _commit_at(repo, "creation", "2026-01-01T12:00:00Z")
    _git(repo, "mv", "serie/unrelated/old.ipynb", "serie/unrelated/new.ipynb")
    write("[lecon](other/new.ipynb)")
    _commit_at(repo, "changement", "2026-01-02T12:00:00Z")
    assert last_content_commit(repo, "lecon.ipynb").startswith("2026-01-02T12:00:00")
    sha = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"],
                                  text=True, encoding="utf-8", errors="replace").strip()
    cells = (("markdown", "unrelated/old.ipynb et other/old.ipynb"),)
    assert _normalize_renamed_refs(repo, sha, cells) == (("markdown", "unrelated/new.ipynb et other/old.ipynb"),)


# --- les deux formes de sous-serie (doctrine §4ter, #29933) ------------------
#
# Le recensement doit distinguer la forme A (sous-domaine : l'escalier entre tot
# dans la serie mere, le capstone de fin est un defaut) de la forme B (banc de
# recherche : le capstone de fin est admis). Une sous-serie non classee garde la
# lecture par defaut — la forme A est le cas general — et doit etre signalee.


def test_registre_des_formes_classe_les_sous_series_connues() -> None:
    assert forme_de("Probas/DecisionTheory") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/Probas/DecisionTheory") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/Probas/Causalite") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/RL/PostTraining") == FORME_A
    assert forme_de("MyIA.AI.Notebooks/Probas/Applications") == FORME_MIXTE
    # La cle la plus specifique prime : Percolation est B, pas « mixte ».
    assert forme_de("MyIA.AI.Notebooks/Probas/Applications/Percolation") == FORME_B


def test_une_sous_serie_inconnue_nest_pas_classee() -> None:
    assert forme_de("Alpha/Deep") is None
    assert forme_de("MyIA.AI.Notebooks/GameTheory/SocialChoice") is None


def test_seule_la_forme_b_admet_l_escalier_en_fin() -> None:
    assert escalier_admis(FORME_B) is True
    assert escalier_admis(FORME_A) is False
    assert escalier_admis(FORME_MIXTE) is False
    assert escalier_admis(None) is False


def test_capstone_de_forme_b_nest_pas_un_defaut(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    monkeypatch.setattr(mod, "forme_de",
                        lambda d: FORME_B if d == "Alpha/Deep" else None)
    (alpha,) = mod.census(repo, {"Alpha"})
    assert alpha.capstones[0].admis is True
    assert alpha.capstones_defauts == []
    # 5 defauts avant (1 capstone + 1 accretion + 1 trou + 2 sous-series
    # minuscules) : le capstone admis ne compte plus.
    assert alpha.severity == 4
    assert "1 admis (forme B)" in alpha.synthesis()


def test_capstone_de_forme_a_reste_un_defaut(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    monkeypatch.setattr(mod, "forme_de",
                        lambda d: FORME_A if d == "Alpha/Deep" else None)
    (alpha,) = mod.census(repo, {"Alpha"})
    assert alpha.capstones[0].admis is False
    assert len(alpha.capstones_defauts) == 1
    assert alpha.severity == 5
    assert "1 capstone(s)" in alpha.synthesis()


def test_sous_serie_non_classee_est_signalee(repo: Path) -> None:
    import census_series_progression as mod

    (alpha,) = mod.census(repo, {"Alpha"})
    assert alpha.subseries_formes == {"Alpha/Deep": None, "Alpha/Solo": None}
    rendu = mod.render_text([alpha])
    assert "Alpha/Deep (forme non classee)" in rendu
    assert alpha.severity == 5


def test_le_rendu_signale_le_capstone_admis(repo: Path, monkeypatch) -> None:
    import census_series_progression as mod

    monkeypatch.setattr(mod, "forme_de",
                        lambda d: FORME_B if d == "Alpha/Deep" else None)
    (alpha,) = mod.census(repo, {"Alpha"})
    rendu = mod.render_text([alpha])
    assert "[escalier en fin admis, forme B]" in rendu
    assert "Alpha/Deep (forme B)" in rendu
