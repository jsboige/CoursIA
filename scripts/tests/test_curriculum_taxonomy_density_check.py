"""Le mode `--check-density` de #26646 : mesure, et rougit sur une couverture vide.

Le relevé de densité est une MESURE (`--density` sort toujours 0). Le mode de
contrôle en est distinct : il ne rougit que sur l'invariant qui tient
aujourd'hui -- aucun carnet déclaré sans aucun concept -- pour que la jambe CI
advisory attrape une régression de couverture sans devenir rouge en permanence
sur la médiane cible, qui n'est pas encore atteinte par trois séries.
"""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

import curriculum_taxonomy as taxonomy  # noqa: E402


def _report(rows):
    return {"density": {"taxonomies": rows, "total": {}}}


def _row(taxonomy, zero=(), median=8, notebooks=4, concepts=32):
    return {
        "taxonomy": taxonomy,
        "series": taxonomy,
        "notebooks": notebooks,
        "concepts": concepts,
        "citations": concepts,
        "concepts_per_notebook": {"min": 5, "median": median, "max": 12},
        "zero_notebooks": list(zero),
        "single_citation_concepts": 0,
        "single_notebook_concepts": 0,
        "per_notebook": {},
    }


def test_couverture_complete_passe(capsys):
    rc = taxonomy.check_density(_report([_row("search"), _row("planners")]))
    assert rc == 0
    assert "aucun carnet declare sans concept" in capsys.readouterr().out


def test_carnet_a_zero_rougit_en_nommant_le_carnet(capsys):
    report = _report([_row("search", zero=["Search/nb07.ipynb"])])
    rc = taxonomy.check_density(report)
    captured = capsys.readouterr()
    assert rc == 1
    assert "CARNET SANS CONCEPT : search Search/nb07.ipynb" in captured.err
    assert "1 carnet(s) declare(s) sans aucun concept" in captured.err


def test_mediane_sous_la_cible_mesuree_sans_rougir(capsys):
    """La cible de médiane 5 se mesure : elle ne rougit pas tant qu'elle n'est pas atteinte."""
    rc = taxonomy.check_density(_report([_row("iit", median=3)]))
    assert rc == 0
    assert "sous la cible de densite (mediane < 5) : iit mediane 3" in capsys.readouterr().err


def test_taxonomie_sans_carnet_n_est_pas_sous_la_cible(capsys):
    """Un fichier de taxonomie sans carnet déclaré n'a pas de médiane à comparer."""
    rc = taxonomy.check_density(_report([_row("vide", median=0, notebooks=0)]))
    assert rc == 0
    assert "sous la cible" not in capsys.readouterr().err


@pytest.fixture
def repo_temoin(tmp_path: Path) -> Path:
    """Deux taxonomies, dont un carnet déclaré sans concept."""
    directory = tmp_path / "docs" / "curriculum" / "taxonomy"
    directory.mkdir(parents=True)
    (directory / "couverte.json").write_text(json.dumps({
        "series": "couverte",
        "notebooks": ["couverte/ok.ipynb"],
        "concepts": [{"id": "concept", "citations": [{"notebook": "couverte/ok.ipynb"}]}],
    }), encoding="utf-8")
    (directory / "vide.json").write_text(json.dumps({
        "series": "vide",
        "notebooks": ["vide/sans-concept.ipynb"],
        "concepts": [],
    }), encoding="utf-8")
    return tmp_path


def test_main_check_density_signale_le_carnet(repo_temoin: Path, capsys) -> None:
    rc = taxonomy.main(["--check-density", "--repo-root", str(repo_temoin)])
    captured = capsys.readouterr()
    assert rc == 1
    assert "CARNET SANS CONCEPT : vide vide/sans-concept.ipynb" in captured.err
    assert "Densité des taxonomies" in captured.out


def test_main_refuse_check_density_et_json(repo_temoin: Path, capsys) -> None:
    with pytest.raises(SystemExit) as exc:
        taxonomy.main(["--check-density", "--json", "--repo-root", str(repo_temoin)])
    assert exc.value.code == 2
    assert "--json ne se combine pas avec --check-density" in capsys.readouterr().err
