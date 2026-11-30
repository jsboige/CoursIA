"""Le mode `--check-density` de #26646 : mesure, et rougit sur une couverture vide.

Le relevé de densité est une MESURE (`--density` sort toujours 0). Le mode de
contrôle en est distinct : il ne rougit que sur l'invariant qui tient
aujourd'hui -- aucun carnet déclaré sans aucun concept -- pour que la jambe CI
advisory attrape une régression de couverture sans devenir rouge en permanence
sur la médiane cible, qui n'est pas encore atteinte par trois séries.
"""
import sys
from pathlib import Path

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
