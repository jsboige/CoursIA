"""Tests de la garde de coherence contrat de dependances / execution commitee.

Le cas fondateur est une **pin composee** : `numpy>=1.24,<2.0` n'est pas
violee par une version qui respecte la premiere borne. Un lecteur qui
ne verifie que `>=1.24` laisse passer la version 2.5.2 -- c'est
exactement le defaut qui a produit la dette de KNOTS-06.
"""

import json
import sys
from pathlib import Path

import pytest

# Raccord du module sous test (scripts/notebook_tools/).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_requirements_contract import (  # noqa: E402
    Bound,
    check_notebook,
    main,
    parse_pins,
    resolve_targets,
    run,
    satisfies,
)

REPO_ROOT = Path(__file__).resolve().parents[3]

# Dette connue sur `origin/main` : KNOTS-06 (reparée par #31963). Le
# ratchet tolere cette entree et se resserre des que la reparation est
# fusionnee -- tout autre ecart fait echouer le test.
KNOWN_DEBT = "KNOTS-06-Empilements-Cercles-Python.ipynb"


def _write_notebook(directory: Path, stem: str, outputs: list[str]) -> Path:
    """Ecrit un carnet minimal dont la cellule 1 affiche un temoin."""
    directory = directory / "MyIA.AI.Notebooks"
    directory.mkdir(parents=True, exist_ok=True)
    notebook = directory / f"{stem}.ipynb"
    notebook.write_text(
        json.dumps(
            {
                "cells": [
                    {
                        "cell_type": "code",
                        "source": ["print('temoin')"],
                        "outputs": [
                            {
                                "name": "stdout",
                                "output_type": "stream",
                                "text": [line],
                            }
                            for line in outputs
                        ],
                        "execution_count": 1,
                    }
                ],
                "metadata": {"language_info": {"version": "3.13.16"}},
                "nbformat": 4,
                "nbformat_minor": 5,
            }
        ),
        encoding="utf-8",
    )
    return notebook


def _write_requirements(directory: Path, stem: str, body: str) -> Path:
    """Ecrit le fichier requirements jumeau d'un carnet."""
    directory = directory / "MyIA.AI.Notebooks"
    directory.mkdir(parents=True, exist_ok=True)
    requirements = directory / f"{stem}-requirements.txt"
    requirements.write_text(body, encoding="utf-8")
    return requirements


def test_composite_pin_checks_every_bound() -> None:
    # Les DEUX bornes sont enregistrees : une lecture de la seule
    # premiere borne laisserait passer la version 2.5.2.
    pins = parse_pins("numpy>=1.24,<2.0\n")
    assert [b.render() for b in pins["numpy"]] == [">=1.24", "<2.0"]
    assert satisfies("2.5.2", pins["numpy"]) is False
    assert satisfies("1.26.4", pins["numpy"]) is True


def test_committed_execution_violating_the_pin_is_detected(tmp_path: Path) -> None:
    notebook = _write_notebook(tmp_path, "Demo", ["numpy 2.5.2\n"])
    _write_requirements(tmp_path, "Demo", "numpy>=1.24,<2.0\n")
    findings = check_notebook(notebook, tmp_path)
    assert len(findings) == 1
    assert findings[0].package == "numpy"
    assert findings[0].version == "2.5.2"
    assert findings[0].source == "execute"


def test_committed_execution_inside_the_bounds_is_accepted(tmp_path: Path) -> None:
    notebook = _write_notebook(tmp_path, "Demo", ["numpy 1.26.4\n"])
    _write_requirements(tmp_path, "Demo", "numpy>=1.24,<2.0\n")
    assert check_notebook(notebook, tmp_path) == []


def test_recorded_version_violating_its_own_pin_is_detected(tmp_path: Path) -> None:
    notebook = _write_notebook(tmp_path, "Demo", ["numpy 2.5.2\n"])
    _write_requirements(
        tmp_path,
        "Demo",
        "# Versions de l'execution enregistree : numpy 2.5.2\nnumpy>=1.24,<2.0\n",
    )
    findings = check_notebook(notebook, tmp_path)
    sources = {f.source for f in findings}
    assert "record" in sources
    assert "execute" in sources


def test_unpinned_package_is_ignored(tmp_path: Path) -> None:
    # Le carnet affiche torch, mais son contrat ne fixe que numpy :
    # aucune borne ne peut etre violee.
    notebook = _write_notebook(tmp_path, "Demo", ["torch 2.5.2\n"])
    _write_requirements(tmp_path, "Demo", "numpy>=1.24\n")
    assert check_notebook(notebook, tmp_path) == []


def test_notebook_without_sibling_contract_is_ignored(tmp_path: Path) -> None:
    notebook = _write_notebook(tmp_path, "Demo", ["numpy 2.5.2\n"])
    assert check_notebook(notebook, tmp_path) == []


def test_compatible_release_operator() -> None:
    bounds = [Bound("~=", "1.24")]
    assert satisfies("1.24.4", bounds) is True
    assert satisfies("1.25.0", bounds) is False
    assert satisfies("1.23.9", bounds) is False


def test_wildcard_equality() -> None:
    bounds = [Bound("==", "1.24.*")]
    assert satisfies("1.24.4", bounds) is True
    assert satisfies("1.25.0", bounds) is False


def test_paths_file_is_honoured(tmp_path: Path, capsys) -> None:
    notebook = _write_notebook(tmp_path, "Demo", ["numpy 2.5.2\n"])
    _write_requirements(tmp_path, "Demo", "numpy>=1.24,<2.0\n")
    listing = tmp_path / "changed.txt"
    listing.write_text(
        notebook.relative_to(tmp_path).as_posix() + "\n", encoding="utf-8"
    )
    code = main(
        ["--root", str(tmp_path), "--paths-file", str(listing), "--json"]
    )
    assert code == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["notebooks_scanned"] == 1


def test_requirements_path_resolves_to_its_notebook(tmp_path: Path) -> None:
    notebook = _write_notebook(tmp_path, "Demo", ["numpy 2.5.2\n"])
    requirements = _write_requirements(tmp_path, "Demo", "numpy>=1.24,<2.0\n")
    targets = resolve_targets(tmp_path, [str(requirements)])
    assert targets == [notebook]


def test_main_returns_one_on_incoherence(tmp_path: Path, capsys) -> None:
    _write_notebook(tmp_path, "Demo", ["numpy 2.5.2\n"])
    _write_requirements(tmp_path, "Demo", "numpy>=1.24,<2.0\n")
    code = main(["--root", str(tmp_path), "--json"])
    assert code == 1
    payload = json.loads(capsys.readouterr().out)
    assert len(payload["findings"]) == 1


def test_main_returns_zero_on_coherence(tmp_path: Path, capsys) -> None:
    _write_notebook(tmp_path, "Demo", ["numpy 1.26.4\n"])
    _write_requirements(tmp_path, "Demo", "numpy>=1.24,<2.0\n")
    code = main(["--root", str(tmp_path), "--json"])
    assert code == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["findings"] == []


def test_repository_scan_reports_no_new_incoherence() -> None:
    # Ratchet : sur `origin/main`, la seule incoherence connue est
    # KNOTS-06 (reparée par #31963). Tout autre ecart echoue le test.
    report = run(REPO_ROOT, [])
    unexpected = [
        f for f in report["findings"] if KNOWN_DEBT not in f["notebook"]
    ]
    assert unexpected == []
    assert report["notebooks_scanned"] > 0


@pytest.mark.parametrize("path", ["MyIA.AI.Notebooks", "does-not-exist"])
def test_missing_root_is_a_usage_error(tmp_path: Path, path: str) -> None:
    assert main(["--root", str(tmp_path / path)]) == 2
