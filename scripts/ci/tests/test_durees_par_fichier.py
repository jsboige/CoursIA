"""Le greffon de durees est compact, cumulatif et n'affecte pas le verdict."""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

CI = Path(__file__).resolve().parents[1]
RACINE = CI.parents[1]
WORKFLOW = RACINE / ".github" / "workflows" / "scripts-tests.yml"
MOD_PATH = CI / "measured_test_costs.py"
SPEC = importlib.util.spec_from_file_location("measured_test_costs", MOD_PATH)
assert SPEC is not None and SPEC.loader is not None
couts = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(couts)


def jouer(racine: Path, sortie: str | None, *options: str) -> subprocess.CompletedProcess[str]:
    """Lance un projet pytest jetable avec le greffon reel."""
    (racine / "pytest.ini").write_text("[pytest]\n", encoding="utf-8")
    (racine / "test_lent.py").write_text(
        "import time\n\n"
        "def test_a():\n    time.sleep(0.3)\n\n"
        "def test_b():\n    time.sleep(0.2)\n",
        encoding="utf-8",
    )
    (racine / "test_rouge.py").write_text(
        "def test_c():\n    assert 0 == 1\n", encoding="utf-8"
    )
    env = {
        cle: valeur
        for cle, valeur in os.environ.items()
        if not cle.startswith(("PYTEST_", "SHARD_", "DUREES_"))
    }
    env["PYTHONPATH"] = str(CI)
    if sortie is not None:
        env["DUREES_SORTIE"] = sortie
    return subprocess.run(
        [
            sys.executable,
            "-m",
            "pytest",
            "-q",
            "-p",
            "durees_par_fichier",
            "-p",
            "no:cacheprovider",
            *options,
        ],
        cwd=racine,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )


class TestDureesParFichier:
    @pytest.mark.parametrize("options", [(), ("-n", "2", "--dist", "loadscope")],
                             ids=["seul", "xdist"])
    def test_une_ligne_par_fichier_et_verdict_inchange(
        self, tmp_path: Path, options: tuple[str, ...]
    ) -> None:
        sortie = tmp_path / "sous" / "dossier" / "durees.txt"

        fini = jouer(tmp_path, str(sortie), *options)

        assert fini.returncode == 1, fini.stdout + fini.stderr
        durees = couts.parse_durations(sortie.read_text(encoding="utf-8"))
        assert set(durees) == {"test_lent.py", "test_rouge.py"}
        # 0,3 s + 0,2 s de sommeil : le total mesure vaut au moins 0,5 s.
        # Sous xdist, le maitre additionne les phases recues des workers --
        # un double compte (worker ET maitre) porterait le total a 1 s ou plus.
        assert 0.5 <= durees["test_lent.py"] < 1.0, durees

    @pytest.mark.parametrize("sortie", [None, ""], ids=["absente", "vide"])
    def test_reste_inerte_sans_variable(self, tmp_path: Path, sortie: str | None) -> None:
        fini = jouer(tmp_path, sortie)

        assert fini.returncode == 1, fini.stdout + fini.stderr
        assert not list(tmp_path.rglob("*.txt"))

    def test_erreur_ecriture_ne_change_pas_le_verdict(self, tmp_path: Path) -> None:
        (tmp_path / "bouchon").write_text("", encoding="utf-8")

        fini = jouer(tmp_path, str(tmp_path / "bouchon" / "durees.txt"))

        assert fini.returncode == 1, fini.stdout + fini.stderr
        assert "non ecrites" in fini.stdout

    def test_le_rapport_alimente_la_table_de_couts(self, tmp_path: Path) -> None:
        """L'artefact se lit tel quel par l'organe de la table (#25510)."""
        sortie = tmp_path / "durees.txt"

        fini = jouer(tmp_path, str(sortie))

        assert fini.returncode == 1, fini.stdout + fini.stderr
        totaux = couts.parse_durations(sortie.read_text(encoding="utf-8"))
        couts.write_table(
            tmp_path,
            totaux,
            source="test du greffon de durees",
            relpath="table.json",
        )
        table = json.loads((tmp_path / "table.json").read_text(encoding="utf-8"))
        assert set(table["files"]) == {"test_lent.py", "test_rouge.py"}
        assert table["files"]["test_lent.py"] == round(totaux["test_lent.py"], 3)


def test_les_deux_lancements_de_la_suite_portent_le_greffon() -> None:
    """Le greffon est charge par les DEUX lancements de la suite partagee.

    Sans ce greffon, la jambe qui joue la suite ne produit aucune mesure :
    le tableau de durees resterait celui d'une observation locale.
    """
    lancements = [
        ligne
        for ligne in WORKFLOW.read_text(encoding="utf-8").splitlines()
        if "-p shard_pytest_paths" in ligne and not ligne.lstrip().startswith("#")
    ]
    assert len(lancements) == 2, "portee restreinte et pleine suite"
    assert all("-p durees_par_fichier" in ligne for ligne in lancements)
