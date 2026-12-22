"""Le greffon mesure par fichier, une seule fois par test, et ne touche pas au verdict."""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

CI = Path(__file__).resolve().parents[1]
WORKFLOW = CI.parents[1] / ".github/workflows/scripts-tests.yml"
LIGNE = re.compile(r"^(?P<duree>[0-9]+(?:\.[0-9]+)?)s\s+(?P<phase>call|setup|teardown)\s+(?P<nodeid>\S+)")


def jouer(racine: Path, sortie: str | None, *options: str) -> subprocess.CompletedProcess:
    (racine / "pytest.ini").write_text("[pytest]\n", encoding="utf-8")
    (racine / "test_lent.py").write_text(
        "import time\n\ndef test_a():\n    time.sleep(0.3)\n\ndef test_b():\n    time.sleep(0.2)\n", encoding="utf-8"
    )
    (racine / "test_rouge.py").write_text("def test_c():\n    assert 0 == 1\n", encoding="utf-8")
    env = {c: v for c, v in os.environ.items() if not c.startswith(("PYTEST_", "SHARD_", "DUREES_"))}
    env["PYTHONPATH"] = str(CI)
    if sortie is not None:
        env["DUREES_SORTIE"] = sortie
    return subprocess.run(
        [sys.executable, "-m", "pytest", "-q", "-p", "durees_par_fichier", "-p", "no:cacheprovider", *options],
        cwd=racine, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )


def lire(chemin: Path) -> dict[str, float]:
    trouves = [LIGNE.match(ligne) for ligne in chemin.read_text(encoding="utf-8").splitlines()]
    assert all(trouves), "chaque ligne se lit comme une ligne de `--durations`"
    return {t["nodeid"]: float(t["duree"]) for t in trouves}


@pytest.mark.parametrize("options", [(), ("-n", "2", "--dist", "loadscope")], ids=["seul", "xdist"])
def test_une_ligne_par_fichier_et_le_verdict_reste(tmp_path: Path, options: tuple[str, ...]) -> None:
    sortie = tmp_path / "sous/dossier/1.txt"
    fini = jouer(tmp_path, str(sortie), *options)
    assert fini.returncode == 1, fini.stdout + fini.stderr
    durees = lire(sortie)
    assert set(durees) == {"test_lent.py", "test_rouge.py"}
    # 0,5 s de sommeil : compte une fois. Un double compte (workers et maitre) donnerait 1 s ou plus.
    assert 0.5 <= durees["test_lent.py"] < 1.0


@pytest.mark.parametrize("sortie", [None, ""], ids=["absente", "vide"])
def test_inerte_sans_la_variable(tmp_path: Path, sortie: str | None) -> None:
    assert jouer(tmp_path, sortie).returncode == 1
    assert sorted(c.name for c in tmp_path.iterdir() if c.suffix == ".txt") == []


def test_une_sortie_impossible_ne_change_pas_le_verdict(tmp_path: Path) -> None:
    (tmp_path / "bouchon").write_text("", encoding="utf-8")
    fini = jouer(tmp_path, str(tmp_path / "bouchon/1.txt"))
    assert fini.returncode == 1
    assert "non ecrites" in fini.stdout


def test_les_deux_lancements_de_la_suite_portent_le_greffon() -> None:
    lancements = [
        ligne for ligne in WORKFLOW.read_text(encoding="utf-8").splitlines()
        if "-p shard_pytest_paths" in ligne and not ligne.lstrip().startswith("#")
    ]
    assert len(lancements) == 2, "portee restreinte et pleine suite"
    assert all("-p durees_par_fichier" in ligne for ligne in lancements)
