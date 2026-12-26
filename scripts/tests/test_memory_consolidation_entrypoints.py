"""L'ancien point d'entrée du pilote et sa nouvelle cible restent exécutables (#30186, T3).

Le pré-enregistrement scellé de PT-16 et l'artefact de la passe de référence
citent `scripts/coordination/memory_consolidation_pilot.py` : ce chemin doit
rester le même instrument que celui de `memory_consolidation/`.
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ANCIEN = ROOT / "scripts" / "coordination" / "memory_consolidation_pilot.py"
NOUVEAU = (ROOT / "scripts" / "coordination" / "memory_consolidation"
           / "memory_consolidation_pilot.py")


def _jouer(chemin: Path, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, str(chemin), *args],
                          capture_output=True, text=True, encoding="utf-8",
                          cwd=ROOT)


def test_les_deux_points_d_entree_affichent_l_aide():
    for chemin in (ANCIEN, NOUVEAU):
        run = _jouer(chemin, "--help")
        assert run.returncode == 0, run.stderr
        assert "usage:" in run.stdout.lower()


def test_les_deux_points_d_entree_rendent_le_meme_self_check():
    runs = [_jouer(chemin, "--self-check") for chemin in (ANCIEN, NOUVEAU)]
    assert all(run.returncode == 0 for run in runs), [r.stderr for r in runs]
    assert runs[0].stdout == runs[1].stdout
    assert "SELF-CHECK : OK" in runs[0].stdout
