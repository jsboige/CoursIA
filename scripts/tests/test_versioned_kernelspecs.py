"""Les kernelspecs versionnes de ``scripts/kernels/`` peuvent demarrer.

Sans ``{connection_file}`` dans ``argv``, Jupyter lance l'interpreteur sans lui
donner le fichier de connexion : le noyau meurt avant de repondre.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

KERNELS = Path(__file__).resolve().parents[1] / "kernels"
SPECS = sorted(KERNELS.glob("*/kernel.json"))


def test_des_kernelspecs_sont_mesures():
    assert SPECS, f"aucun kernel.json sous {KERNELS}"


@pytest.mark.parametrize("spec", SPECS, ids=lambda p: p.parent.name)
def test_argv_transmet_le_fichier_de_connexion(spec):
    argv = json.loads(spec.read_text(encoding="utf-8"))["argv"]
    assert "{connection_file}" in argv, f"{spec} : argv = {argv}"
