"""Greffon pytest : secondes passees par fichier de test, ecrites en fin de session.

`shard_pytest_paths.py` repartit les fichiers de test entre les trois jambes CPU
d'apres un cout estime. Ce greffon fournit la mesure qui manque a cette
estimation : le temps reel, sur le runner qui joue la suite.

Pourquoi pas `pytest --durations=0` : le rapport ecrit une ligne par test et par
phase (des milliers par jambe) et tait les tests de moins de 5 ms. La somme par
fichier est exacte et tient en une ligne.

Inerte sans la variable `DUREES_SORTIE` (chemin du fichier a ecrire). Le format
est celui d'une ligne du rapport `--durations`, `<secondes>s call <fichier>`,
pour que les outils qui lisent ce rapport lisent aussi celui-ci.

Un defaut d'ecriture ne change jamais le verdict des tests : il est annonce, et
la session garde son code de sortie.
"""

from __future__ import annotations

import os
from pathlib import Path

ENV_SORTIE = "DUREES_SORTIE"


class Durees:
    """Additionne les phases setup, call et teardown de chaque test, par fichier."""

    def __init__(self, sortie: Path) -> None:
        self.sortie = sortie
        self.totaux: dict[str, float] = {}

    def pytest_runtest_logreport(self, report) -> None:  # noqa: ANN001 - hook pytest
        fichier = report.nodeid.split("::", 1)[0]
        self.totaux[fichier] = self.totaux.get(fichier, 0.0) + report.duration

    def pytest_sessionfinish(self) -> None:
        lignes = [
            f"{duree:.3f}s call {fichier}"
            for fichier, duree in sorted(self.totaux.items(), key=lambda c: (-c[1], c[0]))
        ]
        try:
            self.sortie.parent.mkdir(parents=True, exist_ok=True)
            self.sortie.write_text("".join(f"{ligne}\n" for ligne in lignes), encoding="utf-8", newline="\n")
        except OSError as erreur:
            print(f"durees par fichier : non ecrites ({erreur})")


def pytest_configure(config) -> None:  # noqa: ANN001 - hook pytest
    """S'installe dans le seul processus maitre : il recoit les rapports de tous les workers."""
    sortie = os.environ.get(ENV_SORTIE, "").strip()
    if not sortie or hasattr(config, "workerinput"):
        return
    config.pluginmanager.register(Durees(Path(sortie)), "coursia-durees-par-fichier")
