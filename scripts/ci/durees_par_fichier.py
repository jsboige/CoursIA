"""Greffon pytest de mesure des durees par fichier de test.

Le greffon additionne les phases `setup`, `call` et `teardown` dans le
processus MAITRE, puis ecrit une ligne par fichier de test dans le format
exact d'un rapport pytest `--durations` -- celui que sait lire
`scripts/ci/measured_test_costs.py`. La table de couts peut donc etre
reconstruite a partir des artefacts publies par la CI, sans rejouer la suite
en local.

Contrat avec le workflow `scripts-tests.yml` :

* la variable `DUREES_SORTIE` porte le chemin du rapport a ecrire ; sans
  elle (ou avec une valeur vide) le greffon est INERTE ;
* le greffon s'enregistre dans le processus maitre uniquement : sous xdist,
  les workers ne comptabilisent rien, et le maitre recoit une fois par phase
  le rapport de chaque worker -- un test n'est donc compte qu'une fois ;
* une erreur d'ecriture est VISIBLE dans la sortie, sans remplacer le
  verdict de pytest : la mesure n'est jamais une raison de faire echouer la
  jambe.
"""

from __future__ import annotations

import os
from pathlib import Path
from typing import Any

ENV_SORTIE = "DUREES_SORTIE"


class Durees:
    """Additionne les phases de chaque test et publie le total par fichier."""

    def __init__(self, sortie: Path) -> None:
        self.sortie = sortie
        self.totaux: dict[str, float] = {}

    def pytest_runtest_logreport(self, report: Any) -> None:
        """Accumule setup, call et teardown sans compter deux fois xdist."""
        fichier = str(report.nodeid).split("::", 1)[0].replace("\\", "/")
        self.totaux[fichier] = self.totaux.get(fichier, 0.0) + float(report.duration)

    def pytest_sessionfinish(self) -> None:
        """Ecrit le rapport compact, lisible par `measured_test_costs.py`."""
        lignes = [
            f"{duree:.3f}s call {fichier}\n"
            for fichier, duree in sorted(
                self.totaux.items(), key=lambda item: (-item[1], item[0])
            )
        ]
        try:
            self.sortie.parent.mkdir(parents=True, exist_ok=True)
            self.sortie.write_text("".join(lignes), encoding="utf-8", newline="\n")
        except OSError as erreur:
            print(f"durees par fichier : non ecrites ({erreur})")


def pytest_configure(config: Any) -> None:
    """N'enregistre qu'un collecteur, dans le maitre pytest."""
    sortie = os.environ.get(ENV_SORTIE, "").strip()
    if not sortie or hasattr(config, "workerinput"):
        return
    config.pluginmanager.register(Durees(Path(sortie)), "coursia-durees-par-fichier")
