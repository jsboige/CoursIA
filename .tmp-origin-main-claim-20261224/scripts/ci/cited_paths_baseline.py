"""Baseline de l'organe des chemins cites -- `scripts/ci/check_cited_paths.py`.

La baseline est l'**etat des lieux** des jetons non resolus : un jeton qui
y figure est une dette connue, un jeton qui n'y figure pas et qui apparait
est une **offense de la PR**. L'organe la lit, l'ecrit, et sait dire ce
qu'elle contient.

Ce module est **separe** du scanner (`check_cited_paths.py`) pour une
raison de taille, pas de conception : l'organe a franchi le plafond des
800 lignes des scripts neufs (#26364) en ajoutant le mode `--base`. Les
fonctions ci-dessous n'ont besoin d'aucun type du scanner -- elles lisent
et ecrivent des donnees, elles ne décident de rien -- le module est donc
**sans dependance**, et l'organe les reexporte pour que sa surface
publique (`check_cited_paths.lire_baseline`) ne change pas.

Mesure : le comptage des lignes est `len(texte.splitlines())`, la convention
du cliquet de taille (`scripts/tests/test_script_size_ratchet.py`).
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any


def baseline_path(root: Path) -> Path:
    """Fichier de baseline de l'organe."""
    return root / "scripts" / "tests" / "baseline_cited_paths.json"


def ecrire_baseline(resultat: Any, chemin: Path) -> None:
    """Fige l'etat courant des jetons non resolus."""
    entrees = sorted(
        ({"source": j.source, "surface": j.surface, "target": j.target}
         for j in resultat.non_resolus),
        key=lambda d: (d["source"], d["target"]),
    )
    donnees = {
        "jetons_non_resolus": entrees,
        "occurrences": resultat.occurrences,
        "fichiers": resultat.fichiers,
    }
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(json.dumps(donnees, indent=2, ensure_ascii=False) + "\n",
                      encoding="utf-8")


def lire_baseline(chemin: Path) -> set[tuple[str, str]]:
    """Jetons connus de la baseline ; ensemble vide si la baseline manque."""
    if not chemin.is_file():
        return set()
    try:
        donnees = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return set()
    return cles_baseline(donnees)


def cles_baseline(donnees: dict) -> set[tuple[str, str]]:
    """Couples (source, cible) que porte une baseline lue."""
    return {(d["source"], d["target"]) for d in donnees.get("jetons_non_resolus", [])}
