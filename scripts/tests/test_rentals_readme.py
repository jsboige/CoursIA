"""Tests du contrat de prose du module ``scripts/rentals/calendar_sync.py``.

Le README du module montre des sorties de commande. Ce fichier verifie que ces
sorties sont bien celles de la commande reellement executee, ligne a ligne, et
que le bloc « Depuis Python » s'execute tel qu'il est ecrit. Il est separe du
test du module lui-meme pour que chaque fichier reste sous le plafond des
scripts neufs (cliquet ``scripts/ci/script_size_ceilings.d/``).

Hermetique : lecture du README du depot, aucun reseau, aucun compte.
"""

from __future__ import annotations

import importlib.util
import os
import re
import sys
from pathlib import Path

_CHEMIN = Path(__file__).resolve().parents[1] / "rentals" / "calendar_sync.py"
_SPEC = importlib.util.spec_from_file_location("rentals_calendar_sync_readme", _CHEMIN)
cs = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = cs
_SPEC.loader.exec_module(cs)

_LISIBLE = _CHEMIN.parent / "README.md"


def _blocs(texte: str, langage: str) -> list[str]:
    """Blocs de code d'un langage, tels qu'ils sont ecrits dans le README."""
    return re.findall(r"```" + langage + r"\n(.*?)\n```", texte, flags=re.S)


def _commande(bloc: str) -> tuple[list[str], list[str]]:
    """Mots de la commande d'un bloc console, puis lignes de la sortie affichee."""
    lignes = bloc.split("\n")
    mots: list[str] = []
    for numero, ligne in enumerate(lignes):
        morceau = ligne[2:] if ligne.startswith("$ ") else ligne
        if morceau.endswith("\\"):
            mots += morceau[:-1].split()
            continue
        return mots + morceau.split(), lignes[numero + 1 :]
    raise AssertionError("bloc console sans commande")


def test_les_sorties_affichees_du_readme_sont_celles_de_la_cli(capsys) -> None:
    """Le README montre une sortie par usage documente, et c'est celle de la commande."""
    texte = _LISIBLE.read_text(encoding="utf-8")
    sous_commandes: set[str] = set()
    for bloc in _blocs(texte, "console"):
        commande, attendu = _commande(bloc)
        if commande[1:3] == ["-m", "pytest"]:
            continue
        assert commande[:2] == ["python", "scripts/rentals/calendar_sync.py"], commande
        assert cs.main(commande[2:]) == 0
        capture = capsys.readouterr()
        assert capture.err == ""
        assert capture.out.rstrip("\n").split("\n") == attendu, commande
        sous_commandes.add(commande[2])
    assert sous_commandes == {"audit", "plan"}


def test_le_bloc_python_du_readme_se_lance_depuis_la_racine(capsys) -> None:
    """Le bloc « Depuis Python » s'execute tel qu'ecrit, racine du depot a l'import."""
    texte = _LISIBLE.read_text(encoding="utf-8")
    (bloc,) = _blocs(texte, "python")
    racine = _CHEMIN.parents[2]
    dossier, chemin_import, modules = Path.cwd(), list(sys.path), set(sys.modules)
    sys.path.insert(0, str(racine))
    os.chdir(racine)
    try:
        exec(compile(bloc, str(_LISIBLE), "exec"), {"__name__": "exemple_du_readme"})  # noqa: S102
        capture = capsys.readouterr()
    finally:
        os.chdir(dossier)
        sys.path[:] = chemin_import
        for nom in [nom for nom in sys.modules if nom.startswith("scripts") and nom not in modules]:
            del sys.modules[nom]
    assert capture.err == ""
    assert [ligne.split(" ")[0] for ligne in capture.out.splitlines()] == [
        "DOUBLE_RESERVATION",
        "MARGE_INSUFFISANTE",
        "BLOCAGE_MANQUANT",
        "R-B1",
        "R-A1",
        "R-B2",
        "R-A2",
        "R-B3",
        "R-A3",
    ]
