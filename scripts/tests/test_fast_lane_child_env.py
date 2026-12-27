"""Frontiere de processus de ``run_argv`` : ce que l'enfant ENCODE.

La fast lane lance chaque garde du registre comme un enfant et lit sa sortie
en UTF-8. ``encoding="utf-8"`` du cote du parent ne dit que comment le parent
DECODE : un enfant ``python`` dont stdout est un tube encode avec
``locale.getpreferredencoding()`` -- cp1252 sur un Windows francais -- et
meurt sur le premier caractere hors page.

Mesure fondatrice (2026-12-03, siege po-2028, PR #30179, issue #30290) : deux
gardes delta ont rendu ROUGE a delta nul -- ``exercise_leak_delta.py`` imprime
U+0394 et ``audit_pip_install_cells.py`` un U+2713 venu d'un apercu de cellule.
Le garde ne rendait pas un verdict, il mourait en ``UnicodeEncodeError``
(exit 1), et la lane lisait un defaut de contenu qui n'existait pas.

Le correctif tient en un point : ``run_argv`` passe ``_utf8_child_env()`` a
l'enfant. ``PYTHONIOENCODING`` est la seule variable qui traverse la frontiere
de processus -- meme patron que ``pick_idle_grain.py``, dont les temoins
vivent dans ``test_pick_child_encoding.py``.

Un detecteur se valide par ses faux negatifs. La page cp1252 est FORCEE dans
l'environnement que l'enfant herite : le controle negatif (E2) et le temoin
bout en bout (E3) mordent donc sur toute plateforme, y compris la CI Linux ou
l'encodage par defaut est deja UTF-8. E4 est le portail qui rougit si
``env=`` disparait du site d'appel, ou si un enfant nouveau est lance sans lui.

Les seuls caracteres non ASCII de ce fichier sont les donnees de test.
"""

from __future__ import annotations

import ast
import os
import subprocess
import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import fast_lane  # noqa: E402

FAST_LANE_SOURCE = CI_DIR / "fast_lane.py"

# La ligne de resume que rend reellement ``exercise_leak_delta.py`` : son
# glyphe (U+0394) n'existe pas dans la page cp1252.
DELTA_LINE = "print('\\u0394high=+0')"


def _force_cp1252(monkeypatch) -> None:
    """Page locale cp1252 dans l'environnement que l'enfant herite.

    ``PYTHONUTF8=0`` annule un siege qui aurait active le mode UTF-8 de Python.
    """
    monkeypatch.setenv("PYTHONIOENCODING", "cp1252")
    monkeypatch.setenv("PYTHONUTF8", "0")


def test_child_env_forces_utf8_without_touching_the_parent(monkeypatch):
    """E1 -- la variable est posee, le reste survit, le parent n'est pas modifie."""
    _force_cp1252(monkeypatch)

    env = fast_lane._utf8_child_env()

    assert env["PYTHONIOENCODING"] == "utf-8"
    # Ne pas repartir d'un environnement vide : un enfant Python prive de PATH
    # ou de SYSTEMROOT ne demarre pas sous Windows.
    missing = [key for key in os.environ if key not in env]
    assert not missing, f"variables perdues : {missing[:5]}"
    assert os.environ["PYTHONIOENCODING"] == "cp1252"


def test_negative_control_cp1252_kills_an_unprotected_child(monkeypatch):
    """E2 -- controle negatif : SANS l'environnement UTF-8, l'enfant meurt bien.

    Si celui-ci passait, E3 ne prouverait rien.
    """
    _force_cp1252(monkeypatch)

    out = subprocess.run([sys.executable, "-c", DELTA_LINE],
                         capture_output=True, env=dict(os.environ), timeout=60)

    assert out.returncode != 0, "le controle negatif n'a pas plante"
    assert b"UnicodeEncodeError" in out.stderr


def test_run_argv_rend_its_verdict_under_cp1252(monkeypatch):
    """E3 -- bout en bout : l'enfant ecrit son glyphe, le parent lit un verdict."""
    _force_cp1252(monkeypatch)

    rc, log = fast_lane.run_argv([sys.executable, "-c", DELTA_LINE], {})

    assert rc == 0, log
    assert "Δhigh=+0" in log


def _subprocess_runs(tree: ast.AST):
    """Tous les appels ``subprocess.run(...)`` d'un arbre."""
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call)
                and isinstance(node.func, ast.Attribute)
                and node.func.attr == "run"
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "subprocess"):
            yield node


def _literal_head(sequence: ast.expr) -> str | None:
    """Premier mot d'une liste ecrite en dur, sinon None."""
    if isinstance(sequence, (ast.List, ast.Tuple)) and sequence.elts:
        first = sequence.elts[0]
        if isinstance(first, ast.Constant) and isinstance(first.value, str):
            return first.value
    return None


def _head_token(call: ast.Call, scope: ast.AST) -> str | None:
    """Premier mot de la commande lancee, ou None s'il ne se lit pas.

    La commande est parfois rangee dans une variable locale (``cmd``) : on
    cherche alors son affectation d'origine dans la portee de l'appel.
    """
    if not call.args:
        return None
    head = _literal_head(call.args[0])
    if head is not None:
        return head
    if isinstance(call.args[0], ast.Name):
        wanted = call.args[0].id
        for node in ast.walk(scope):
            if not isinstance(node, ast.Assign):
                continue
            if not any(isinstance(t, ast.Name) and t.id == wanted
                       for t in node.targets):
                continue
            head = _literal_head(node.value)
            if head is not None:
                return head
    return None


def _carries_utf8_env(call: ast.Call) -> bool:
    """L'appel passe-t-il ``env=_utf8_child_env()`` ?"""
    return any(keyword.arg == "env"
               and isinstance(keyword.value, ast.Call)
               and isinstance(keyword.value.func, ast.Name)
               and keyword.value.func.id == "_utf8_child_env"
               for keyword in call.keywords)


def test_every_child_of_the_module_carries_the_utf8_env():
    """E4 -- portail : un enfant ni ``git`` ni ``gh`` n'est lance sans ``env=``.

    Tout garde du registre passe par ``run_argv``. Une commande dont le premier
    mot ne se lit pas est traitee comme un enfant Python (fail-closed) : un
    portail qui exempterait l'illisible ne garderait rien.
    """
    tree = ast.parse(FAST_LANE_SOURCE.read_text(encoding="utf-8"))
    owner: dict[int, ast.AST] = {}
    for function in ast.walk(tree):
        if isinstance(function, ast.FunctionDef):
            for node in ast.walk(function):
                owner.setdefault(id(node), function)

    guarded: list[str] = []
    for call in _subprocess_runs(tree):
        scope = owner.get(id(call), tree)
        name = getattr(scope, "name", "<module>")
        if _head_token(call, scope) in ("git", "gh"):
            continue
        assert _carries_utf8_env(call), (
            f"{name} lance un enfant sans env=_utf8_child_env() : son stdout "
            "sera encode dans la page locale et le parent lira un exit 1 a la "
            "place d'un verdict"
        )
        guarded.append(name)

    assert "run_argv" in guarded, (
        "run_argv ne lance plus d'enfant : le portail ne garde plus rien"
    )
