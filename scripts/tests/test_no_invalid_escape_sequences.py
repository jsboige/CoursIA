"""Garde : aucune sequence d'echappement invalide dans le Python suivi du depot.

Un litteral non brut comme ``"\\d"`` ecrit ``\\d`` sans le doubler produit
``SyntaxWarning: invalid escape sequence`` depuis Python 3.12
(``DeprecationWarning`` en 3.11), et la documentation du langage annonce
qu'il deviendra une ``SyntaxError``. Le defaut est silencieux tant que le
module n'est pas recompile : trois organes du depot masquaient deja ces
avertissements comme des « verrues preexistantes ». Ce test les rend
visibles a la PR qui les introduit.

Le balayage compile chaque fichier ``*.py`` suivi par git a partir de ses
octets (le BOM UTF-8 est donc gere comme a l'import), sans l'executer.
Correctif attendu : prefixe ``r`` sur la chaine (docstring comprise) quand
elle ne contient aucun echappement voulu, sinon doubler la barre oblique.
"""
from __future__ import annotations

import shutil
import subprocess
import warnings
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]

_ESCAPE_MARKERS = ("invalid escape sequence", "invalid octal escape sequence")


def invalid_escape_warnings(source: bytes, filename: str) -> list[tuple[int, str]]:
    """Return ``(line, message)`` for every invalid-escape warning of ``source``.

    The source is compiled, never executed. Warnings are recorded whatever
    their category (DeprecationWarning on 3.11, SyntaxWarning on 3.12+) and
    kept when their message names an invalid escape.
    """
    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        compile(source, filename, "exec", dont_inherit=True)
    return [
        (int(w.lineno or 0), str(w.message))
        for w in caught
        if any(marker in str(w.message) for marker in _ESCAPE_MARKERS)
    ]


def _tracked_python_files() -> list[str]:
    if shutil.which("git") is None:
        pytest.skip("git absent : liste des fichiers suivis indisponible")
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "ls-files", "-z", "--", "*.py"],
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        pytest.skip("git ls-files a echoue : pas un checkout git")
    return [p for p in proc.stdout.decode("utf-8").split("\0") if p]


# --- temoins : le detecteur sait rougir, et ne rougit pas a tort -----------


def test_detects_invalid_escape_in_plain_string():
    source = b"pattern = '\\d+'\n"
    hits = invalid_escape_warnings(source, "temoin_positif.py")
    assert hits and hits[0][0] == 1


def test_detects_invalid_escape_in_docstring():
    source = b'def f():\n    """exige `\\s+lane`"""\n'
    assert invalid_escape_warnings(source, "temoin_docstring.py")


def test_raw_string_and_doubled_backslash_are_clean():
    source = b"a = r'\\d+'\nb = '\\\\d+'\nc = 'ligne\\n'\n"
    assert invalid_escape_warnings(source, "temoin_negatif.py") == []


def test_utf8_bom_is_not_a_defect():
    source = b"\xef\xbb\xbfx = 1\n"
    assert invalid_escape_warnings(source, "temoin_bom.py") == []


# --- le balayage du depot ----------------------------------------------------


def test_no_tracked_python_file_has_invalid_escape():
    files = _tracked_python_files()
    assert files, "aucun fichier *.py suivi : le balayage ne mesure rien"
    defects: list[str] = []
    for rel in files:
        path = REPO_ROOT / rel
        if not path.is_file():
            continue
        data = path.read_bytes()
        if b"\\" not in data:
            # Pas de barre oblique, pas d'echappement : compilation inutile.
            continue
        try:
            hits = invalid_escape_warnings(data, rel)
        except SyntaxError:
            # Un fichier qui ne compile pas releve d'un autre garde.
            continue
        defects.extend(f"{rel}:{line}: {msg}" for line, msg in hits)
    assert not defects, (
        "sequence(s) d'echappement invalide(s) -- prefixe r ou barre doublee :\n"
        + "\n".join(defects)
    )
