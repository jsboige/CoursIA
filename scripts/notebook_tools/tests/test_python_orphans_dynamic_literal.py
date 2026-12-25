"""Témoins de lecture des imports dynamiques littéraux."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from dependances.python_orphans_imports import _imports_de_sources


def test_import_dynamique_litteral():
    source = '__import__("argumentation_lib._modal_kb_identifier_normalizer", fromlist=["__name__"])'
    imports = _imports_de_sources([source])
    assert any(i.module == "argumentation_lib._modal_kb_identifier_normalizer" for i in imports)


def test_import_dynamique_non_litteral_ignore():
    source = '__import__(nom); texte = "paquet.fictif"; objet.__import__("paquet.autre")'
    assert _imports_de_sources([source]) == []


def test_import_relatif_explicite_ignore():
    source = '__import__("cible", level=1); __import__("cible", None, None, (), 1)'
    assert _imports_de_sources([source]) == []
