"""Témoin du backtracking catastrophique de la classe de décoration (#32186).

La classe `_DECOR` des motifs de marqueurs de claim portait un quantificateur
imbriqué `{1,6}` × `*` : le découpage d'une suite de caractères de décoration
était AMBIGU, donc le moteur explorait un nombre exponentiel de façons avant
d'abandonner. Une règle Markdown (`-----`) suffisait à faire exploser le
backtracking -- des minutes pour UN commentaire (#30186, commentaire 4).

Ce module fixe deux choses :

1. le **témoin de non-régression** : un corps qui contient une longue règle de
   tirets doit se parser en quelques millisecondes (avant : minutes) ;
2. l'**équivalence de langage** : l'ancien et le nouveau motif reconnaissent
   EXACTEMENT les mêmes chaînes. Le correctif change le coût, pas la sémantique.
"""

from __future__ import annotations

import re
import sys
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import check_lane_claim as clc  # noqa: E402
import claim_scope as cs  # noqa: E402

# L'ancien motif, conservé ici comme témoin de comparaison.
_ANCIEN_DECOR = r"(?:[#>*+\-→➡➜»•–—]{1,6}[ \t]*)*"

_ANCIEN_MARKER = re.compile(
    r"(?m)^[ \t]*" + _ANCIEN_DECOR + r"(?:\*\*|__)?[ \t]*\[\s*(CLAIMED-AMEND|CLAIMED|RELEASED|CANCELLED|ABANDONED|DONE|OVERRIDE|DELIVERED)\s*\]",
    re.IGNORECASE,
)

_ANCIEN_OFF_MARKER = re.compile(
    r"(?im)^[ \t]*" + _ANCIEN_DECOR + r"(?:\*\*|__)?[ \t]*paths?\s*:\s*([^\n]+?)\s*$"
)

_ANCIEN_PATHS = re.compile(
    r"(?im)^[ \t]*" + _ANCIEN_DECOR + r"(?:\*\*|__)?[ \t]*"
    r"\[(?:CLAIMED-AMEND|CLAIMED|RELEASED|DELIVERED|OVERRIDE)\s*\][^\n]*(?<![`\"'\w])paths\s*:\s*([^\n]+?)\s*$"
)

_LIGNES = [
    "---",
    "-------",
    "------------",
    "- [CLAIMED] lane myia-po-2025:CoursIA-2 -- paths: a/**, b/**",
    "-> [CLAIMED] lane myia-po-2025:CoursIA-2",
    "→→ [DELIVERED] lane myia-po-2025:CoursIA-2",
    "**[CLAIMED]** lane myia-po-2025:CoursIA-2",
    "  - [RELEASED] lane myia-po-2025:CoursIA-2",
    "# [OVERRIDE] lane myia-po-2025:CoursIA-2",
    "• [DONE] lane myia-po-2025:CoursIA-2",
    "paths: a/**, b/**",
    "  Paths : x/**",
    "[CLAIMED] lane x",
    "texte ordinaire sans marqueur",
    "→ [CLAIMED-AMEND] lane x -- paths: c/**",
    "-- [CLAIMED] lane x",
    "----- [RELEASED] lane x",
    "* [CLAIMED] lane x",
    "+ [CLAIMED] lane x",
    "» [DELIVERED] lane x",
]
# Les lignes de comparaison s'arretent a **12 tirets** : au-dela, l'ANCIEN
# motif ne finit pas (le decoupage d'une suite de N caracteres de decoration
# en groupes de 1 a 6 est exponentiel -- c'est exactement le defaut qu'on
# corrige). Le temoin de non-regression, lui, joue sur 60 tirets avec le
# motif NEUF.


def _signature(compilable, texte: str) -> list[tuple]:
    return [(m.start(), m.end(), m.groups()) for m in compilable.finditer(texte)]


def test_le_langage_de_la_decoration_est_inchange() -> None:
    """L'ancien et le nouveau motif reconnaissent les MEMES chaines."""
    for ligne in _LIGNES:
        assert _signature(clc._MARKER_RE, ligne) == _signature(_ANCIEN_MARKER, ligne), ligne
        assert _signature(clc._OFF_MARKER_SCOPE_RE, ligne) == _signature(
            _ANCIEN_OFF_MARKER, ligne
        ), ligne
        assert _signature(clc._PATHS_CLAUSE_RE, ligne) == _signature(_ANCIEN_PATHS, ligne), ligne


def test_la_copie_jumelle_est_identique() -> None:
    """`claim_scope.py` (jumeau de la grammaire) porte la meme classe."""
    assert cs._DECOR == clc._DECOR


def test_une_regle_de_tirets_ne_provoque_pas_de_backtracking() -> None:
    """Le témoin : 60 tirets se parsent en quelques millisecondes."""
    corps = (
        "[ACTION] lane myia-po-2025:CoursIA-2 — job de census\n\n"
        + "-" * 60 + "\n\n"
        + "[CLAIMED] lane myia-po-2025:CoursIA-2 -- paths: a/**\n"
    )
    commentaire = {
        "body": corps,
        "author": {"login": "myia-po-2025"},
        "createdAt": "2026-12-14T00:00:00Z",
        "url": "https://example.invalid/c/1",
    }
    debut = time.perf_counter()
    evenements = clc._parse_claim_events(commentaire)
    duree = time.perf_counter() - debut
    assert duree < 2.0, f"backtracking : {duree:.3f} s pour un seul commentaire"
    assert [e["marker"] for e in evenements] == ["CLAIMED"]


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-q"]))
