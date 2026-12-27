"""Garde : ``ProofState.add_lemma`` ne prefixe pas un nom de lemme deja qualifie.

Classe de defaut relevee sur la PR #29450 (``lean09_sk``) puis retrouvee ici, a
l'identique : ``add_lemma`` concatenait ``namespace`` et ``name`` sans regarder
si ``name`` etait deja qualifie. L'outil ``add_discovered_lemma``
(``prover/tools.py``) expose ce chemin au modele, qui l'appelle avec un nom Lean
complet (``"Nat.add_zero"``, ``"Eq.refl"``) et la FAMILLE du lemme comme
troisieme argument (``"Nat"``, ``"Logic"``) : la concatenation enregistrait
``"Nat.Nat.add_zero"``, nom qui n'existe pas dans Lean, que le modele recopie
ensuite dans son but.

La garde mesure les deux cotes du contrat : un nom qualifie traverse inchange,
un nom nu recoit encore son prefixe. Non vacuous : contre la version d'avant,
les cas ``qualified`` et ``family`` echouent.

Stdlib-only -- importe ``ProofState`` par ``sys.path`` comme
``test_to_dict_aliasing.py``, donc tourne sans la pile LLM.

Run: ``python -m pytest tests/test_add_lemma_id.py -q``
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]  # agent_tests/
sys.path.insert(0, str(ROOT))

from prover.state import ProofState  # noqa: E402


def _fresh_state() -> ProofState:
    return ProofState(theorem_name="t", current_goal="g")


def test_qualified_name_kept_verbatim():
    """Le nom Lean complet n'est pas re-prefixe par sa famille."""
    ps = _fresh_state()
    assert ps.add_lemma("Nat.add_zero", "n + 0 = n", "Nat") == "Nat.add_zero"


def test_family_is_not_a_lean_namespace():
    """``Logic`` est une famille : ``Logic.Eq.refl`` n'existe pas dans Lean."""
    ps = _fresh_state()
    assert ps.add_lemma("Eq.refl", "a = a", "Logic") == "Eq.refl"


def test_bare_name_still_receives_namespace():
    """Le comportement d'origine reste acquis pour un nom nu."""
    ps = _fresh_state()
    assert ps.add_lemma("add_zero", "n + 0 = n", "Nat") == "Nat.add_zero"


def test_no_namespace_keeps_name():
    ps = _fresh_state()
    assert ps.add_lemma("add_zero", "n + 0 = n") == "add_zero"


def test_discovered_list_carries_the_true_name():
    """La liste persistee porte le nom vrai, une seule fois (dedup inchangee)."""
    ps = _fresh_state()
    ps.add_lemma("Nat.add_zero", "n + 0 = n", "Nat")
    ps.add_lemma("Nat.add_zero", "n + 0 = n", "Nat")
    assert ps.discovered_lemmas == ["Nat.add_zero: n + 0 = n (relevance: 0.5)"]
