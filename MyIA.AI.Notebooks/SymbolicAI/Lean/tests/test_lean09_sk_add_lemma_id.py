"""Garde : ``add_lemma`` ne prefixe pas un nom de lemme deja qualifie.

Bug-class (relevee le 03/12 sur #29450, cellules 14 et 24 du carnet
``Lean-09-SK-Multi-Agents-Lean-Python.ipynb``) : les agents et le carnet
enregistrent les lemmes par leur nom Lean complet (``"Nat.add_zero"``,
``"Eq.refl"``) en passant en troisieme argument la FAMILLE du lemme
(``"Nat"``, ``"Logic"``), pas un espace de noms. ``add_lemma`` concatenait
les deux, d'ou ``"Nat.Nat.add_zero"`` puis ``"Logic.Eq.refl"`` a l'ecran.

Ces deux noms n'existent pas dans Lean : un etudiant qui les recopie dans
un but obtient une erreur de nom inconnu, et rien dans la sortie ne dit
que le nom affiche est faux. La garde mesure les deux cotes du contrat :
un nom qualifie traverse inchange, un nom nu recoit son prefixe.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lean09_sk.plugins import ProofStateManagerPlugin  # noqa: E402
from lean09_sk.state import ProofState  # noqa: E402


def _state() -> ProofState:
    return ProofState(session_id="test", theorem_name="t",
                      theorem_statement="theorem t : True")


def test_qualified_name_kept_verbatim():
    """Le nom Lean complet n'est pas re-prefixe par sa famille."""
    st = _state()
    assert st.add_lemma("Nat.add_zero", "n + 0 = n", "Nat") == "Nat.add_zero"


def test_family_is_not_a_lean_namespace():
    """``Logic`` est une famille : ``Logic.Eq.refl`` n'existe pas dans Lean."""
    st = _state()
    assert st.add_lemma("Eq.refl", "a = a", "Logic") == "Eq.refl"


def test_bare_name_still_receives_namespace():
    """Le comportement d'origine reste acquis pour un nom nu."""
    st = _state()
    assert st.add_lemma("add_zero", "n + 0 = n", "Nat") == "Nat.add_zero"


def test_no_namespace_keeps_name():
    st = _state()
    assert st.add_lemma("add_zero", "n + 0 = n") == "add_zero"


def test_discovered_list_carries_the_true_name():
    """La liste partagee porte le nom vrai, une seule fois."""
    st = _state()
    st.add_lemma("Nat.add_zero", "n + 0 = n", "Nat")
    st.add_lemma("Nat.add_zero", "n + 0 = n", "Nat")
    assert st.discovered_lemmas == ["Nat.add_zero: n + 0 = n (relevance: 0.5)"]


def test_plugin_message_shows_the_true_name():
    """Le chemin reel du carnet : message du plugin, cellule 14."""
    plugin = ProofStateManagerPlugin(_state())
    message = plugin.add_discovered_lemma("Nat.add_zero", "n + 0 = n", "Nat", 0.9)
    assert message == "Lemme ajoute: Nat.add_zero (Nat.add_zero)"
