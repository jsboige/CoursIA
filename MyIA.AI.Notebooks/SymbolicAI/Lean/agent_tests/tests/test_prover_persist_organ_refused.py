"""#1453 (passe 27) : un refus d'admission de l'organe n'est PAS un module qui compile.

Le chemin de persistance de ``verify_sorry_replacement`` -- celui que la
VerifyExecutor appelle avec ``persist_on_success=True`` (workflow.py) -- ecrit
la substitution sur le VRAI fichier, puis rebuild le module reel pour
confirmer, et restaure l'original si la confirmation echoue.

Avant ce correctif, un REFUS de l'organe (``lean_exec`` en ``rc == -2``,
AUCUN build tourne) laissait ``raw_output`` vide : les trois tests du
contrat de persistance (``real_has_error`` / ``implicit_sorry`` /
``sorry_dropped``) passaient tous, la substitution etait donc persistee
comme verifiee, et l'appelant posait ``proof_found = True`` sur une
substitution jamais compilee. Le re-verify finale traitait deja ce cas
comme un refus (``_ReverifyUnknown("organ_refused")``, provers.py) : le
chemin de persistance rendait la decision opposee.

Les deux tests sont hermetiques : lac factice dans ``tmp_path``, verificateur
substitute (aucun ``lake``, aucun reseau, aucun LLM).
"""

from __future__ import annotations

import sys
import types
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from prover.lean_utils import verify_sorry_replacement  # noqa: E402


ORIGINAL = "theorem t : True := by\n  sorry\n"
CLEAN_BUILD = {"success": True, "errors": "", "raw_output": "",
               "level_1_build": True}
REFUSED_BUILD = {"success": False, "errors": "lean_exec refused build",
                 "raw_output": "", "organ_refused": True,
                 "organ_refused_reason": "error: admission refusee"}


class _Verificateur:
    """Verificateur substitute : la premiere compilation est la sonde, la
    seconde est la reconstruction du module reel."""

    def __init__(self, second_result):
        self.second_result = second_result
        self.calls = 0

    def verify_project_file(self, *args, **kwargs):
        self.calls += 1
        if self.calls == 1:
            return dict(CLEAN_BUILD)
        return dict(self.second_result)

    def check_axioms(self, *args, **kwargs):
        return {"success": True, "has_sorry": False, "axioms": []}

    def invalidate(self, *args, **kwargs):
        return None


def _cible(tmp_path):
    """Un lac factice et un fichier cible qui porte un sorry."""
    lac = tmp_path / "lac"
    lac.mkdir()
    (lac / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    cible = lac / "Test.lean"
    cible.write_text(ORIGINAL, encoding="utf-8")
    return cible


def _installe_verificateur(monkeypatch, second_result):
    """Remplace ``prover.verifier`` par un module qui rend notre stub."""
    faux = types.ModuleType("prover.verifier")
    verificateur = _Verificateur(second_result)
    faux.get_verifier = lambda *args, **kwargs: verificateur
    monkeypatch.setitem(sys.modules, "prover.verifier", faux)
    return verificateur


def test_un_refus_de_l_organe_ne_persiste_pas_la_substitution(tmp_path, monkeypatch):
    """Le refus doit restaurer l'original, comme le re-verify finale."""
    cible = _cible(tmp_path)
    verificateur = _installe_verificateur(monkeypatch, REFUSED_BUILD)

    resultat = verify_sorry_replacement(
        filepath=str(cible),
        sorry_line=2,
        replacement="trivial",
        persist_on_success=True,
    )

    assert resultat["success"] is False, (
        "un refus d'admission n'est pas un module qui compile : la substitution "
        "ne peut pas etre declaree verifiee")
    assert resultat["error_type"] == "persist_organ_refused"
    assert resultat.get("persisted") is not True
    assert resultat.get("real_build_ok") is False
    assert "sorry" in cible.read_text(encoding="utf-8"), (
        "l'original doit etre restaure : la substitution n'a pas ete compilee")
    assert verificateur.calls == 2, (
        "la sonde puis la reconstruction du module reel : deux compilations")


def test_un_build_propre_persiste_la_substitution(tmp_path, monkeypatch):
    """Temoin : le chemin normal persiste bien (le test ci-dessus ne passe
    pas par vacuite)."""
    cible = _cible(tmp_path)
    _installe_verificateur(monkeypatch, CLEAN_BUILD)

    resultat = verify_sorry_replacement(
        filepath=str(cible),
        sorry_line=2,
        replacement="trivial",
        persist_on_success=True,
    )

    assert resultat["success"] is True
    assert resultat.get("persisted") is True
    assert resultat.get("real_build_ok") is True
    assert "sorry" not in cible.read_text(encoding="utf-8")
