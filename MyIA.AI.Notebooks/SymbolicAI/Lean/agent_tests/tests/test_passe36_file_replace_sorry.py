"""Passe 36 (#1453) rejouée hors ligne : ``file_replace_sorry`` auteure une preuve.

Trace fondatrice (``multi_custom_Panel_L88_local``, 2026-12-27) : le TacticAgent
prouve le dernier ``sorry`` de ``Panel.lean`` (L88) par ``file_replace_sorry``.
Le compteur d'éditions structurelles vérifiées ne bougeait pas -- il ne
comptait que ``file_replace_lines`` et ``file_insert_lines`` -- donc la porte
FX-13 n'était jamais posée, et FX-6 a lu la chute 1 -> 0 comme une mutation
d'énoncé : fichier complet restauré, session ``no_progress``. Le run avait
aussi poursuivi quatre tours Tactic après la compilation à zéro ``sorry``.

Les entrées sont gelées : le ``Panel.lean`` d'avant la passe (90 lignes) et
les 19 lignes de preuve que la passe a livrées, tous deux contrôlés par leur
empreinte. Trois couches, hermétiques dès qu'elles peuvent l'être :

* l'organe -- compteur FX-12 et verrou « zéro sorry » sur le vrai
  ``TacticTools``, seule la compilation étant simulée ;
* les portes -- le bloc de fin de session rejoué porte par porte, dans
  l'ordre de ``provers.run_session``, sur le fichier réellement édité ;
* le parcours -- ``MultiAgentSorryProver.prove_sorry`` de bout en bout et
  les nœuds de vérification du flot, dont celui qui arrête le run (couche
  LLM requise : ignorés sur un runner sans pile, #21331).

Les contrôles négatifs sont de deux sortes : un énoncé affaibli reste refusé
à chaque couche, et le jumeau à compteur remis à zéro redonne le verdict
d'avant le correctif.
"""

from __future__ import annotations

import asyncio
import hashlib
import importlib.util
import json
import sys
import types
from pathlib import Path
from types import SimpleNamespace
from typing import List, Optional, Sequence

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from prover.decomposition_regression import (  # noqa: E402
    is_decomposition_regression, is_same_count_zero_verified,
    is_worsened_unproven)
from prover.lean_utils import count_real_sorries  # noqa: E402
from prover.prover_gates import (  # noqa: E402
    _guard_baseline_sorry_count, _stmt_mutation_guard, zero_sorry_reached)
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402
from prover.verdicts import derive_result_kind  # noqa: E402

# Les portes de fin de session vivent dans un module stdlib seul, chargé aussi
# par chemin : les composer n'exige pas la pile LLM.
_P4_SPEC = importlib.util.spec_from_file_location(
    "prover_p4_passe36", ROOT / "prover" / "p4_final_verify.py")
_p4 = importlib.util.module_from_spec(_P4_SPEC)
_P4_SPEC.loader.exec_module(_p4)

SORRY_LINE = 88
TARGET_NAME = "panel_partial_coop_tendsto"
QUALIFIED_NAME = "RepeatedGames." + TARGET_NAME

# Blob de ``GameTheory/Dynamics/dynamics_lean/RepeatedGames/Panel.lean`` avant
# la passe 36 (90 lignes, 3840 octets) : le terrain P3 et son unique ``sorry``.
PANEL_ORIGINAL = """import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import RepeatedGames.Stage
import RepeatedGames.Discounting

/-!
  Jeux répétés — Terrains du panel prover (tranche 2, #1453)
  ==========================================================

  Trois terrains Lean pour le programme panel prover, sur le vocabulaire
  existant de la série (`PrisonersDilemma`, `coopValue`, seuil critique).
  Énoncés validés par ai-01 au préalable (arbitrage 2026-11-05T00:31:43Z).

  Chaque terrain est posé avec un `sorry` ancré `[LEAN-ANCHOR-DECLARED]` :
  l'énoncé est complet, le `sorry` ne remplace que la preuve. P1 et P2 sont
  désormais prouvés ; seul P3 garde son ancre.

  Les routes de preuve de référence ne figurent pas dans ce fichier. Il est
  lu par le prover : y écrire une route reviendrait à lui fournir la
  réponse. Elles vivent dans le fil de la PR #24730 (commentaire
  c.6648328912), qui sert de vérité terrain au ledger du programme prover.

  Classes mesurées : P1 (facile), P2 (moyen), P3 (difficile) — le gradient
  est décrit dans les docstrings ci-dessous.
-/

open RepeatedGames.PDAction Filter
open scoped BigOperators

namespace RepeatedGames

/-! ## Le PD canonique de Gibbons -/

/-- Le dilemme du prisonnier canonique de Gibbons (2020) : T = 5, R = 3,
P = 1, S = 0. Les quatre contraintes de `PrisonersDilemma` sont prouvées
par `norm_num`. -/
noncomputable def panelPD : PrisonersDilemma :=
  ⟨5, 3, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Terrain P1 — seuil du PD canonique

Le seuil critique de coopération du PD canonique vaut exactement 1/2 :
au-delà de δ = 1/2, la trajectoire coopérative du grim trigger domine la
déviation unique. -/

/-- Terrain P1 (classe P1, facile) : le seuil critique de coopération du PD
canonique de Gibbons vaut 1/2. Une preuve de référence existe ; elle est
consignée dans le fil de la PR #24730 (c.6648328912) et n'est pas écrite
ici, ce fichier étant lu par le prover. -/
theorem panel_pd_threshold_half :
    (panelPD.T - panelPD.R) / (panelPD.T - panelPD.P) = 1 / 2 := by
  norm_num [panelPD]

/-! ## Terrain P2 — statique comparative de la punition

Durcir la punition (baisser P) abaisse le seuil critique : la coopération
devient soutenable pour un δ plus faible. -/

/-- Terrain P2 (classe P2, moyen) : une punition plus dure abaisse le seuil
critique de coopération — `(T - R) / (T - P₂) ≤ (T - R) / (T - P₁)` quand
`P₂ ≤ P₁`. Une preuve de référence existe ; elle est consignée dans le fil
de la PR #24730 (c.6648328912) et n'est pas écrite ici, ce fichier étant lu
par le prover. -/
theorem panel_harsher_punishment_lowers_threshold
    (T R P₁ P₂ : ℝ) (hTR : R < T) (hP : P₂ ≤ P₁) (hTP : P₁ < T) :
    (T - R) / (T - P₂) ≤ (T - R) / (T - P₁) := by
  have hpos1 : 0 < T - P₁ := by linarith
  have hpos2 : 0 < T - P₂ := by linarith
  field_simp [hpos1, hpos2]
  nlinarith [hP, hTR]

/-! ## Terrain P3 — convergence horizon fini vers la perpétuité

Le paiement actualisé de la trajectoire coopérative à horizon fini n
converge vers `coopValue R δ` quand n → ∞ : la pièce analytique qui relie
l'horizon fini du panel au flux infini. -/

/-- Terrain P3 (classe P3, difficile) : le paiement de la trajectoire
coopérative à horizon fini converge vers la perpétuité `coopValue R δ`.
Une preuve de référence existe ; elle est consignée dans le fil de la PR
#24730 (c.6648328912) et n'est pas écrite ici, ce fichier étant lu par le
prover. -/
theorem panel_partial_coop_tendsto
    (R δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, δ ^ k * R) atTop
      (nhds (coopValue R δ)) := by
  sorry  -- [LEAN-ANCHOR-DECLARED]

end RepeatedGames
"""
PANEL_SHA256 = "35ddf77474b5838e5468ad757c508bdf6311e7c7e3d8aa30f615548c1c473dc8"

# Les 19 lignes que la passe 36 a livrées à la place de la ligne 88 (branche
# ``feature/1453-pass36-panel-tendsto``, PR #35160). Axiomes mesurés sur cette
# preuve le 2026-12-27 : ``propext``, ``Quot.sound``, ``Classical.choice``.
PASS36_PROOF = """  have hne : δ ≠ 1 := ne_of_lt h1
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, δ ^ k * R
      = coopValue R δ - R * δ ^ n / (1 - δ) := by
    intro n
    unfold coopValue
    rw [← Finset.sum_mul, geom_sum_eq hne]
    field_simp
    ring
  have hfun : (fun n => ∑ k ∈ Finset.range n, δ ^ k * R)
      = fun n => coopValue R δ - R * δ ^ n / (1 - δ) := funext hsum
  rw [hfun]
  have hpow : Tendsto (fun n : ℕ => δ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hterm : Tendsto (fun n : ℕ => R * δ ^ n / (1 - δ)) atTop (nhds 0) := by
    have h := (hpow.const_mul R).div_const (1 - δ)
    simpa using h
  have hsub := tendsto_const_nhds (x := coopValue R δ) |>.sub hterm
  simpa using hsub
"""
PROOF_SHA256 = "22b8654540cfec34a9b7349e07f61c6ef6903df4269b66cea6081235db221e02"
MEASURED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]

# Un énoncé affaibli par une édition de plage de deux lignes : le garde
# structurel de ``file_replace_lines`` ne refuse qu'à partir de quatre.
_VACUOUS_STATEMENT = "    True := by"

# Dans le graphe multi-agent, le TacticAgent n'a qu'une arête sortante : le
# nœud de vérification. Le rejouage complet fait donc passer chaque tour
# Tactic par ce nœud, borné au nombre de tours qu'a durés la passe 36 (un,
# puis quatre de plus).
_MAX_TACTIC_TURNS = 5

DEMO = {"name": "Panel_L88_passe36", "line": SORRY_LINE,
        "theorem_name": TARGET_NAME}

_CLEAN_BUILD = {"success": True, "raw_output": ""}
_BROKEN_BUILD = {
    "success": False,
    "raw_output": "./Panel.lean:89:14: error: unknown identifier 'hn'",
}
_IMPLICIT_SORRY_BUILD = {
    "success": True,
    "raw_output": "./Panel.lean:88:10: warning: declaration uses 'sorry'",
}


class _Recorder:
    """Trace minimale : les événements sont gardés en mémoire, rien n'est écrit.

    ``log`` reçoit soit trois positionnels (``agent, role, content`` -- les
    verdicts de ``provers.py`` et de ``p4_final_verify.py``), soit les trois
    mots-clés homonymes (``tools.py``).
    """

    def __init__(self) -> None:
        self.events: list = []

    def log(self, *args, **kwargs) -> None:
        if args:
            self.events.append(tuple(args))
        else:
            self.events.append((kwargs.get("agent"), kwargs.get("role"),
                                kwargs.get("content")))

    def start_session_span(self, *args) -> None:
        return None

    def end_session_span(self, *args) -> None:
        return None

    def save(self, *args) -> None:
        return None

    def messages(self, agent: str) -> List[str]:
        return [event[2] for event in self.events if event[0] == agent]

    def roles(self, agent: str) -> List[str]:
        return [event[1] for event in self.events if event[0] == agent]


class _FakeVerifier:
    """Compilateur simulé : chaque verdict sort d'une file, aucun ``lake`` lancé.

    La file épuisée rend un build propre. ``invalidate`` est la méthode de
    classe que le bloc de fin de session appelle sur le vérificateur.
    """

    def __init__(self, outcomes: Sequence[dict]) -> None:
        self._outcomes = [dict(outcome) for outcome in outcomes]
        self.calls: list = []

    def verify_project_file(self, relative_path: str,
                            force: bool = False) -> dict:
        self.calls.append((relative_path, force))
        if self._outcomes:
            return self._outcomes.pop(0)
        return dict(_CLEAN_BUILD)

    @classmethod
    def invalidate(cls, filepath: str) -> None:
        return None


def _install_verifier(monkeypatch, outcomes: Sequence[dict] = ()
                      ) -> _FakeVerifier:
    """``prover.verifier`` remplacé par un module qui ne rend que le faux vérificateur.

    Même couture que ``tests/test_prover_guards.py`` : le contrôle de
    compilation importe ``get_verifier`` à l'appel, donc le module posé dans
    ``sys.modules`` suffit, et la pile LLM que le vrai module traîne n'est
    jamais chargée.
    """
    verifier = _FakeVerifier(outcomes)
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = lambda *args, **kwargs: verifier
    # L'autre nom que ``run_session`` importe à l'appel : la classe du
    # vérificateur, lue pour sa durée totale de build.
    stub._load_lean_verifier_class = lambda: SimpleNamespace(
        _total_build_seconds=0)
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)
    return verifier


def _scene(tmp_path, monkeypatch, outcomes: Sequence[dict] = (),
           trace: Optional[_Recorder] = None):
    """Un ``Panel.lean`` d'avant la passe 36 et un ``TacticTools`` réel dessus."""
    lake = tmp_path / "RepeatedGames"
    lake.mkdir()
    target = lake / "Panel.lean"
    target.write_bytes(PANEL_ORIGINAL.encode("utf-8"))
    state = ProofState(theorem_statement="t")
    context = SorryContext(filepath=str(target), sorry_line=SORRY_LINE,
                           indentation=2, indent_str="  ",
                           full_file=PANEL_ORIGINAL)
    tools = TacticTools(state, str(target), context, "", trace)
    # Ce que ``run_session`` fait après avoir construit les outils.
    tools._original_sorry_count = count_real_sorries(PANEL_ORIGINAL)
    return target, state, tools, _install_verifier(monkeypatch, outcomes)


def _text(target: Path) -> str:
    """Contenu du fichier, fins de ligne ramenées à LF (Windows écrit en CRLF)."""
    return target.read_bytes().decode("utf-8").replace("\r\n", "\n")


def _delivered() -> str:
    """Le fichier que la passe 36 livre : la ligne 88 remplacée par la preuve."""
    lines = PANEL_ORIGINAL.split("\n")
    lines[SORRY_LINE - 1:SORRY_LINE] = PASS36_PROOF.rstrip("\n").split("\n")
    return "\n".join(lines)


def _strict_probe(asked: List[str]):
    """Sonde d'axiomes qui ne résout QUE la cible ; tout autre nom est inconnu."""

    def probe(decl_name: str) -> dict:
        asked.append(decl_name)
        if decl_name != QUALIFIED_NAME:
            return {"raw_output": f"Panel.lean:1:0: error: unknown constant "
                                  f"'{decl_name}'",
                    "axioms": [], "forbidden": [], "has_sorry": False}
        listed = ", ".join(MEASURED_AXIOMS)
        return {"raw_output": f"'{decl_name}' depends on axioms: [{listed}]",
                "axioms": list(MEASURED_AXIOMS), "forbidden": [],
                "has_sorry": False}

    return probe


def _arm_axiom_probe(monkeypatch, asked: List[str]) -> None:
    monkeypatch.setattr(_p4, "_native_axiom_probe",
                        lambda filepath, timeout=300: _strict_probe(asked))


def _session_verdict(tools, state, target: Path, trace: _Recorder,
                     demo: dict = DEMO) -> dict:
    """Le bloc de fin de session multi-agent, porte par porte.

    Rejoue ``MultiAgentSorryProver.run_session`` de ``verified_tactic_count``
    à T2 (``provers.py``, après la compilation finale) sur le fichier tel
    qu'il est sur le disque, la compilation finale étant supposée verte : le
    flot n'a revendifié aucune preuve, et ``state.tactic_history`` dit ce qui
    a été soumis comme tactic. Les portes sont celles du harnais, jamais des
    copies ; ce qui est recopié ici est leur ordre. Le parcours complet
    (``test_parcours_*``) reste la preuve du câblage là où la pile LLM est
    installée ; ce rejouage sert là où elle manque.
    """
    original_sorry_count = count_real_sorries(PANEL_ORIGINAL)
    final_sorry = count_real_sorries(_text(target))
    final_build_ok, proof_found = True, False
    verified_tactic_count = sum(
        1 for attempt in state.tactic_history if attempt.success)
    result = {
        "success": False,
        "proof": None,
        "structural_progress": False,
        "decomposition_regression": is_decomposition_regression(
            final_sorry, original_sorry_count, verified_tactic_count),
        "structural_edits": getattr(tools, "_structural_edits_verified", 0),
    }
    guard_baseline = _guard_baseline_sorry_count(demo, original_sorry_count)
    decision = _p4._structural_proof_verdict(
        tools, str(target), PANEL_ORIGINAL, SORRY_LINE, demo, final_sorry,
        original_sorry_count, final_build_ok, proof_found,
        verified_tactic_count, trace=trace)
    result["structural_proof"] = decision.get("status") == "PROVED"
    result["structural_proof_decision"] = decision
    mutated = _stmt_mutation_guard(
        final_sorry, guard_baseline, final_build_ok, proof_found,
        verified_tactic_count) and not result["structural_proof"]
    if mutated:
        trace.log("guard-fx6", "verdict",
                  f"STMT_MUTATION_FALSE_SUCCESS: sorry {guard_baseline} -> "
                  f"{final_sorry} with 0 verified tactic "
                  f"(proof_found={proof_found}).")
        target.write_text(PANEL_ORIGINAL, encoding="utf-8")
        final_sorry = original_sorry_count
        result["flag"] = "STMT_MUTATION_FALSE_SUCCESS"
    result["success"] = (
        (proof_found
         or (final_sorry < original_sorry_count and verified_tactic_count > 0)
         or result["structural_progress"]
         or result["structural_proof"])
        and final_build_ok
        and not is_worsened_unproven(final_sorry, original_sorry_count,
                                     proof_found))
    result["integrity_verdict"] = "NOT_EVALUATED"
    if result["success"]:
        integrity = _p4._verdict_integrity_gate(
            str(target), PANEL_ORIGINAL, trace=trace)
        result["integrity_verdict"] = integrity.get("status")
        if integrity.get("status") != "PROVED":
            result["success"] = False
            if integrity.get("restore"):
                target.write_text(PANEL_ORIGINAL, encoding="utf-8")
                final_sorry = original_sorry_count
    result["final_sorry"] = final_sorry
    return result


# --- entrées gelées -------------------------------------------------------


def test_les_entrees_sont_celles_de_la_passe_36():
    assert hashlib.sha256(PANEL_ORIGINAL.encode("utf-8")).hexdigest() == PANEL_SHA256
    assert hashlib.sha256(PASS36_PROOF.encode("utf-8")).hexdigest() == PROOF_SHA256
    assert len(PANEL_ORIGINAL.split("\n")) == 91  # 90 lignes et la fin de fichier
    assert PANEL_ORIGINAL.split("\n")[SORRY_LINE - 1].strip().startswith("sorry")
    assert count_real_sorries(PANEL_ORIGINAL) == 1
    assert count_real_sorries(_delivered()) == 0
    assert len(PASS36_PROOF.rstrip("\n").split("\n")) == 19


# --- l'organe : compteur FX-12 et verrou « zéro sorry » -------------------


def test_file_replace_sorry_compte_une_baisse_et_verrouille_zero(
        tmp_path, monkeypatch):
    trace = _Recorder()
    target, state, tools, verifier = _scene(tmp_path, monkeypatch, trace=trace)

    out = json.loads(tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF))

    assert "error" not in out
    assert out["build_check"] == "passed"
    assert out["new_sorry_count"] == 0
    assert _text(target) == _delivered()
    # Un contrôle de compilation réel, forcé (jamais un verdict en cache).
    assert verifier.calls == [("RepeatedGames/Panel.lean", True)]
    # La preuve a été écrite sans tactic soumis : elle compte comme édition
    # structurelle vérifiée, sinon la porte FX-13 n'est jamais posée.
    assert tools._structural_edits_verified == 1
    assert tools._zero_sorry_reached is True
    assert state.zero_sorry_reached is True
    assert trace.roles("TacticTools").count("zero_sorry_reached") == 1


def test_chaque_baisse_verifiee_compte_comme_auteur_candidat(
        tmp_path, monkeypatch):
    target, _state, tools, _verifier = _scene(tmp_path, monkeypatch)

    tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF)            # 1 -> 0
    # Le sorry revient par une édition de plage, qui compte sans condition.
    reopened = json.loads(tools.file_replace_lines(
        SORRY_LINE, SORRY_LINE + 18, "  sorry"))
    assert "error" not in reopened
    assert tools._structural_edits_verified == 2

    again = json.loads(tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF))

    # 1 -> 0 une seconde fois : la baisse compte à nouveau. Le compteur dit
    # qu'une baisse a un auteur ; c'est la porte FX-13 qui juge la preuve.
    assert again["build_check"] == "passed"
    assert _text(target) == _delivered()
    assert tools._structural_edits_verified == 3


def test_un_build_propre_sans_baisse_ne_compte_pas(tmp_path, monkeypatch):
    target, _state, tools, _verifier = _scene(tmp_path, monkeypatch)
    # Le remplacement garde un sorry : le build passe, le compte ne baisse pas.
    keeps_a_sorry = "  have hne : δ ≠ 1 := ne_of_lt h1\n  sorry"

    out = json.loads(tools.file_replace_sorry(SORRY_LINE, keeps_a_sorry))

    assert "error" not in out
    assert out["build_check"] == "passed"
    assert out["new_sorry_count"] == 1
    assert count_real_sorries(_text(target)) == 1
    assert tools._structural_edits_verified == 0
    assert tools._zero_sorry_reached is False


def test_un_build_rompu_ne_compte_pas_et_remet_le_fichier(
        tmp_path, monkeypatch):
    trace = _Recorder()
    target, state, tools, _verifier = _scene(
        tmp_path, monkeypatch, [_BROKEN_BUILD], trace=trace)
    # Un remplacement qui garde un sorry : l'échec n'est pas un progrès perdu.
    keeps_a_sorry = "  have hne : δ ≠ 1 := ne_of_lt h1\n  sorry"

    out = json.loads(tools.file_replace_sorry(SORRY_LINE, keeps_a_sorry))

    assert out["error"]
    assert out["reverted"] is True
    assert _text(target) == PANEL_ORIGINAL
    assert tools._structural_edits_verified == 0
    assert tools._zero_sorry_reached is False
    assert state.zero_sorry_reached is False
    assert trace.roles("TacticTools").count("zero_sorry_reached") == 0


def test_sans_controle_de_compilation_rien_n_est_compte(tmp_path, monkeypatch):
    trace = _Recorder()
    _target, state, tools, verifier = _scene(tmp_path, monkeypatch, trace=trace)

    out = json.loads(tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF,
                                              build_check=False))

    assert out["build_check"] == "skipped"
    assert verifier.calls == []
    assert tools._structural_edits_verified == 0
    assert tools._zero_sorry_reached is False
    assert state.zero_sorry_reached is False
    assert trace.roles("TacticTools").count("zero_sorry_reached") == 0


def test_un_sorry_implicite_dans_le_build_n_est_pas_zero(tmp_path, monkeypatch):
    trace = _Recorder()
    target, state, tools, _verifier = _scene(
        tmp_path, monkeypatch, [_IMPLICIT_SORRY_BUILD], trace=trace)

    out = json.loads(tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF))

    # Le texte ne porte plus le mot, le build signale encore un sorry : le
    # compte retenu est celui du build.
    assert "error" not in out
    assert count_real_sorries(_text(target)) == 0
    assert tools._min_compile_sorry_count == 1
    assert tools._structural_edits_verified == 0
    assert tools._zero_sorry_reached is False
    assert state.zero_sorry_reached is False


def test_une_compilation_a_zero_pose_aussi_le_verrou(tmp_path, monkeypatch):
    trace = _Recorder()
    _target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    # Édité sans contrôle de build : rien n'est encore verrouillé.
    tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF, build_check=False)
    assert tools._zero_sorry_reached is False

    report = json.loads(tools.compile())

    # Le second site de compilation (``compile``) compte comme le premier.
    assert report["sorry_count"] == 0
    assert tools._zero_sorry_reached is True
    assert state.zero_sorry_reached is True
    assert trace.roles("TacticTools").count("zero_sorry_reached") == 1


def test_une_compilation_rompue_ne_pose_pas_le_verrou(tmp_path, monkeypatch):
    trace = _Recorder()
    _target, state, tools, _verifier = _scene(
        tmp_path, monkeypatch, [_BROKEN_BUILD], trace=trace)
    tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF, build_check=False)

    report = json.loads(tools.compile())

    assert report["level_1_build"] is False
    assert tools._zero_sorry_reached is False
    assert state.zero_sorry_reached is False
    assert trace.roles("TacticTools").count("zero_sorry_reached") == 0


def test_le_verrou_zero_sorry_est_pris_une_fois_et_jamais_leve(
        tmp_path, monkeypatch):
    trace = _Recorder()
    _target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)

    for _ in range(2):
        tools._record_sorry_count(1)
    assert tools._zero_sorry_reached is False
    assert state.zero_sorry_reached is False

    tools._record_sorry_count(0)
    tools._record_sorry_count(0)
    # Une remontée ne le lève pas : le fichier complet a existé, et la fin de
    # session commite ``_best_content``, qui le porte.
    tools._record_sorry_count(1)

    assert tools._zero_sorry_reached is True
    assert state.zero_sorry_reached is True
    roles = trace.roles("TacticTools")
    assert roles.count("zero_sorry_reached") == 1
    message = trace.messages("TacticTools")[roles.index("zero_sorry_reached")]
    assert "a build returned 0 sorry (session started with 1)" in message


def test_une_session_sans_sorry_ne_pose_pas_le_verrou(tmp_path, monkeypatch):
    trace = _Recorder()
    _target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    tools._original_sorry_count = 0

    tools._record_sorry_count(0)

    assert tools._zero_sorry_reached is False
    assert state.zero_sorry_reached is False


def test_zero_sorry_reached_lit_le_verrou_ou_son_miroir():
    latched = SimpleNamespace(_zero_sorry_reached=True)
    mirrored = SimpleNamespace(zero_sorry_reached=True)
    bare = SimpleNamespace()

    assert zero_sorry_reached(latched, None) is True
    assert zero_sorry_reached(None, mirrored) is True
    assert zero_sorry_reached(latched, bare) is True
    assert zero_sorry_reached(bare, mirrored) is True
    assert zero_sorry_reached(None, None) is False
    assert zero_sorry_reached(bare, bare) is False


# --- les portes : fin de session rejouée ----------------------------------


def test_les_portes_valident_la_passe_36(tmp_path, monkeypatch):
    trace = _Recorder()
    target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    asked: List[str] = []
    _arm_axiom_probe(monkeypatch, asked)

    assert "error" not in json.loads(
        tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF))
    verdict = _session_verdict(tools, state, target, trace)

    assert verdict["structural_edits"] == 1
    decision = verdict["structural_proof_decision"]
    assert decision["status"] == "PROVED"
    assert sorted(decision["axioms"]) == sorted(MEASURED_AXIOMS)
    assert asked == [QUALIFIED_NAME]
    assert verdict["success"] is True
    assert verdict["integrity_verdict"] == "PROVED"
    assert "flag" not in verdict
    assert derive_result_kind(verdict, verdict["final_sorry"], 1) == "sorry_decreased"
    # Le fichier prouvé reste sur le disque.
    assert _text(target) == _delivered()
    fx13 = trace.messages("guard-fx13")
    assert len(fx13) == 1
    assert fx13[0].startswith(
        "STRUCTURAL_PROOF_PROVED: sorry 1 -> 0 with 0 verified tactic "
        "through 1 build-verified structural edit(s)")
    assert trace.messages("guard-fx6") == []
    assert trace.messages("guard-verdict")[0].startswith("VERDICT_INTEGRITY_PROVED")


def test_sans_le_compteur_les_portes_refusent_la_passe_36(tmp_path, monkeypatch):
    # L'état du harnais avant le correctif : la chute 1 -> 0 passe pour une
    # mutation d'énoncé. C'est le défaut que le compteur ferme.
    trace = _Recorder()
    target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    asked: List[str] = []
    _arm_axiom_probe(monkeypatch, asked)
    tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF)
    tools._structural_edits_verified = 0

    verdict = _session_verdict(tools, state, target, trace)

    assert verdict["structural_proof_decision"] == {
        "status": "NOT_EVALUATED", "reason": None}
    assert asked == []
    assert trace.messages("guard-fx13") == []
    assert verdict["success"] is False
    assert verdict["flag"] == "STMT_MUTATION_FALSE_SUCCESS"
    assert len(trace.messages("guard-fx6")) == 1
    assert _text(target) == PANEL_ORIGINAL
    assert derive_result_kind(verdict, verdict["final_sorry"], 1) == "no_progress"


def test_un_enonce_modifie_reste_refuse(tmp_path, monkeypatch):
    # Contrôle négatif : même édité, même compilé, même compté, un énoncé
    # affaibli n'obtient rien. Les deux lignes de l'énoncé deviennent
    # ``True``, que ``trivial`` prouve.
    trace = _Recorder()
    target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    asked: List[str] = []
    _arm_axiom_probe(monkeypatch, asked)

    weakened = json.loads(tools.file_replace_lines(
        86, 87, _VACUOUS_STATEMENT))
    assert "error" not in weakened
    # Deux lignes deviennent une : le sorry est remonté d'un cran.
    proven = json.loads(tools.file_replace_sorry(SORRY_LINE - 1, "  trivial"))
    assert proven["build_check"] == "passed"
    assert count_real_sorries(_text(target)) == 0

    verdict = _session_verdict(tools, state, target, trace)

    # Le compteur est là (deux éditions vérifiées) : la porte FX-13 est posée,
    # et c'est elle qui refuse -- l'énoncé n'est plus celui d'entrée.
    assert verdict["structural_edits"] == 2
    decision = verdict["structural_proof_decision"]
    assert decision["status"] == "REFUSED"
    assert decision["reason"] == "statement_or_prefix_drifted"
    assert decision["statement_drifted"] is True
    assert asked == []
    assert "STRUCTURAL_PROOF_REFUSED" in trace.messages("guard-fx13")[0]
    assert verdict["success"] is False
    assert verdict["flag"] == "STMT_MUTATION_FALSE_SUCCESS"
    assert verdict["integrity_verdict"] == "NOT_EVALUATED"
    assert _text(target) == PANEL_ORIGINAL
    assert derive_result_kind(verdict, verdict["final_sorry"], 1) == "no_progress"


# --- le parcours : nœuds de vérification et session complète ---------------
# Cette couche importe ``prover.workflow`` / ``prover.provers`` dans le corps
# du test : sans la pile LLM, ``conftest.py`` classe le test en ignoré.


def _stack_module(name: str):
    """Importe un sous-module par son nom, jamais par attribut du paquet.

    ``test_provider_gate_18709.py`` pose un simulacre de la pile pendant sa
    propre collecte ; son retrait vide ``sys.modules`` mais laisse les
    attributs accrochés au paquet ``prover``. ``from prover import workflow``
    lit alors, sur un runner sans pile, le module bâti sur ce simulacre
    (``RuntimeError`` à la construction) au lieu d'échouer sur l'import
    (``ModuleNotFoundError``, que ``conftest.py`` classe en ignoré). Passer
    par ``sys.modules`` rend l'import honnête dans toute la suite.
    """
    return importlib.import_module(name)


class _Context:
    """Le contexte minimal que les nœuds de vérification sollicitent."""

    def __init__(self) -> None:
        self.sent: list = []
        self.yielded = 0

    async def send_message(self, message) -> None:
        self.sent.append(message)

    async def yield_output(self, message) -> None:
        self.yielded += 1


def _verify_node(workflow, tools, state, trace):
    return workflow.VerifyExecutor(
        SorryContext(filepath=str(tools._filepath), sorry_line=SORRY_LINE),
        "", trace=trace, kb=SimpleNamespace(), tactic_tools=tools, state=state)


def test_le_noeud_de_verification_rend_la_main_a_zero_sorry(tmp_path, monkeypatch):
    workflow = _stack_module("prover.workflow")

    trace = _Recorder()
    _target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF)
    node = _verify_node(workflow, tools, state, trace)
    message = workflow.ProofMessage(content="", sorry_count=0, tactic=None)
    context = _Context()

    asyncio.run(node.handle(message, context))

    # La preuve a été écrite en place : il n'y a pas de tactic à vérifier. Sans
    # le verrou, ce nœud répond « No tactic submitted » et renvoie le message
    # au TacticAgent (contrôle : le test d'après).
    assert context.yielded == 1
    assert context.sent == []
    assert message.error is None
    assert trace.roles("VerifyExecutor") == ["zero_sorry_yield"]


def test_le_noeud_de_verification_lit_le_miroir_du_verrou(tmp_path, monkeypatch):
    workflow = _stack_module("prover.workflow")

    trace = _Recorder()
    # Un nœud construit sans outils de tactic : le miroir sur l'état partagé.
    state = ProofState(theorem_statement="t")
    state.zero_sorry_reached = True
    node = workflow.VerifyExecutor(
        SorryContext(filepath="Panel.lean", sorry_line=SORRY_LINE), "",
        trace=trace, kb=SimpleNamespace(), tactic_tools=None, state=state)
    context = _Context()

    asyncio.run(node.handle(
        workflow.ProofMessage(content="", tactic=None), context))

    assert context.yielded == 1
    assert context.sent == []
    assert trace.roles("VerifyExecutor") == ["zero_sorry_yield"]


def test_sans_verrou_le_noeud_de_verification_route_normalement(tmp_path, monkeypatch):
    workflow = _stack_module("prover.workflow")

    trace = _Recorder()
    _target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    node = _verify_node(workflow, tools, state, trace)
    message = workflow.ProofMessage(content="", sorry_count=1, tactic=None)
    context = _Context()

    asyncio.run(node.handle(message, context))

    assert context.yielded == 0
    assert context.sent == [message]
    assert message.error == "No tactic submitted"
    assert message.next_agent == "tactic"
    assert trace.messages("VerifyExecutor") == []


def test_le_verrou_ne_couvre_pas_un_flot_qui_revendique_une_preuve(
        tmp_path, monkeypatch):
    workflow = _stack_module("prover.workflow")

    trace = _Recorder()
    _target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    tools._record_sorry_count(0)
    node = _verify_node(workflow, tools, state, trace)
    message = workflow.ProofMessage(content="", tactic=None, proof_found=True)
    context = _Context()

    asyncio.run(node.handle(message, context))

    # Un flot qui revendique sa preuve suit son verdict propre (T3, #29828).
    assert context.yielded == 0
    assert message.error == "No tactic submitted"
    assert trace.messages("VerifyExecutor") == []


def test_le_noeud_de_diagnostic_rend_la_main_sans_interroger_l_agent(
        tmp_path, monkeypatch):
    workflow = _stack_module("prover.workflow")

    trace = _Recorder()
    _target, state, tools, _verifier = _scene(tmp_path, monkeypatch, trace=trace)
    tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF)

    class Diagnosis:
        def __init__(self) -> None:
            self.calls = 0

        async def handle(self, message, context) -> None:
            self.calls += 1

    diagnosis = Diagnosis()
    node = workflow.DiagnosisExecutor(
        diagnosis, _verify_node(workflow, tools, state, trace), state=state)
    context = _Context()

    asyncio.run(node.handle(
        workflow.ProofMessage(content="", sorry_count=0, tactic=None), context))

    assert diagnosis.calls == 0
    assert node._fallback_active is False
    assert context.yielded == 1
    assert context.sent == []
    assert trace.roles("DiagnosisExecutor") == ["zero_sorry_yield"]


def _offline_prover(monkeypatch, trace: _Recorder, edits):
    """Le parcours multi-agent hors ligne : agents et compilation simulés, pas les portes.

    ``edits`` reçoit les outils de tactic réels : c'est le rôle du tour
    Tactic. ``provers.py`` garde ses propres portes -- FX-13, intégrité, T2
    -- ; seuls la sonde d'axiomes et le vérificateur sont simulés.
    """
    p4_final_verify = _stack_module("prover.p4_final_verify")
    provers = _stack_module("prover.provers")
    workflow = _stack_module("prover.workflow")

    # ``_scene`` a déjà posé le module-simulacre : ``provers.py`` importe le
    # vérificateur à l'appel, c'est donc lui qui répond.
    verifier = sys.modules["prover.verifier"]
    calls: List[str] = []
    asked: List[str] = []

    class OfflineTactics(TacticTools):
        """Le vrai ``TacticTools`` ; seule la compilation finale est simulée."""

        def compile(self, *args, **kwargs):
            calls.append("compile")
            return json.dumps({
                "overall": True, "level_1_build": True, "errors": [],
                "sorry_count": count_real_sorries(_text(Path(self._filepath))),
            })

    class Builder:
        """Le flot réduit à sa boucle, bornée comme l'a été la passe 36.

        Un tour Tactic (``edits`` sur les outils réels), puis le message du
        tour passe au vrai nœud de vérification : dans le graphe, c'est lui
        qui rend la main ou renvoie le message vers un autre tour. Le moteur
        qui porte la boucle (``agent_framework``) n'est pas exécuté ici.
        """

        def __init__(self, *args, **kwargs) -> None:
            self._tools = kwargs["tactic_tools"]
            self._verify = workflow.VerifyExecutor(
                args[4], args[5], trace=args[6], kb=SimpleNamespace(),
                tactic_tools=self._tools, state=kwargs.get("state"))

        def build(self):
            return self

        async def run(self, initial):
            message = workflow.ProofMessage(
                content="", max_iterations=initial.max_iterations)
            for _ in range(_MAX_TACTIC_TURNS):
                calls.append("workflow")      # un tour Tactic
                edits(self._tools)
                routing = _Context()
                await self._verify.handle(message, routing)
                if routing.yielded:
                    break                    # plus rien à prouver : rendu
            return SimpleNamespace(output=SimpleNamespace(proof_found=False))

    monkeypatch.setattr(provers, "enable_prover_otel", lambda *a: "disabled")
    for name in ("_refuse_honest_sorry", "_refuse_intractable",
                 "_refuse_in_statement_sorry", "_refuse_def_body_sorry",
                 "_refuse_true_placeholder_goal"):
        monkeypatch.setattr(provers, name, lambda *a, **k: None)
    monkeypatch.setattr(provers, "extract_sorry_block", lambda *a: {})
    monkeypatch.setattr(provers, "ProofKnowledgeBase", lambda: SimpleNamespace(
        search_similar=lambda *a, **k: []))
    monkeypatch.setattr(provers, "TacticTools", OfflineTactics)
    for name in ("SearchTools", "CriticTools", "CoordinatorTools"):
        monkeypatch.setattr(provers, name, lambda *a, **k: object())
    for name in ("create_search_agent", "create_tactic_agent",
                 "create_critic_agent", "create_coordinator_agent"):
        monkeypatch.setattr(provers, name, lambda *a, **k: object())
    monkeypatch.setattr(provers, "ProofWorkflowBuilder", Builder)
    monkeypatch.setattr(verifier, "get_verifier", lambda *a, **k: _FakeVerifier(()))
    monkeypatch.setattr(p4_final_verify, "_native_axiom_probe",
                        lambda filepath, timeout=300: _strict_probe(asked))
    return provers.MultiAgentSorryProver(trace), calls, asked


def _prove(the_prover, target: Path) -> dict:
    demo = dict(DEMO, file=str(target), goal="Tendsto (fun n => R) atTop (nhds R)")
    return asyncio.run(the_prover.prove_sorry(demo, max_iterations=1,
                                               workflow_timeout_s=5))


def test_parcours_la_passe_36_rejouee_reussit(tmp_path, monkeypatch):
    trace = _Recorder()
    target, _state, _tools, _verifier = _scene(tmp_path, monkeypatch)

    def edits(tools):
        if count_real_sorries(_text(target)) == 0:
            return          # plus aucun sorry : ce tour n'a rien à éditer
        out = json.loads(tools.file_replace_sorry(SORRY_LINE, PASS36_PROOF))
        assert "error" not in out

    the_prover, calls, asked = _offline_prover(monkeypatch, trace, edits)

    result = _prove(the_prover, target)

    # Avant le correctif : success=False, flag STMT_MUTATION_FALSE_SUCCESS.
    assert result["success"] is True
    assert "flag" not in result
    assert result["sorry_evolution"] == "1 -> 0"
    assert result["structural_proof"] is True
    assert result["structural_edits"] == 1
    assert result["structural_proof_decision"]["status"] == "PROVED"
    assert result["integrity_verdict"] == "PROVED"
    assert result["axiom_verdict"] == "NOT_EVALUATED"
    # Un seul tour Tactic : le nœud de vérification a rendu la main dès la
    # compilation à zéro. Avant le correctif : un tour, puis quatre de plus.
    assert calls == ["workflow", "compile"]
    assert asked == [QUALIFIED_NAME]
    assert derive_result_kind(result, 0, 1) == "sorry_decreased"
    assert _text(target) == _delivered()
    assert len(trace.messages("guard-fx13")) == 1
    assert trace.messages("guard-fx6") == []


def test_parcours_un_enonce_modifie_reste_refuse(tmp_path, monkeypatch):
    trace = _Recorder()
    target, _state, _tools, _verifier = _scene(tmp_path, monkeypatch)

    def edits(tools):
        tools.file_replace_lines(86, 87, _VACUOUS_STATEMENT)
        tools.file_replace_sorry(SORRY_LINE - 1, "  trivial")

    the_prover, calls, asked = _offline_prover(monkeypatch, trace, edits)

    result = _prove(the_prover, target)

    assert result["success"] is False
    assert result["flag"] == "STMT_MUTATION_FALSE_SUCCESS"
    assert result["sorry_evolution"] == "1 -> 1"
    assert result["structural_proof"] is False
    assert result["structural_proof_decision"]["reason"] == "statement_or_prefix_drifted"
    assert asked == []
    assert calls == ["workflow", "compile"]
    assert derive_result_kind(result, 1, 1) == "no_progress"
    assert _text(target) == PANEL_ORIGINAL
    assert len(trace.messages("guard-fx6")) == 1
