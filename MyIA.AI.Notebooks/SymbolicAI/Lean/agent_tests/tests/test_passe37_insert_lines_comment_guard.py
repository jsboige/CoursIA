"""Passe 37 (#1453) rejouée hors ligne : ``file_insert_lines`` dans une docstring.

Trace fondatrice (``multi_custom_Folk_L544_local``, 2026-12-28 ; arbitrage
d'ai-01, commentaire 8188827413 sur #1453). La console de la passe, dans
l'ordre : ``after_line 513`` (72 lignes), dehors, compilée, 11 erreurs,
retour arrière ; puis ``after_line 511`` (62 lignes), 573 (19), 592 (69),
661 (19), 680 (23). Ces cinq blocs sont tombés dans la docstring du théorème
visé, ``RepeatedGames/Folk.lean`` lignes 482 à 513. Chacun est revenu
« build passed » alors qu'aucune de leurs 192 lignes n'a été compilée, et
le compteur de ``sorry`` n'a rien vu : il ignore les commentaires, à raison.

Ce que le harnais fait désormais, et que ces tests fixent :

* **garde de commentaire** : ``file_insert_lines`` refuse une frontière
  d'insertion située dans un commentaire de bloc ou une docstring, sur le
  fichier cible comme sur un fichier chargé (ce chemin n'a aucun contrôle de
  build), et nomme la ligne libre la plus proche avant le commentaire ;
* **sonde d'environnement** : un build qui passe après une insertion ne
  compte comme succès que si les noms déclarés par l'insertion existent dans
  l'environnement (un ``#check`` par nom, en fin de fichier compilé) ;
* **mur d'horloge** : ``run_prover_bg.py --wall-seconds`` coupe le run de
  l'intérieur en laissant un instantané d'arrêt, la trace et un
  ``_result.json`` qui dit pourquoi. La passe 37, coupée de l'extérieur par
  ``timeout 1200``, n'avait laissé ni l'un ni l'autre.

Entrées gelées, contrôlées par leur empreinte : les lignes 476 à 556 du
``Folk.lean`` de ``main`` (``e53d3417b6``) et les 192 lignes que la passe 37
a ajoutées, lues sur son fichier d'arrêt. La scène replace les unes et les
autres à leurs numéros réels : le théorème visé est à la ligne 514, son
``sorry`` à la 544.

Aucun test n'appelle Lean. La compilation est simulée par ``_MiniCompiler``,
qui applique au texte compilé les deux règles du bug par ses propres moyens
(un videur de commentaires à lui, sans rien emprunter au harnais) : un
commentaire de bloc rend inerte ce qu'il contient, et un ``#check`` sur un
nom qu'aucune déclaration du fichier ne couvre rend une erreur sur SA ligne,
dans la forme mesurée sur Lean 4.33.0 (``LEAN_4_33_OUTPUT``). Ces tests
fixent la décision du harnais devant chacune des deux issues du compilateur ;
le rejeu réel sur le lac de Mathlib est celui d'ai-01 (commentaire 8188827413).
"""
from __future__ import annotations

import ast
import asyncio
import hashlib
import importlib.util
import json
import re
import sys
import textwrap
import time
import types
from pathlib import Path
from types import SimpleNamespace
from typing import List, Optional, Sequence, Tuple

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from prover.lean_utils import count_real_sorries  # noqa: E402
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402


# --- Entrées gelées --------------------------------------------------------------

FOLK_TAIL_FIRST_LINE = 476
FOLK_TAIL_SHA256 = "db8761c1653c003c8b09f139785c46a70f0f9a2a8e652267605ea958ec032911"
FOLK_TAIL = """\
  have h4d : (2 : ℝ) < 4 * d := by
    have hmul := mul_lt_mul_of_pos_left hd0 (show (0 : ℝ) < 4 by norm_num)
    norm_num at hmul
    exact hmul
  linarith

/-- Le théorème de Folk ACTUALISÉ (Fudenberg–Maskin 1986, simplifié pour 2x2),
    forme NORMALISÉE (#15655) :

      Pour tout paiement faisable strictement individuellement rationnel
      `u = (u_row, u_col)`, il existe δ* < 1 tel que pour tout δ ∈ [δ*, 1) le
      vecteur `u` est réalisé comme paiement MOYEN actualisé d'une trajectoire
      d'actions conjointes — chaque équation porte le facteur `1 - d` :
      `(1 - d) · Σ' dⁿ · payoff = u`.

    La normalisation n'est pas décorative : l'énoncé BRUT
    (`discountedPayoff … = u` sans facteur) est réfuté formellement par
    `folk_theorem_discounted_unnormalized_refuted` ci-dessus — sur le jeu
    témoin (T3, R2, P1, S0) et la cible faisable strictement IR (2, 2), la
    somme des deux séries est minorée par `2 / (1 - d) > 4` dès que `d > 1/2`,
    donc aucune trajectoire ne peut réaliser le couple brut près de 1. Le
    paiement MOYEN, lui, échappe à la réfutation : sa somme vaut
    `u_row + u_col`, dans la plage permise par la minoration.

    La conclusion reste une **équation réelle** (`(1 - d) * discountedPayoff …
    = u_row ∧ … = u_col`), pas un `True` : le `sorry` porte donc la dette
    authentique
    (existence de la trajectoire réalisant le vecteur cible — construction de
    Fudenberg–Maskin par alternance action-cible / phase de punition, avec la
    convexité du polytope des paiements faisables). Ne PAS fermer sur `True` :
    la conclusion étant alors triviale, le `sorry` produirait un « −1 » sans
    mathématique (leçon #10188). La couche plus profonde — résistance à la
    déviation unilatérale en un coup (sustainment comme SPNE) — est le mur
    Fudenberg–Maskin complet, hors périmètre de ce grain (cf
    `grim_trigger_sustains_iff` pour le cas particulier grim trigger, prouvé).

    STRETCH authentique : priorité BG FAIBLE (cf critères de clôture Issue
    #4880 1). -/
theorem folk_theorem_discounted (g : PrisonersDilemma) :
    ∀ (u_row u_col : ℝ),
      IndividuallyRational g u_row u_col →
      Feasible g u_row u_col →
      u_row > g.P ∧ u_col > g.P →  -- strict IR
      ∃ (δ_star : ℝ), δ_star < 1 ∧
        ∀ (d : ℝ), d ≥ δ_star → d < 1 →
          ∃ (a : ℕ → PDAction × PDAction),
            (1 - d) * discountedPayoff g d a = u_row ∧
            (1 - d) * discountedPayoff g d (fun n => ((a n).2, (a n).1)) = u_col := by
  -- Énoncé normalisé (2026-09-13, #15655) : facteur `1 - d` sur les DEUX
  -- équations — c'est le paiement MOYEN actualisé, la conclusion standard de
  -- Fudenberg–Maskin. L'ancienne conclusion non normalisée était FAUSSE :
  -- réfutée formellement par `folk_theorem_discounted_unnormalized_refuted`
  -- (témoin T3/R2/P1/S0, u = (2, 2) : chaque stage rapporte au total ≥ 2,
  -- donc la somme des deux séries ≥ 2 / (1 - d) > 4 = u_row + u_col dès que
  -- d > 1/2 — aucune trajectoire ne réalise le couple brut près de 1).
  --
  -- STRETCH (Fudenberg–Maskin 1986) : existence d'une trajectoire d'actions
  -- conjointes réalisant le vecteur de paiement cible (u_row, u_col) comme
  -- paiement moyen actualisé, pour tout δ assez proche de 1. Requiert la
  -- convexité du polytope des paiements faisables et un argument de point
  -- extrême ; preuve de plusieurs pages, pas une seule tactique.
  --
  -- Bord d'énoncé réparé (2026-08-15) : l'ancien quantificateur « ∀ d ≥ δ* »
  -- (sans borne d < 1) rendait le théorème FAUX — à d ≥ 1 les séries
  -- ∑' d^n · payoff divergent et `tsum` vaut 0 (valeur junk), si bien qu'aucun
  -- u ≠ 0 n'est réalisable (témoin : g = ⟨3, 2, 1, 0⟩, u = (2, 2), d = 2).
  -- La borne « d < 1 » répare sans renforcer : le prouveur choisit δ* ≥ 0,
  -- donc d ∈ [δ*, 1) ⊆ [0, 1) et les séries convergent absolument.
  sorry

/-- Cas limite δ = 0 : sans poids sur le futur, les valeurs actualisées se
    réduisent aux paiements de stage — le jeu répété collapse au jeu one-shot.
    C'est le cas frontière du théorème de Folk (le seul équilibre de Nash
    one-shot est (Défection, Défection) de paiement (P, P)) et il ancre la
    construction. Prouvé : formes closes de `coopValue` / `deviateValue` en
    δ = 0 (`coopValue R 0 = R / (1 − 0) = R`, `deviateValue T P 0 = T + 0 = T`). -/
theorem folk_theorem_boundary (g : PrisonersDilemma) :
    coopValue g.R 0 = g.R ∧ coopValue g.P 0 = g.P ∧ deviateValue g.T g.P 0 = g.T := by
  simp [coopValue, deviateValue]

end RepeatedGames
"""

# Les cinq insertions « closes » de la passe 37, bout à bout : ce que la
# console annonce (``lines_added`` 62, 19, 69, 19, 23) et ce que le fichier
# d'arrêt montre aux lignes 512 à 703. Chaque bloc commence et finit par une
# ligne vide.
PASS37_INSERTED_SHA256 = "5e713064c485c051b3de646ddb98a7ee6a994452d245090492c0c4a812079062"
PASS37_INSERTED = """\

private abbrev FolkWeights := ℝ × ℝ × ℝ × ℝ

private def folkDotRow (g : PrisonersDilemma) (p : FolkWeights) : ℝ :=
  p.1 * g.R + p.2.1 * g.S + p.2.2.1 * g.T + p.2.2.2 * g.P

private def folkDotCol (g : PrisonersDilemma) (p : FolkWeights) : ℝ :=
  p.1 * g.R + p.2.1 * g.T + p.2.2.1 * g.S + p.2.2.2 * g.P

private noncomputable def folkStepWeights (d : ℝ) (p : FolkWeights) : FolkWeights :=
  if p.1 ≥ 1 - d then
    ((p.1 - (1 - d)) / d, p.2.1 / d, p.2.2.1 / d, p.2.2.2 / d)
  else if p.2.1 ≥ 1 - d then
    (p.1 / d, (p.2.1 - (1 - d)) / d, p.2.2.1 / d, p.2.2.2 / d)
  else if p.2.2.1 ≥ 1 - d then
    (p.1 / d, p.2.1 / d, (p.2.2.1 - (1 - d)) / d, p.2.2.2 / d)
  else
    (p.1 / d, p.2.1 / d, p.2.2.1 / d, (p.2.2.2 - (1 - d)) / d)

private noncomputable def folkStepAction (d : ℝ) (p : FolkWeights) : PDAction × PDAction :=
  if p.1 ≥ 1 - d then (PDAction.cooperate, PDAction.cooperate)
  else if p.2.1 ≥ 1 - d then (PDAction.cooperate, PDAction.defect)
  else if p.2.2.1 ≥ 1 - d then (PDAction.defect, PDAction.cooperate)
  else (PDAction.defect, PDAction.defect)

private noncomputable def folkStates : (d : ℝ) → (p0 : FolkWeights) → ℕ → FolkWeights
  | _, p0, 0 => p0
  | d, p0, n + 1 => folkStepWeights d (folkStates d p0 n)

private lemma folkStepWeights_sum {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {p : FolkWeights} (hsum : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 1) :
    (folkStepWeights d p).1 + (folkStepWeights d p).2.1
      + (folkStepWeights d p).2.2.1 + (folkStepWeights d p).2.2.2 = 1 := by
  have hd : d ≠ 0 := by positivity
  by_cases hc1 : p.1 ≥ 1 - d
  · simp only [folkStepWeights, hc1, if_true]
    have e : ((p.1 - (1 - d)) / d + p.2.1 / d + p.2.2.1 / d + p.2.2.2 / d)
        = (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 - (1 - d)) / d := by ring
    rw [e, hsum]
    field_simp
    ring
  · by_cases hc2 : p.2.1 ≥ 1 - d
    · simp only [folkStepWeights, hc1, hc2, if_false, if_true]
      have e : (p.1 / d + (p.2.1 - (1 - d)) / d + p.2.2.1 / d + p.2.2.2 / d)
          = (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 - (1 - d)) / d := by ring
      rw [e, hsum]
      field_simp
      ring
    · by_cases hc3 : p.2.2.1 ≥ 1 - d
      · simp only [folkStepWeights, hc1, hc2, hc3, if_false, if_true]
        have e : (p.1 / d + p.2.1 / d + (p.2.2.1 - (1 - d)) / d + p.2.2.2 / d)
            = (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 - (1 - d)) / d := by ring
        rw [e, hsum]
        field_simp
        ring
      · simp only [folkStepWeights, hc1, hc2, hc3, if_false]
        have e : (p.1 / d + p.2.1 / d + p.2.2.1 / d + (p.2.2.2 - (1 - d)) / d)
            = (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 - (1 - d)) / d := by ring
        rw [e, hsum]
        field_simp
        ring


private lemma folkStepWeights_nonneg {d : ℝ} (hd0 : 0 ≤ d)
    {p : FolkWeights} (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2.1) (h3 : 0 ≤ p.2.2.1)
    (h4 : 0 ≤ p.2.2.2) :
    0 ≤ (folkStepWeights d p).1 ∧ 0 ≤ (folkStepWeights d p).2.1 ∧
      0 ≤ (folkStepWeights d p).2.2.1 ∧ 0 ≤ (folkStepWeights d p).2.2.2 := by
  have hd : 0 < d := lt_of_le_of_ne hd0 (by intro h; subst h; norm_num)
  by_cases hc1 : p.1 ≥ 1 - d
  · simp only [folkStepWeights, hc1, if_true]
    refine ⟨by positivity, by positivity, by positivity, by positivity⟩
  · by_cases hc2 : p.2.1 ≥ 1 - d
    · simp only [folkStepWeights, hc1, hc2, if_false, if_true]
      refine ⟨by positivity, by positivity, by positivity, by positivity⟩
    · by_cases hc3 : p.2.2.1 ≥ 1 - d
      · simp only [folkStepWeights, hc1, hc2, hc3, if_false, if_true]
        refine ⟨by positivity, by positivity, by positivity, by positivity⟩
      · simp only [folkStepWeights, hc1, hc2, hc3, if_false]
        refine ⟨by positivity, by positivity, by positivity, by positivity⟩


private lemma folkStep_pivot_row (g : PrisonersDilemma) {d : ℝ} (hd0 : 0 ≤ d)
    (hd34 : (3 / 4 : ℝ) ≤ d)
    {p : FolkWeights}
    (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2.1) (h3 : 0 ≤ p.2.2.1) (h4 : 0 ≤ p.2.2.2)
    (hsum : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 1) :
    (1 - d) * stagePayoff g (folkStepAction d p).1 (folkStepAction d p).2
      + d * folkDotRow g (folkStepWeights d p) = folkDotRow g p := by
  have hd : 0 < d := lt_of_le_of_ne hd0 (by intro h; subst h; norm_num)
  have hthr : 1 - d ≤ 1 / 4 := by linarith
  by_cases hc1 : p.1 ≥ 1 - d
  · simp only [folkStepAction, folkStepWeights, hc1, if_true]
    simp only [stagePayoff]
    unfold folkDotRow
    field_simp
    ring
  · by_cases hc2 : p.2.1 ≥ 1 - d
    · simp only [folkStepAction, folkStepWeights, hc1, hc2, if_false, if_true]
      simp only [stagePayoff]
      unfold folkDotRow
      field_simp
      ring
    · by_cases hc3 : p.2.2.1 ≥ 1 - d
      · simp only [folkStepAction, folkStepWeights, hc1, hc2, hc3, if_false, if_true]
        simp only [stagePayoff]
        unfold folkDotRow
        field_simp
        ring
      · have hdd : p.2.2.2 ≥ 1 - d := by linarith
        simp only [folkStepAction, folkStepWeights, hc1, hc2, hc3, if_false]
        simp only [stagePayoff]
        unfold folkDotRow
        field_simp
        ring

private lemma folkStep_pivot_col (g : PrisonersDilemma) {d : ℝ} (hd0 : 0 ≤ d)
    (hd34 : (3 / 4 : ℝ) ≤ d)
    {p : FolkWeights}
    (h1 : 0 ≤ p.1) (h2 : 0 ≤ p.2.1) (h3 : 0 ≤ p.2.2.1) (h4 : 0 ≤ p.2.2.2)
    (hsum : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 1) :
    (1 - d) * stagePayoff g (folkStepAction d p).2 (folkStepAction d p).1
      + d * folkDotCol g (folkStepWeights d p) = folkDotCol g p := by
  have hd : 0 < d := lt_of_le_of_ne hd0 (by intro h; subst h; norm_num)
  have hthr : 1 - d ≤ 1 / 4 := by linarith
  by_cases hc1 : p.1 ≥ 1 - d
  · simp only [folkStepAction, folkStepWeights, hc1, if_true]
    simp only [stagePayoff]
    unfold folkDotCol
    field_simp
    ring
  · by_cases hc2 : p.2.1 ≥ 1 - d
    · simp only [folkStepAction, folkStepWeights, hc1, hc2, if_false, if_true]
      simp only [stagePayoff]
      unfold folkDotCol
      field_simp
      ring
    · by_cases hc3 : p.2.2.1 ≥ 1 - d
      · simp only [folkStepAction, folkStepWeights, hc1, hc2, hc3, if_false, if_true]
        simp only [stagePayoff]
        unfold folkDotCol
        field_simp
        ring
      · have hdd : p.2.2.2 ≥ 1 - d := by linarith
        simp only [folkStepAction, folkStepWeights, hc1, hc2, hc3, if_false]
        simp only [stagePayoff]
        unfold folkDotCol
        field_simp
        ring


private lemma folkStates_invariants {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hd34 : (3 / 4 : ℝ) ≤ d) {p0 : FolkWeights}
    (h1 : 0 ≤ p0.1) (h2 : 0 ≤ p0.2.1) (h3 : 0 ≤ p0.2.2.1) (h4 : 0 ≤ p0.2.2.2)
    (hsum : p0.1 + p0.2.1 + p0.2.2.1 + p0.2.2.2 = 1)
    (n : ℕ) :
    0 ≤ (folkStates d p0 n).1 ∧ 0 ≤ (folkStates d p0 n).2.1 ∧
      0 ≤ (folkStates d p0 n).2.2.1 ∧ 0 ≤ (folkStates d p0 n).2.2.2 ∧
      (folkStates d p0 n).1 + (folkStates d p0 n).2.1
        + (folkStates d p0 n).2.2.1 + (folkStates d p0 n).2.2.2 = 1 := by
  induction n with
  | zero => exact ⟨h1, h2, h3, h4, hsum⟩
  | succ n ih =>
      obtain ⟨h1n, h2n, h3n, h4n, hsum_n⟩ := ih
      have hnn := folkStepWeights_nonneg hd0 h1n h2n h3n h4n
      have hsn := folkStepWeights_sum hd0 hd1 hsum_n
      show (folkStepWeights d (folkStates d p0 n)).1 = _ ∧ _ ∧ _ ∧ _ ∧ _
      exact ⟨hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2, hsn⟩


private lemma folkStates_succ (d : ℝ) (p0 : FolkWeights) (n : ℕ) :
    folkStates d p0 (n + 1) = folkStepWeights d (folkStates d p0 n) := rfl

private lemma folkPartial_row (g : PrisonersDilemma) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) (hd34 : (3 / 4 : ℝ) ≤ d) {p0 : FolkWeights}
    (h1 : 0 ≤ p0.1) (h2 : 0 ≤ p0.2.1) (h3 : 0 ≤ p0.2.2.1) (h4 : 0 ≤ p0.2.2.2)
    (hsum : p0.1 + p0.2.1 + p0.2.2.1 + p0.2.2.2 = 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 - d) * d ^ n *
        stagePayoff g (folkStepAction d (folkStates d p0 n)).1
          (folkStepAction d (folkStates d p0 n)).2)
      = folkDotRow g p0 - d ^ N * folkDotRow g (folkStates d p0 N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hN := folkStates_invariants hd0 hd1 hd34 h1 h2 h3 h4 hsum N
      have hpiv := folkStep_pivot_row g hd0 hd34 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 hN.2.2.2.2
      rw [Finset.sum_range_succ, ih]
      have hpow : d ^ (N + 1) = d ^ N * d := by ring
      rw [hpow, folkStates_succ]
      rw [← hpiv]
      ring

"""

PASS37_AFTER_LINES = (511, 573, 592, 661, 680)
PASS37_BLOCK_SIZES = (62, 19, 69, 19, 23)
PASS37_BLOCK_NAMES = (
    ("RepeatedGames.FolkWeights",
     "RepeatedGames.folkDotRow",
     "RepeatedGames.folkDotCol",
     "RepeatedGames.folkStepWeights",
     "RepeatedGames.folkStepAction",
     "RepeatedGames.folkStates",
     "RepeatedGames.folkStepWeights_sum"),
    ("RepeatedGames.folkStepWeights_nonneg",),
    ("RepeatedGames.folkStep_pivot_row", "RepeatedGames.folkStep_pivot_col"),
    ("RepeatedGames.folkStates_invariants",),
    ("RepeatedGames.folkStates_succ", "RepeatedGames.folkPartial_row"),
)

SORRY_LINE = 544

# Sortie de ``lean`` 4.33.0 (x86_64-w64-windows-gnu, siège myia-po-2026,
# 2026-12-29) sur un fichier sans Mathlib : ``#check`` d'un nom jamais déclaré
# (ligne 1), d'un nom d'espace inexistant (ligne 6) et d'un théorème écrit
# DANS une docstring (ligne 14). Verbatim, hors le préfixe de chemin du
# fichier, remplacé par ``./``.
LEAN_4_33_OUTPUT = "\n".join([
    "./probe2.lean:1:7: error(lean.unknownIdentifier): Unknown identifier `unknownThing`",
    "A.q : True",
    "./probe2.lean:6:7: error(lean.unknownIdentifier): Unknown identifier `A.missing`",
    "./probe2.lean:14:7: error(lean.unknownIdentifier): Unknown identifier `A.swallowed`",
]) + "\n"


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def folk_scene() -> str:
    """``Folk.lean`` réduit à ses lignes 476 à 556, à leurs numéros réels."""
    return "namespace RepeatedGames\n" + "\n" * (FOLK_TAIL_FIRST_LINE - 2) + FOLK_TAIL


def pass37_blocks() -> List[str]:
    """Les cinq contenus de la passe 37, tels que l'organe les a reçus."""
    lines = PASS37_INSERTED.split("\n")
    blocks: List[str] = []
    start = 0
    for size in PASS37_BLOCK_SIZES:
        blocks.append("\n".join(lines[start:start + size]))
        start += size
    return blocks


def _inserted(content: str, after_line: int, block: str) -> str:
    """Ce que l'organe écrit : le bloc, son dernier élément vide compris."""
    lines = content.split("\n")
    return "\n".join(lines[:after_line] + block.split("\n") + lines[after_line:])


def _text(target: Path) -> str:
    """Contenu du fichier, fins de ligne ramenées à LF (Windows écrit en CRLF)."""
    return target.read_bytes().decode("utf-8").replace("\r\n", "\n")


def test_les_entrees_sont_celles_de_la_passe_37() -> None:
    """Ni retouchées, ni tronquées : les deux textes sont ceux qui ont été mesurés."""
    assert _sha256(FOLK_TAIL) == FOLK_TAIL_SHA256
    assert _sha256(PASS37_INSERTED) == PASS37_INSERTED_SHA256
    assert FOLK_TAIL.count("\n") == 81
    assert PASS37_INSERTED.count("\n") == sum(PASS37_BLOCK_SIZES) == 192
    blocks = pass37_blocks()
    assert [len(block.split("\n")) for block in blocks] == list(PASS37_BLOCK_SIZES)
    flat = [part for block in blocks for part in block.split("\n")]
    assert flat == PASS37_INSERTED.split("\n")[:192]
    lines = folk_scene().split("\n")
    assert len(lines) == 557
    assert lines[480] == ""                                            # 481
    assert lines[481].startswith("/-- Le théorème de Folk ACTUALISÉ")   # 482
    assert lines[510] == ""                                            # 511
    assert lines[512] == "    #4880 1). -/"                            # 513
    assert lines[513].startswith("theorem folk_theorem_discounted (g")  # 514
    assert lines[543] == "  sorry"                                     # 544
    assert lines[555] == "end RepeatedGames"                           # 556
    assert count_real_sorries(folk_scene()) == 1
    assert count_real_sorries(PASS37_INSERTED) == 0
    # Le fichier d'arrêt : bloc 1 aux lignes 512 à 573, bloc 2 aux lignes 574 à 592.
    inserted = PASS37_INSERTED.split("\n")
    assert inserted[0] == "" and inserted[61] == "" and inserted[62] == "" and inserted[80] == ""
    assert any("FolkWeights" in line for line in inserted[1:4])


# --- Lectures adressées par ligne (``prover.lean_utils``) -------------------------


_SYNTHETIC = (
    "theorem a : True := by trivial\n"
    "/-- doc\n"
    "theorem not_a_theorem : Nat := 0\n"
    "theorem still_not : Nat := 0\n"
    "-/\n"
    "theorem b : True := by trivial\n"
    "/- block\n"
    "theorem neither : Nat := 0\n"
    "-/\n"
    "theorem c : True := trivial\n"
)
_SYNTHETIC_STARTS = [False, False, True, True, True, False, False, True, True, False, False]

_LINE_COMMENT_DECOY = (
    "theorem a : True := by trivial\n"
    "theorem b : True := by trivial -- /- n'ouvre rien\n"
    "theorem c : True := by trivial\n"
)

_SCOPES = (
    "namespace Outer\n"
    "namespace Inner\n"
    "theorem x : True := trivial\n"
    "section S\n"
    "theorem y : True := trivial\n"
    "end S\n"
    "end Inner\n"
    "namespace B :: C\n"
    "theorem u : True := trivial\n"
    "end C\n"
    "end B\n"
    "end Outer\n"
    "namespace D\n"
    "section\n"
    "theorem v : True := trivial\n"
    "end\n"
    "noncomputable section\n"
    "theorem w : True := trivial\n"
    "end\n"
    "namespace E\n"
    "namespace F\n"
    "theorem z : True := trivial\n"
    "end E F\n"
    "theorem t : True := trivial\n"
    "end D\n"
)

_BLOCK = (
    "/-- docstring du bloc -/\n"
    "theorem x : True := trivial\n"
    "namespace Sub\n"
    "theorem y.u : True := trivial\n"
    "end Sub\n"
    "structure S where\n"
    "  field : Nat\n"
    "instance : Nonempty Nat := ⟨0⟩\n"
    "instance named : Nonempty Bool := ⟨true⟩\n"
    "have h : True := trivial\n"
    "lemma last : True := trivial\n"
)


def test_la_frontiere_se_lit_apres_la_ligne() -> None:
    """L'indice ``k`` dit si la frontière APRÈS la ligne ``k`` est dans un commentaire."""
    from prover.lean_utils import code_lines, declaration_header, line_starts_in_comment

    assert line_starts_in_comment(_SYNTHETIC) == _SYNTHETIC_STARTS
    # Un ``/-`` dans un commentaire de ligne n'ouvre rien.
    assert line_starts_in_comment(_LINE_COMMENT_DECOY) == [False] * 4
    code = code_lines(_SYNTHETIC)
    assert len(code) == 11
    assert [not line.strip() for line in code[1:5]] == [True] * 4
    assert [not line.strip() for line in code[6:9]] == [True] * 3
    assert code[0] == "theorem a : True := by trivial"
    assert code[5] == "theorem b : True := by trivial"
    assert code[9] == "theorem c : True := trivial"
    # Une ligne de docstring qui commence par « theorem » n'est pas une déclaration.
    raw = _SYNTHETIC.split("\n")
    header = declaration_header(raw, 2)
    assert (header[1], header[2]) == ("theorem", "not_a_theorem")
    assert declaration_header(code, 2) is None


def test_la_docstring_du_theoreme_s_etend_des_lignes_482_a_513() -> None:
    from prover.lean_utils import code_lines, line_starts_in_comment

    scene = folk_scene()
    starts = line_starts_in_comment(scene)
    assert len(starts) == 557
    inside = [index for index, flag in enumerate(starts) if flag]
    # La docstring du théorème visé (lignes 483 à 512), puis celle de
    # ``folk_theorem_boundary`` (lignes 547 à 550).
    assert inside == list(range(482, 513)) + list(range(546, 551))
    assert starts[481] is False and starts[513] is False and starts[545] is False
    code = code_lines(scene)
    assert len(code) == 557
    assert not code[481].strip() and not code[512].strip()
    assert code[513].startswith("theorem folk_theorem_discounted")
    assert code[543] == "  sorry"
    assert count_real_sorries("\n".join(code)) == 1


def test_la_pile_des_portees_referme_une_section_anonyme_sans_perdre_son_namespace() -> None:
    """Un ``section`` sans nom s'empile aussi : son ``end`` ne dépile pas ``D``."""
    from prover.lean_utils import block_declarations, code_lines, namespace_stack_before

    code = code_lines(_SCOPES)
    assert len(code) == 26
    opened = [namespace_stack_before(code, index) for index in range(len(code))]
    assert opened[0] == [] and opened[1] == ["Outer"]
    assert opened[2:7] == [["Outer", "Inner"]] * 5
    assert opened[7] == ["Outer"]
    assert opened[8:10] == [["Outer", "B", "C"]] * 2
    assert opened[10:12] == [["Outer", "B"], ["Outer"]]
    assert opened[12] == [] and opened[13] == ["D"]
    assert opened[14:20] == [["D"]] * 6
    assert opened[20:23] == [["D", "E"], ["D", "E", "F"], ["D", "E", "F"]]
    assert opened[23:26] == [["D"], ["D"], []]
    assert block_declarations(code, []) == [
        ("x", ["Outer", "Inner"]), ("y", ["Outer", "Inner"]),
        ("u", ["Outer", "B", "C"]), ("v", ["D"]), ("w", ["D"]),
        ("z", ["D", "E", "F"]), ("t", ["D"])]


def test_les_noms_d_un_bloc_se_lisent_hors_docstring_et_hors_preuves() -> None:
    from prover.lean_utils import (block_declarations, code_lines,
                                   namespace_stack_before, nearest_declaration_name)

    assert block_declarations(code_lines(_BLOCK), ["Outer", "Inner"]) == [
        ("x", ["Outer", "Inner"]), ("y.u", ["Outer", "Inner", "Sub"]),
        ("S", ["Outer", "Inner"]), ("named", ["Outer", "Inner"]),
        ("last", ["Outer", "Inner"])]
    scene = folk_scene()
    code = code_lines(scene)
    assert namespace_stack_before(code, 481) == ["RepeatedGames"]
    assert namespace_stack_before(code, 511) == ["RepeatedGames"]
    assert namespace_stack_before(code, len(code)) == []
    assert block_declarations(code[475:556], ["RepeatedGames"]) == [
        ("folk_theorem_discounted", ["RepeatedGames"]),
        ("folk_theorem_boundary", ["RepeatedGames"])]
    # Le témoin : dans la scène, la déclaration nommée la plus proche de la frontière 481.
    assert nearest_declaration_name(code, 481) == "RepeatedGames.folk_theorem_discounted"
    # Les cinq blocs de la passe 37 : treize noms, tous sous ``RepeatedGames``.
    for block, names in zip(pass37_blocks(), PASS37_BLOCK_NAMES):
        declared = block_declarations(code_lines(block), namespace_stack_before(code, 511))
        assert [".".join([*scopes, name]) for name, scopes in declared] == list(names)
    # Inséré après la ligne 481, le premier bloc est en position de code : la
    # frontière suivante (543) a pour déclaration la plus proche sa dernière.
    raw_text = _inserted(scene, 481, pass37_blocks()[0])
    raw = raw_text.split("\n")
    assert len(raw) == 557 + 62
    assert raw[481] == "" and raw[542] == ""                # lignes 482 et 543
    assert raw[543].startswith("/-- Le théorème de Folk ACTUALISÉ")   # ligne 544
    assert nearest_declaration_name(code_lines(raw_text), 543) == PASS37_BLOCK_NAMES[0][-1]


# --- Décisions pures (``prover.insert_lines_policy``) -----------------------------


def _policy():
    """``prover/insert_lines_policy.py``, chargé par son chemin : il ne dépend de rien."""
    path = ROOT / "prover" / "insert_lines_policy.py"
    spec = importlib.util.spec_from_file_location("prover_insert_lines_policy_passe37", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def test_la_garde_de_commentaire_nomme_le_commentaire_et_la_ligne_libre() -> None:
    policy = _policy()
    starts = _SYNTHETIC_STARTS
    assert policy.comment_guard_refusal(starts, 1) is None
    assert policy.comment_guard_refusal(starts, 5) is None
    assert policy.comment_guard_refusal(starts, -4) is None
    verdict = json.loads(policy.comment_guard_refusal(starts, 3, "Foo.lean"))
    assert (verdict["refused"], verdict["after_line"]) == ("comment_guard", 3)
    assert (verdict["comment_opens_on_line"], verdict["comment_closes_on_line"],
            verdict["nearest_free_after_line"]) == (2, 5, 1)
    assert "after_line 3 is inside a block comment or doc string" in verdict["error"]
    assert "of Foo.lean" in verdict["error"]
    assert "never compiled" in verdict["error"]
    assert "Insert after line 1 instead" in verdict["error"]
    verdict = json.loads(policy.comment_guard_refusal(starts, 8))
    assert (verdict["comment_opens_on_line"], verdict["comment_closes_on_line"],
            verdict["nearest_free_after_line"]) == (7, 9, 6)
    assert "(opened on line 7, closing on line 9). Lines inserted" in verdict["error"]
    # Un commentaire ouvert ligne 1 et jamais refermé : tout ce qui suit est dedans.
    verdict = json.loads(policy.comment_guard_refusal([False, True, True, True], 3, "Foo.lean"))
    assert (verdict["comment_opens_on_line"], verdict["comment_closes_on_line"],
            verdict["nearest_free_after_line"]) == (1, None, 0)
    assert "opened on line 1, never closed" in verdict["error"]
    assert "Insert after line 0 instead" in verdict["error"]


def test_sur_le_folk_lean_de_la_passe_37_la_ligne_libre_est_la_481() -> None:
    from prover.lean_utils import line_starts_in_comment

    policy = _policy()
    starts = line_starts_in_comment(folk_scene())
    for after in (0, 481, 513, 545, 556):
        assert policy.comment_guard_refusal(starts, after, "Folk.lean") is None
    refusals = [json.loads(policy.comment_guard_refusal(starts, after, "Folk.lean"))
                for after in range(482, 513)]
    assert len(refusals) == 31
    assert {refusal["refused"] for refusal in refusals} == {"comment_guard"}
    assert {(r["comment_opens_on_line"], r["comment_closes_on_line"],
             r["nearest_free_after_line"]) for r in refusals} == {(482, 513, 481)}
    first = refusals[511 - 482]
    assert first["after_line"] == 511
    assert first["error"] == (
        "BLOCKED by comment guard: after_line 511 is inside a block comment or doc "
        "string (opened on line 482, closing on line 513) of Folk.lean. Lines inserted "
        "there are never compiled and the build still passes. Insert after line 481 "
        "instead: the nearest free line before the comment.")
    second = json.loads(policy.comment_guard_refusal(starts, 548, "Folk.lean"))
    assert (second["comment_opens_on_line"], second["comment_closes_on_line"],
            second["nearest_free_after_line"]) == (546, 551, 545)


def test_la_sonde_demande_un_check_par_nom_plus_un_temoin() -> None:
    policy = _policy()
    assert policy.environment_probe([("x", ["A"]), ("y", ["A"])], "A.c") == {
        "candidates": ["A.x", "A.y"], "control": "A.c",
        "lines": ["#check A.x", "#check A.y", "#check A.c"]}
    # Un témoin qui est déjà une candidate n'est pas répété.
    assert policy.environment_probe([("c", ["A"])], "A.c") == {
        "candidates": ["A.c"], "control": None, "lines": ["#check A.c"]}
    # Sans candidate, rien à prouver : l'insertion est jugée par le seul build.
    assert policy.environment_probe([], "A.c") == {
        "candidates": [], "control": None, "lines": []}
    assert policy.environment_probe([("x", ["A"])], None) == {
        "candidates": ["A.x"], "control": None, "lines": ["#check A.x"]}
    # Un nom déjà qualifié dans le source est pris tel qu'écrit ; un doublon tombe.
    assert policy.probe_names(
        [("y.u", ["A", "Sub"]), ("y.u", ["A", "Sub"]), ("B.w", ["A"])]) == ["A.Sub.y.u", "A.B.w"]


def test_les_lignes_de_sonde_vont_en_tout_dernier() -> None:
    policy = _policy()
    probes = ["#check x", "#check y"]
    assert policy.augmented_content("a\nb\n", probes) == ("a\nb\n#check x\n#check y\n", 3)
    assert policy.augmented_content("a\nb\n\n\n", ["#check x"]) == ("a\nb\n#check x\n", 3)
    assert policy.augmented_content("a\nb", []) == ("a\nb", None)
    augmented, first = policy.augmented_content(folk_scene(), ["#check A.x"])
    assert first == 557
    assert augmented.split("\n")[555:558] == ["end RepeatedGames", "#check A.x", ""]


_PROBE_NAMES = ["A.x", "A.y", "A.z"]


def _unknown(line: int, name: str) -> dict:
    return {"line": line, "message": f"Unknown identifier `{name}`"}


def test_la_sonde_lit_un_build_echoue_selon_la_ligne_des_diagnostics() -> None:
    policy = _policy()
    probe = policy.environment_probe([("x", ["A"]), ("y", ["A"]), ("z", ["A"])], "A.c")
    first = 620                       # lignes de sonde : 620 à 623
    assert probe["lines"] == ["#check A.x", "#check A.y", "#check A.z", "#check A.c"]
    # Aucun diagnostic lu (plantage, refus, délai) : rien à conclure, pas de second build.
    assert policy.environment_verdict([], first, probe) == {
        "verdict": "not_evaluated", "own_errors": [], "probe_errors": [],
        "missing": [], "control_failed": False, "retry_without_probe": False}
    own = {"line": 10, "message": "tactic 'ring' failed"}
    # Une erreur propre au fichier : la sonde se tait, le verdict reste au build.
    info = policy.environment_verdict([own, _unknown(620, "A.x")], first, probe)
    assert (info["verdict"], info["retry_without_probe"]) == ("build_failed", False)
    assert info["own_errors"] == [own] and info["probe_errors"] == [_unknown(620, "A.x")]
    assert info["missing"] == ["A.x"]
    # L'insertion avalée : les trois noms inconnus, le témoin résolu.
    info = policy.environment_verdict(
        [_unknown(620, "A.x"), _unknown(621, "A.y"), _unknown(622, "A.z")], first, probe)
    assert info["verdict"] == "absent" and info["missing"] == _PROBE_NAMES
    assert info["own_errors"] == [] and info["control_failed"] is False
    assert info["retry_without_probe"] is False
    # Le témoin inconnu : c'est la lecture qui est en cause, pas l'insertion.
    info = policy.environment_verdict([_unknown(623, "A.c")], first, probe)
    assert (info["verdict"], info["control_failed"]) == ("inconclusive", True)
    assert info["missing"] == [] and info["retry_without_probe"] is True
    # Une erreur sur une ligne de sonde qui n'annonce pas un nom inconnu.
    info = policy.environment_verdict(
        [{"line": 620, "message": "ambiguous, possible interpretations"}], first, probe)
    assert (info["verdict"], info["retry_without_probe"]) == ("inconclusive", True)
    # Le témoin inconnu l'emporte sur les candidates : la lecture est en cause.
    info = policy.environment_verdict(
        [_unknown(620, "A.x"), _unknown(623, "A.c")], first, probe)
    assert (info["verdict"], info["control_failed"], info["missing"]) == (
        "inconclusive", True, ["A.x"])
    assert info["retry_without_probe"] is True
    # Une erreur rendue après les lignes de sonde : elle n'est à personne.
    info = policy.environment_verdict([_unknown(650, "x")], first, probe)
    assert info["verdict"] == "inconclusive"
    # Un diagnostic sans numéro de ligne est celui du fichier.
    info = policy.environment_verdict([{"line": None, "message": "unknown"}], first, probe)
    assert info["verdict"] == "build_failed"
    # La lettre de l'autre commande qui nomme un absent : ``#print axioms``.
    info = policy.environment_verdict(
        [{"line": 620, "message": "Unknown constant `A.x`"}], first, probe)
    assert (info["verdict"], info["missing"]) == ("absent", ["A.x"])


def test_les_verdicts_de_l_insertion_avalee_et_du_build_echoue() -> None:
    policy = _policy()
    probe = policy.environment_probe([("x", ["A"]), ("y", ["A"]), ("z", ["A"])], "A.c")
    first = 620
    # L'insertion avalée : les erreurs de la sonde ne sont pas celles de l'agent.
    info = policy.environment_verdict([_unknown(620, "A.x")], first, probe)
    failed = {"error": "BUILD FAILED after file_insert_lines: 1 compile errors. x",
              "reverted": True, "errors": [_unknown(620, "A.x")], "raw_output_preview": "x"}
    payload = policy.environment_failure_payload(failed, probe, info, first)
    assert payload["refused"] == "environment_check"
    assert payload["reverted"] is True and payload["errors"] == []
    assert "raw_output_preview" not in payload
    assert payload["environment_check"] == {
        "checked": _PROBE_NAMES, "missing": ["A.x"], "result": "absent"}
    assert payload["error"].startswith("BLOCKED by environment check: after file_insert_lines")
    assert "1 declared name of the inserted lines (A.x) is unknown" in payload["error"]
    assert "File reverted to previous state" in payload["error"]
    # Deux noms : le pluriel suit ; l'opération est celle du build.
    info = policy.environment_verdict([_unknown(620, "A.x"), _unknown(621, "A.y")], first, probe)
    payload = policy.environment_absent_payload(probe, info, "file_replace_lines")
    assert "after file_replace_lines" in payload["error"]
    assert "2 declared names of the inserted lines (A.x, A.y) are unknown" in payload["error"]
    # Un build qui échoue pour l'agent : son verdict reste le sien, sans les erreurs de sonde.
    own = {"line": 10, "message": "tactic 'ring' failed"}
    failed = {"error": "BUILD FAILED after file_insert_lines: 2 compile errors. x",
              "reverted": True, "errors": [own, _unknown(620, "A.x")], "raw_output_preview": "x"}
    info = policy.environment_verdict([own, _unknown(620, "A.x")], first, probe)
    payload = policy.environment_failure_payload(failed, probe, info, first)
    assert payload["error"] == failed["error"] and payload["errors"] == [own]
    assert "refused" not in payload
    assert payload["environment_check"] == {
        "checked": _PROBE_NAMES, "result": "build_failed", "missing": ["A.x"]}
    # Aucun diagnostic lu (plantage du vérificateur) : le verdict passe tel quel.
    crash = {"error": "Verifier crashed during file_insert_lines build-check: boom. Reverted.",
             "reverted": True, "errors": []}
    payload = policy.environment_failure_payload(
        crash, probe, policy.environment_verdict([], first, probe), first)
    assert payload["error"] == crash["error"] and payload["errors"] == []
    assert payload["environment_check"] == {"checked": _PROBE_NAMES, "result": "not_evaluated"}
    assert policy.success_environment_check(probe) == {"checked": _PROBE_NAMES, "result": "present"}


def test_le_module_de_decision_nagit_pas() -> None:
    """Aucune action : ni fichier, ni compilation, ni journal, ni horloge, ni import relatif."""
    source = (ROOT / "prover" / "insert_lines_policy.py").read_text(encoding="utf-8")
    tree = ast.parse(source)
    roots = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            roots.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0, "import relatif : le module ne se charge plus par chemin"
            roots.add(node.module.split(".")[0])
    assert roots <= {"__future__", "json", "re", "typing"}
    acted = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        function = node.func
        if isinstance(function, ast.Name) and function.id in {
                "open", "exec", "eval", "compile", "__import__", "print", "input"}:
            acted.append(function.id)
        if isinstance(function, ast.Attribute) and function.attr in {
                "read_text", "read_bytes", "write_text", "write_bytes", "mkdir",
                "unlink", "log", "now", "time", "monotonic", "sleep"}:
            acted.append(function.attr)
    assert acted == []


def test_les_diagnostics_reels_de_lean_4_33_se_lisent_par_leur_ligne() -> None:
    from prover import tools

    policy = _policy()
    parsed = tools._parse_lean_errors(LEAN_4_33_OUTPUT)
    assert [error["line"] for error in parsed] == [1, 6, 14]
    assert parsed[0]["message"].startswith("Unknown identifier `unknownThing`")
    assert parsed[1]["message"] == "Unknown identifier `A.missing`"
    assert parsed[2]["message"] == "Unknown identifier `A.swallowed`"
    # L'information du ``#check`` résolu suit l'en-tête de la première erreur :
    # le nom se lit donc sur la LIGNE du diagnostic, jamais dans le message.
    assert "A.q : True" in parsed[0]["message"]
    probe = {"candidates": ["A.q", "A.swallowed"], "control": None,
             "lines": ["#check A.q", "#check A.swallowed"]}
    info = policy.environment_verdict(
        [error for error in parsed if error["line"] == 14], 13, probe)
    assert (info["verdict"], info["missing"]) == ("absent", ["A.swallowed"])
    assert (info["control_failed"], info["retry_without_probe"]) == (False, False)


# --- L'organe ``TacticTools.file_insert_lines`` -------------------------------------


class _Recorder:
    """Trace minimale : les événements sont gardés en mémoire, rien n'est écrit."""

    def __init__(self) -> None:
        self.events: list = []

    def log(self, *args, **kwargs) -> None:
        self.events.append((kwargs.get("agent"), kwargs.get("role"), kwargs.get("content")))

    def roles(self, agent: str) -> List[str]:
        return [event[1] for event in self.events if event[0] == agent]


def _blank_comments(text: str) -> str:
    """``text`` les commentaires vidés (espaces), sauts de ligne et chaînes gardés.

    Le videur du mini-compilateur : le sien, sans rien emprunter au harnais.
    Un commentaire de bloc ``/- … -/`` imbrique ; ``--`` finit au saut de
    ligne ; une chaîne ``"…"`` protège ce qu'elle contient.
    """
    out: List[str] = []
    index, size = 0, len(text)
    depth = 0
    while index < size:
        pair = text[index:index + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.append("  ")
                index += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                index += 2
            else:
                out.append("\n" if text[index] == "\n" else " ")
                index += 1
        elif pair == "/-":
            depth = 1
            out.append("  ")
            index += 2
        elif pair == "--":
            while index < size and text[index] != "\n":
                out.append(" ")
                index += 1
        elif text[index] == '"':
            out.append('"')
            index += 1
            while index < size:
                char = text[index]
                out.append(char)
                index += 1
                if char == "\\" and index < size:
                    out.append(text[index])
                    index += 1
                elif char == '"':
                    break
        else:
            out.append(text[index])
            index += 1
    return "".join(out)


_BUILTINS = frozenset({"True", "Nat", "Bool", "Prop", "Type", "Nonempty"})
_DECLARATION_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s+)*"
    r"(?:(?:private|protected|public|noncomputable|partial|meta|unsafe|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|opaque|constant)"
    r"\s+(?P<name>[^\s:({\[]+)")
_NAMESPACE_RE = re.compile(r"^namespace\s+(?P<path>[\w.]+)")
_CHECK_RE = re.compile(r"^\s*#check\s+(?P<name>\S+)\s*$")
_CHECK_COLUMN = 7      # colonne de l'identificateur dans un ``#check`` (mesurée)


class _MiniCompiler:
    """Compilateur simulé : les deux règles du bug, rien d'autre.

    * un commentaire de bloc rend inerte ce qu'il contient (``_blank_comments``) ;
    * chaque ``#check X`` du code doit nommer une déclaration du fichier (les
      ``namespace`` sont suivis par ses propres moyens) ou un nom de la
      bibliothèque minimale ; sinon une erreur est rendue sur SA ligne, dans
      la forme mesurée sur Lean 4.33.0 ; résolu, il rend son information sans
      position ;
    * une ligne de code portant ``ERR!`` rend une erreur à sa ligne : c'est
      l'erreur de l'agent.

    Il ne type-classe rien. ``scripted`` : des verdicts tout faits, servis
    avant les règles ; ``texts`` garde chaque fichier compilé par les règles.
    """

    def __init__(self, target: Path, scripted: Sequence[dict] = ()) -> None:
        self.target = target
        self.scripted = [dict(outcome) for outcome in scripted]
        self.calls: List[Tuple[str, bool]] = []
        self.texts: List[str] = []

    def verify_project_file(self, relative_path: str, force: bool = False) -> dict:
        self.calls.append((relative_path, force))
        if self.scripted:
            return self.scripted.pop(0)
        text = _text(self.target)
        self.texts.append(text)
        declared = set(_BUILTINS)
        namespaces: List[str] = []
        output: List[str] = []
        errors = 0
        for number, line in enumerate(_blank_comments(text).split("\n"), start=1):
            match = _NAMESPACE_RE.match(line)
            if match:
                namespaces.extend(match.group("path").split("."))
                continue
            if line.startswith("end ") or line == "end":
                for name in line.split()[1:]:
                    if name in namespaces:
                        while namespaces and namespaces.pop() != name:
                            pass
                continue
            if "ERR!" in line:
                # L'erreur de l'agent : une ligne de code cassée, quelle
                # qu'elle soit, déclaration comprise. Testée AVANT la
                # déclaration (première exécution : placée après, la branche
                # ne partait jamais sur une ligne ``theorem ... ERR!``).
                errors += 1
                output.append(f"./{self.target.name}:{number}:0: error: ERR! (poison du test)")
                continue
            match = _DECLARATION_RE.match(line)
            if match:
                declared.add(".".join([*namespaces, match.group("name")]))
                continue
            match = _CHECK_RE.match(line)
            if match:
                name = match.group("name")
                if name in declared:
                    output.append(f"{name} : True")
                else:
                    errors += 1
                    output.append(f"./{self.target.name}:{number}:{_CHECK_COLUMN}: "
                                  f"error(lean.unknownIdentifier): Unknown identifier `{name}`")
                continue
        return {"success": not errors,
                "raw_output": "\n".join(output) + ("\n" if output else "")}


def _organ(tmp_path, monkeypatch, scripted: Sequence[dict] = ()) -> SimpleNamespace:
    """La scène de la passe 37 sur disque, un ``TacticTools`` réel, le mini-compilateur."""
    target = tmp_path / "RepeatedGames" / "Folk.lean"
    target.parent.mkdir()
    scene = folk_scene()
    target.write_bytes(scene.encode("utf-8"))
    state = ProofState(theorem_statement="t")
    context = SorryContext(filepath=str(target), sorry_line=SORRY_LINE,
                           indentation=2, indent_str="  ", full_file=scene)
    trace = _Recorder()
    tools = TacticTools(state, str(target), context, "", trace)
    # Ce que ``run_session`` fait après avoir construit les outils.
    tools._original_sorry_count = count_real_sorries(scene)
    compiler = _MiniCompiler(target, scripted)
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = lambda *args, **kwargs: compiler
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)
    return SimpleNamespace(target=target, scene=scene, tools=tools,
                           compiler=compiler, trace=trace, state=state)


def _blind_comment_guard(monkeypatch) -> None:
    """La garde de commentaire ne voit plus aucun commentaire."""
    monkeypatch.setattr("prover.tools.line_starts_in_comment",
                        lambda content: [False] * (content.count("\n") + 1), raising=False)


def _no_declarations(monkeypatch) -> None:
    """Aucun bloc ne déclare de nom : la sonde n'a rien à vérifier."""
    monkeypatch.setattr("prover.tools.block_declarations", lambda code, stack: [], raising=False)


def _no_size_guard(monkeypatch) -> None:
    """Le garde de taille neutralisé : étranger aux deux gardes rejouées.

    Il compare au fichier chargé étiré (``current + content``) ; la scène est
    la queue de ``Folk.lean`` (5 017 caractères), la passe 37 jouait sur le
    fichier entier (30 148), où les mêmes insertions restent sous +100 %.
    """
    monkeypatch.setattr(TacticTools, "_check_file_size_guard",
                        lambda self, new_content, operation: None)


def test_l_insertion_apres_la_ligne_511_est_refusee(tmp_path, monkeypatch) -> None:
    """Le coup 2 de la passe 37 : 62 lignes après la ligne 511, dans la docstring."""
    org = _organ(tmp_path, monkeypatch)
    verdict = json.loads(org.tools.file_insert_lines(511, pass37_blocks()[0]))
    assert verdict["refused"] == "comment_guard"
    assert (verdict["after_line"], verdict["comment_opens_on_line"],
            verdict["comment_closes_on_line"], verdict["nearest_free_after_line"]) == (
                511, 482, 513, 481)
    assert "Insert after line 481 instead" in verdict["error"]
    assert "comment_guard" in org.trace.roles("TacticTools")
    # Rien n'a été écrit, rien n'a été compilé, rien ne compte.
    assert _text(org.target) == org.scene
    assert org.compiler.calls == []
    assert org.tools._structural_edits_verified == 0


def test_la_garde_tient_aussi_sur_un_fichier_charge(tmp_path, monkeypatch) -> None:
    """Le chemin des fichiers chargés n'a aucun contrôle de build : la garde seule le tient."""
    org = _organ(tmp_path, monkeypatch)
    org.state.loaded_files["Aux.lean"] = org.scene
    verdict = json.loads(org.tools.file_insert_lines(511, pass37_blocks()[0], path="Aux.lean"))
    assert (verdict["refused"], verdict["nearest_free_after_line"]) == ("comment_guard", 481)
    assert "of Aux.lean" in verdict["error"]
    assert org.state.loaded_files["Aux.lean"] == org.scene
    # La ligne libre : insérée, sans contrôle de build, comme avant.
    verdict = json.loads(org.tools.file_insert_lines(481, pass37_blocks()[0], path="Aux.lean"))
    assert (verdict["after_line"], verdict["lines_added"]) == (481, 62)
    assert org.state.loaded_files["Aux.lean"] == _inserted(org.scene, 481, pass37_blocks()[0])
    assert count_real_sorries(org.state.loaded_files["Aux.lean"]) == 1
    assert org.compiler.calls == []


def test_toute_frontiere_de_la_docstring_est_refusee(tmp_path, monkeypatch) -> None:
    """482 et 512, les deux bouts ; 481 avant, 513 après : libres."""
    org = _organ(tmp_path, monkeypatch)
    for after in (482, 512):
        verdict = json.loads(org.tools.file_insert_lines(after, pass37_blocks()[0]))
        assert (verdict["refused"], verdict["nearest_free_after_line"]) == ("comment_guard", 481)
    assert org.compiler.calls == []
    assert _text(org.target) == org.scene
    # Après la ligne 513, le bloc est en position de code : le build en décide.
    verdict = json.loads(org.tools.file_insert_lines(513, pass37_blocks()[0]))
    assert "refused" not in verdict and "error" not in verdict
    assert (verdict["insert_after_line"], verdict["total_lines"]) == (513, 557 + 62)
    assert verdict["environment_check"]["result"] == "present"
    assert org.tools._structural_edits_verified == 1


def test_apres_la_ligne_481_le_bloc_est_compile_et_ses_noms_sont_la(tmp_path, monkeypatch) -> None:
    """La ligne libre que la garde indique : le bloc est en position de code, la sonde résout."""
    org = _organ(tmp_path, monkeypatch)
    block = pass37_blocks()[0]
    verdict = json.loads(org.tools.file_insert_lines(481, block))
    assert "refused" not in verdict and "error" not in verdict
    assert (verdict["insert_after_line"], verdict["lines_added"],
            verdict["total_lines"]) == (481, 62, 557 + 62)
    assert verdict["build_check"] == "passed"
    assert verdict["new_sorry_count"] == 1
    assert verdict["environment_check"] == {
        "checked": list(PASS37_BLOCK_NAMES[0]), "result": "present"}
    # Un seul build : le fichier augmenté, la sonde en tout dernier.
    assert org.compiler.calls == [("RepeatedGames/Folk.lean", True)]
    compiled = org.compiler.texts[0].split("\n")
    # 619 éléments insérés, moins la ligne vide finale avalée par le rstrip de
    # la sonde, plus ses 8 ``#check`` et son saut de ligne final.
    assert len(compiled) == 557 + 62 - 1 + 8 + 1
    assert compiled[481:543] == block.split("\n")
    probes = [f"#check {name}" for name in PASS37_BLOCK_NAMES[0]]
    probes.append("#check RepeatedGames.folk_theorem_discounted")
    assert compiled[618:626] == probes
    assert compiled[626:] == [""]
    # Sur le disque : l'insertion seule, jamais la sonde.
    assert _text(org.target) == _inserted(org.scene, 481, block)
    assert "#check" not in _text(org.target)
    assert org.tools._structural_edits_verified == 1
    assert org.tools._last_build_ok_content == _inserted(org.scene, 481, block)


def test_apres_la_ligne_481_les_erreurs_du_bloc_reviennent_a_l_agent(tmp_path, monkeypatch) -> None:
    """Compilée, l'insertion qui se trompe rend ses erreurs ; jamais un refus."""
    org = _organ(tmp_path, monkeypatch)
    poison = "theorem p37_broken : True := by ERR!\n"
    content = pass37_blocks()[0] + poison
    poison_line = 482 + content.split("\n").index(poison.rstrip("\n"))
    assert poison_line == 543
    verdict = json.loads(org.tools.file_insert_lines(481, content))
    assert "refused" not in verdict
    # Deux diagnostics dans le build : l'erreur de l'agent (543) et la sonde du
    # nom que sa ligne cassée n'a pas déclaré (``#check RepeatedGames.p37_broken``) ;
    # le verdict ne rend que la première. Le compte du message inclut la sonde
    # (mesuré) : il est pris ici comme il vient.
    assert verdict["error"].startswith("BUILD FAILED after file_insert_lines: 2 compile errors")
    assert (verdict["reverted"], verdict["insert_after_line"]) == (True, 481)
    errors = verdict["errors"]
    assert [(error["line"], error["message"].split("\n")[0]) for error in errors] == [
        (543, "ERR! (poison du test)")]
    # Le corps du diagnostic (D17) avale les lignes ``info`` qui suivent -- les
    # ``nom : True`` résolus de la sonde, sans position -- jusqu'au diagnostic
    # suivant : forme mesurée sur Lean 4.33.0, gardée ici telle quelle.
    assert errors[0]["message"].split("\n")[1].endswith(" : True")
    assert verdict["environment_check"] == {
        "checked": list(PASS37_BLOCK_NAMES[0]) + ["RepeatedGames.p37_broken"],
        "missing": ["RepeatedGames.p37_broken"],
        "result": "build_failed"}
    assert _text(org.target) == org.scene
    assert org.tools._structural_edits_verified == 0
    assert len(org.compiler.calls) == 1


@pytest.mark.parametrize("index", range(5))
def test_sans_la_garde_la_sonde_refuse_chacun_des_cinq_blocs(tmp_path, monkeypatch, index) -> None:
    """La garde de commentaire aveugle : le build passe encore, le succès est refusé quand même."""
    org = _organ(tmp_path, monkeypatch)
    _blind_comment_guard(monkeypatch)
    block = pass37_blocks()[index]
    verdict = json.loads(org.tools.file_insert_lines(511, block))
    names = list(PASS37_BLOCK_NAMES[index])
    assert verdict["refused"] == "environment_check"
    assert (verdict["reverted"], verdict["insert_after_line"], verdict["errors"]) == (True, 511, [])
    assert verdict["environment_check"] == {
        "checked": names, "missing": names, "result": "absent"}
    assert verdict["error"].startswith("BLOCKED by environment check: after file_insert_lines")
    plural = "s" if len(names) > 1 else ""
    assert f"{len(names)} declared name{plural} of the inserted lines" in verdict["error"]
    assert names[0] in verdict["error"] and names[-1] in verdict["error"]
    assert "File reverted to previous state" in verdict["error"]
    assert _text(org.target) == org.scene
    assert org.tools._structural_edits_verified == 0
    assert "environment_check" in org.trace.roles("TacticTools")
    # Le compilateur a reçu le bloc, dans la docstring : ses noms n'y sont pas du code.
    assert len(org.compiler.calls) == 1
    compiled = org.compiler.texts[0]
    assert compiled.count("#check ") == len(names) + 1
    # Les lignes de sonde nomment les noms : hors sonde, le code n'en porte aucun.
    code = "\n".join(line for line in _blank_comments(compiled).split("\n")
                     if not _CHECK_RE.match(line))
    assert all(name.split(".")[-1] not in code for name in names)
    assert "theorem folk_theorem_discounted" in code


def test_la_passe_37_rejouee_sans_les_deux_gardes_reproduit_le_fichier_d_arret(
        tmp_path, monkeypatch) -> None:
    """Ce que le harnais d'avant a rendu : cinq succès, 192 lignes, rien de compilé."""
    org = _organ(tmp_path, monkeypatch)
    _blind_comment_guard(monkeypatch)
    _no_declarations(monkeypatch)
    _no_size_guard(monkeypatch)
    lines_added = []
    for after_line, block in zip(PASS37_AFTER_LINES, pass37_blocks()):
        verdict = json.loads(org.tools.file_insert_lines(after_line, block))
        assert "refused" not in verdict and "error" not in verdict
        assert verdict["build_check"] == "passed"
        lines_added.append(verdict["lines_added"])
    assert lines_added == list(PASS37_BLOCK_SIZES)
    assert sum(lines_added) == 192
    # Le fichier d'arrêt de la passe 37, lignes 512 à 703 comprises.
    scene_lines = org.scene.split("\n")
    assert _text(org.target) == "\n".join(
        scene_lines[:511] + PASS37_INSERTED.split("\n")[:192] + scene_lines[511:])
    assert count_real_sorries(_text(org.target)) == 1
    assert org.tools._structural_edits_verified == 5
    assert len(org.compiler.texts) == 5
    final_code = _blank_comments(org.compiler.texts[-1])
    assert all(name.split(".")[-1] not in final_code
               for names in PASS37_BLOCK_NAMES for name in names)
    assert "#check" not in org.compiler.texts[-1]


def test_avec_la_garde_la_passe_37_rejouee_s_arrete_au_premier_coup(tmp_path, monkeypatch) -> None:
    """Même coups, même blocs : le premier est refusé, le fichier ne bouge pas."""
    org = _organ(tmp_path, monkeypatch)
    _no_declarations(monkeypatch)
    verdict = json.loads(org.tools.file_insert_lines(511, pass37_blocks()[0]))
    assert (verdict["refused"], verdict["nearest_free_after_line"]) == ("comment_guard", 481)
    assert _text(org.target) == org.scene
    assert org.compiler.calls == []
    assert org.tools._structural_edits_verified == 0


def test_un_temoin_non_resolu_ne_refuse_rien(tmp_path, monkeypatch) -> None:
    """La lecture des espaces de noms se trompe : second build, sans sonde."""
    org = _organ(tmp_path, monkeypatch)
    block = pass37_blocks()[0]
    monkeypatch.setattr("prover.tools.nearest_declaration_name",
                        lambda code, index: "RepeatedGames.nowhere")
    verdict = json.loads(org.tools.file_insert_lines(481, block))
    assert "refused" not in verdict and "error" not in verdict
    assert verdict["environment_check"] == {
        "checked": list(PASS37_BLOCK_NAMES[0]), "result": "inconclusive"}
    assert org.compiler.calls == [("RepeatedGames/Folk.lean", True)] * 2
    assert org.compiler.texts[0].count("#check ") == len(PASS37_BLOCK_NAMES[0]) + 1
    assert "#check" not in org.compiler.texts[1]
    assert org.compiler.texts[1] == _inserted(org.scene, 481, block)
    assert org.tools._structural_edits_verified == 1
    assert _text(org.target) == _inserted(org.scene, 481, block)


def test_une_erreur_sans_rapport_n_est_jamais_lue_comme_une_insertion_avalee(
        tmp_path, monkeypatch) -> None:
    """Une erreur rendue après les lignes de sonde, dans un autre fichier : sonde muette."""
    scripted = [
        {"success": False, "raw_output": "./Other.lean:900:0: error: unknown identifier 'x'"},
        {"success": True, "raw_output": ""},
    ]
    org = _organ(tmp_path, monkeypatch, scripted)
    verdict = json.loads(org.tools.file_insert_lines(481, pass37_blocks()[0]))
    assert "refused" not in verdict and "error" not in verdict
    assert verdict["environment_check"] == {
        "checked": list(PASS37_BLOCK_NAMES[0]), "result": "inconclusive"}
    assert org.compiler.calls == [("RepeatedGames/Folk.lean", True)] * 2
    assert org.tools._structural_edits_verified == 1


def test_un_bloc_qui_garde_un_sorry_est_juge_present(tmp_path, monkeypatch) -> None:
    """Un build qui n'échoue que par ``sorry`` reste accepté ; la sonde y a résolu."""
    sorry_only = {"success": False,
                  "raw_output": "./RepeatedGames/Folk.lean:482:15: warning: declaration uses 'sorry'"}
    org = _organ(tmp_path, monkeypatch, [sorry_only])
    verdict = json.loads(
        org.tools.file_insert_lines(481, "private lemma p37_later : True := by sorry\n"))
    assert "refused" not in verdict and "error" not in verdict
    assert verdict["environment_check"] == {
        "checked": ["RepeatedGames.p37_later"], "result": "present"}
    assert verdict["new_sorry_count"] == 2


def test_un_verificateur_plante_rend_son_verdict_et_restaure_le_fichier(
        tmp_path, monkeypatch) -> None:
    org = _organ(tmp_path, monkeypatch)

    def crash(*args, **kwargs) -> dict:
        raise RuntimeError("lake absent")

    monkeypatch.setattr(org.compiler, "verify_project_file", crash)
    verdict = json.loads(org.tools.file_insert_lines(481, pass37_blocks()[0]))
    assert verdict["error"].startswith("Verifier crashed during file_insert_lines build-check")
    assert verdict["reverted"] is True
    assert verdict["environment_check"] == {
        "checked": list(PASS37_BLOCK_NAMES[0]), "result": "not_evaluated"}
    # La sonde ne reste pas sur le disque.
    assert _text(org.target) == org.scene
    assert org.tools._structural_edits_verified == 0


def test_un_bloc_sans_nom_ne_porte_pas_de_sonde(tmp_path, monkeypatch) -> None:
    org = _organ(tmp_path, monkeypatch)
    verdict = json.loads(org.tools.file_insert_lines(481, "instance : Nonempty Nat := ⟨0⟩\n"))
    assert "environment_check" not in verdict and "refused" not in verdict
    assert "error" not in verdict
    assert org.compiler.texts[0].count("#check ") == 0
    assert org.tools._structural_edits_verified == 1


def test_sans_controle_de_compilation_la_garde_tient_et_la_sonde_ne_sort_pas(
        tmp_path, monkeypatch) -> None:
    org = _organ(tmp_path, monkeypatch)
    refused = json.loads(org.tools.file_insert_lines(511, pass37_blocks()[0], build_check=False))
    assert refused["refused"] == "comment_guard"
    verdict = json.loads(org.tools.file_insert_lines(481, pass37_blocks()[0], build_check=False))
    assert (verdict["build_check"], verdict["lines_added"]) == ("skipped", 62)
    assert "environment_check" not in verdict
    assert org.compiler.calls == []
    assert _text(org.target) == _inserted(org.scene, 481, pass37_blocks()[0])


# --- Mur d'horloge du lanceur (``prover/run_prover_bg.py``) --------------------------


_LAUNCHER = None


def _launcher():
    """``prover/run_prover_bg.py`` chargé une fois par son chemin."""
    global _LAUNCHER
    if _LAUNCHER is None:
        spec = importlib.util.spec_from_file_location(
            "prover_run_prover_bg_passe37", ROOT / "prover" / "run_prover_bg.py")
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        _LAUNCHER = module
    return _LAUNCHER


class _TraceStub:
    """``TraceLogger`` remplacé : il retient les noms sous lesquels on le sauve."""

    def __init__(self, output_dir: str = "traces") -> None:
        self.output_dir = Path(output_dir)
        self.saved: List[str] = []

    def log(self, *args, **kwargs) -> None:
        return None

    def save(self, name: str) -> str:
        self.saved.append(name)
        path = self.output_dir / f"{name}.json"
        path.write_text("{}", encoding="utf-8")
        return str(path)


class _FakeProver:
    """``MultiAgentSorryProver`` remplacé : il travaille un peu, puis attend.

    ``edits`` est ce qu'il écrit sur la cible avant d'attendre (``None`` :
    rien) ; ``hang`` dit s'il attend.
    """

    hang = False
    edits: Optional[bytes] = None

    def __init__(self, *args, **kwargs) -> None:
        self.kwargs = kwargs

    async def prove_sorry(self, demo, max_iterations, use_diagnosis_agent=False,
                          concurrent_search_count=0) -> dict:
        if _FakeProver.edits is not None:
            Path(demo["file"]).write_bytes(_FakeProver.edits)
        if _FakeProver.hang:
            await asyncio.sleep(30)
        return {"success": False, "iterations": 1}


def _lake(tmp_path: Path, content: bytes) -> Path:
    """Un lac réduit à ``lakefile.toml`` et une cible d'une ligne."""
    lake = tmp_path / "lake"
    lake.mkdir()
    (lake / "lakefile.toml").write_text('name = "passe37"\n', encoding="utf-8")
    target = lake / "Foo.lean"
    target.write_bytes(content)
    return target


def _arm(tmp_path, monkeypatch) -> Tuple[object, Path, List[int]]:
    """Le lanceur hors de tout service : traces et sortie vers ``tmp_path``."""
    launcher = _launcher()
    traces = tmp_path / "traces"
    traces.mkdir()
    exits: List[int] = []
    monkeypatch.setattr(launcher, "TRACES_DIR", traces)
    monkeypatch.setattr(launcher, "_wall_hard_exit", exits.append)
    monkeypatch.setattr(launcher, "validate_provider_credentials", lambda eff, providers: [])
    monkeypatch.setattr(launcher, "MultiAgentSorryProver", _FakeProver)
    monkeypatch.setattr(
        launcher, "TraceLogger", lambda output_dir="traces": _TraceStub(output_dir))
    monkeypatch.setattr(_FakeProver, "hang", False)
    monkeypatch.setattr(_FakeProver, "edits", None)
    return launcher, traces, exits


def _run(launcher, target: Path, **kwargs) -> dict:
    return launcher.run_prover(filepath=str(target), line=1, mode="multi", iterations=1,
                               provider="local", local_provider="local",
                               coordinator_provider="local", **kwargs)


def test_au_mur_le_lanceur_laisse_un_arret_une_trace_et_un_resultat(tmp_path, monkeypatch) -> None:
    target = _lake(tmp_path, b"theorem t : True := by sorry\n")
    launcher, traces, exits = _arm(tmp_path, monkeypatch)
    in_flight = b"theorem t : True := by sorry\ntheorem t2 : True := by sorry\n"
    monkeypatch.setattr(_FakeProver, "hang", True)
    monkeypatch.setattr(_FakeProver, "edits", in_flight)
    with pytest.raises(asyncio.CancelledError):
        _run(launcher, target, wall_seconds=0.5)
    assert exits == [launcher.WALL_EXIT_CODE] == [124]
    summary_path = traces / "multi_custom_Foo_L1_local_result.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    assert summary["result_kind"] == launcher.WALL_RESULT_KIND == "wall_clock_exceeded"
    assert summary["result"]["status"] == "wall_clock_exceeded"
    assert summary["final_state_verified"] is False
    assert summary["result"]["final_state_verified"] is False
    assert "wall-clock limit of 0.5 s reached (--wall-seconds)" in summary["result"]["reason"]
    assert "NOT verified" in summary["result"]["reason"]
    assert (summary["wall_seconds"], summary["iterations"], summary["actual_iterations"]) == (
        0.5, 1, None)
    assert (summary["name"], summary["mode"], summary["provider"]) == (
        "custom_Foo_L1", "multi", "local")
    # Le travail en vol est dans l'instantané : deux ``sorry`` sur le disque à l'arrêt.
    assert (summary["original_sorry"], summary["final_sorry"]) == (1, 2)
    assert summary["elapsed_s"] < 20
    arrest = traces / "multi_custom_Foo_L1_local_a_l_arret.lean"
    assert summary["arrest_file"] == str(arrest)
    assert arrest.read_bytes() == in_flight
    assert summary["trace_file"] == str(traces / "multi_custom_Foo_L1_local.json")
    assert Path(summary["trace_file"]).exists()
    assert not (target.parent / ".prover.lock").exists()


def test_sans_mur_le_run_termine_comme_avant(tmp_path, monkeypatch) -> None:
    target = _lake(tmp_path, b"theorem t : True := by sorry\n")
    launcher, traces, exits = _arm(tmp_path, monkeypatch)
    monkeypatch.setattr(
        _FakeProver, "edits", b"theorem t : True := by sorry\ntheorem t2 : True := by sorry\n")
    summary = _run(launcher, target)
    assert summary["result_kind"] != launcher.WALL_RESULT_KIND
    assert summary["actual_iterations"] == 1
    assert (summary["original_sorry"], summary["final_sorry"]) == (1, 2)
    assert "final_state_verified" not in summary and "arrest_file" not in summary
    assert not list(traces.glob("*_a_l_arret.lean"))
    assert exits == []
    assert not (target.parent / ".prover.lock").exists()


def test_un_mur_desarme_ne_tombe_pas(tmp_path, monkeypatch) -> None:
    """Un run fini avant l'échéance : le compte à rebours est éteint, rien n'arrive après."""
    target = _lake(tmp_path, b"theorem t : True := by sorry\n")
    launcher, traces, exits = _arm(tmp_path, monkeypatch)
    summary = _run(launcher, target, wall_seconds=0.6)
    assert summary["result_kind"] != launcher.WALL_RESULT_KIND
    summary_path = traces / "multi_custom_Foo_L1_local_result.json"
    written = summary_path.read_bytes()
    time.sleep(0.9)
    assert exits == []
    assert not list(traces.glob("*_a_l_arret.lean"))
    assert summary_path.read_bytes() == written


def test_au_mur_l_etalon_de_calibration_est_restaure(tmp_path, monkeypatch) -> None:
    """Un run d'étalon (preuve approuvée remplacée par ``sorry``) ne laisse pas le stub."""
    approved = b"theorem t : True := by trivial\n"
    target = _lake(tmp_path, approved)
    launcher, traces, exits = _arm(tmp_path, monkeypatch)
    monkeypatch.setattr(_FakeProver, "hang", True)
    demo = {"file": str(target), "name": "etalon", "line": 1, "goal": "",
            "sorry_type": "sorry_replacement", "theorem_name": "t"}
    with pytest.raises(asyncio.CancelledError):
        launcher._run_with_calibration_stub(
            demo, "etalon", str(target), 1, "multi", 1, "local", "local",
            None, "local", None, None, None, None, False, 0, wall_seconds=0.5)
    assert exits == [124]
    assert target.read_bytes() == approved
    summary = json.loads(
        (traces / "multi_etalon_local_result.json").read_text(encoding="utf-8"))
    assert summary["calibration"] is True
    # L'instantané est pris avant la restauration : il montre l'étalon stubbé.
    assert (summary["original_sorry"], summary["final_sorry"]) == (1, 1)
    assert count_real_sorries(Path(summary["arrest_file"]).read_text(encoding="utf-8")) == 1


def test_un_mur_inerte_ou_desarme_ne_fait_rien(monkeypatch) -> None:
    launcher = _launcher()
    exits: List[int] = []
    hooks: List[str] = []
    monkeypatch.setattr(launcher, "_wall_hard_exit", exits.append)

    def build(seconds: float):
        wall = launcher._Wall(seconds, name="custom_Foo_L1", filepath="inexistant.lean",
                              mode="multi", provider="local", coordinator_provider=None,
                              iterations=10)
        wall.on_exit(lambda: hooks.append("exit hook"))
        wall.release_with(lambda: hooks.append("lock release"))
        return wall

    inert = build(0)
    inert.arm()
    inert.fire()
    assert exits == [] and hooks == []
    armed = build(3600)
    armed.arm()
    armed.disarm()
    armed.fire()
    assert exits == [] and hooks == []


def test_le_drapeau_wall_seconds_rejoint_le_mur(monkeypatch) -> None:
    """``--wall-seconds`` est lu par la ligne de commande et remis à ``run_prover``."""
    launcher = _launcher()
    source = (ROOT / "prover" / "run_prover_bg.py").read_text(encoding="utf-8")
    _module, marker, entry = source.partition('\nif __name__ == "__main__":\n')
    assert marker
    calls: List[dict] = []

    def capture(**kwargs) -> dict:
        calls.append(kwargs)
        return {"name": "x", "result_kind": "no_progress"}

    namespace = {**vars(launcher), "run_prover": capture}
    common = {"--file": "Foo.lean", "--line": "1", "--provider": "local",
              "--coordinator-provider": "local"}

    def launch(*flags: str) -> None:
        argv = ["run_prover_bg.py", *flags]
        for flag, value in common.items():
            argv.extend([flag, value])
        monkeypatch.setattr(sys, "argv", argv)
        exec(compile(textwrap.dedent(entry), "run_prover_bg.py<main>", "exec"), namespace)

    launch("--wall-seconds", "3600")
    assert calls[-1]["wall_seconds"] == 3600.0
    assert (calls[-1]["mode"], calls[-1]["iterations"]) == ("multi", 8)
    launch()
    assert calls[-1]["wall_seconds"] == 0.0
    assert launcher.WALL_EXIT_CODE == 124
