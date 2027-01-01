import Lake
open Lake DSL

-- dynamics_lean : jeux repetes et equilibres en programmes (CoursIA).
-- Demenagement #24183 (2026-12-24) : les libs RepeatedGames et ProgramGames
-- quittent le hub game_theory_lean pour suivre leurs carnets consommateurs de
-- la sous-serie GameTheory/Dynamics/ (doctrine R1 : « le site d'un lake suit
-- les carnets qui l'utilisent »). Elles partent ENSEMBLE parce que
-- ProgramGames importe RepeatedGames.Stage.
--
-- Les modules sont deplaces tels quels (git mv, aucun contenu modifie) :
-- les noms d'import RepeatedGames.* et ProgramGames.* sont inchanges.
--
-- Compte de sorry : 0. Le dernier, folk_theorem_discounted (Folk.lean et
-- sibling EN), est fermé (passe 40 de #1453 : construction gloutonne de
-- poids, δ* = 3/4). Le panel (RepeatedGames/Panel.lean, Terrains P1, P2
-- et P3) n'a plus d'ancre. Aucun sorry dans ProgramGames. Mathlib au meme
-- pin que le hub d'origine (db584cd6).

package «dynamics_lean» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

@[default_target]
lean_lib RepeatedGames where
  -- Repeated Games Library for Lean 4
  -- Includes: stage game (Prisoner's Dilemma), discounting, grim trigger
  -- Theorem phare: grim_trigger_sustains_iff (one-shot deviation principle)
  globs := #[`RepeatedGames.*, `RepeatedGames_en]

-- Grain #15176 (po-2026) : ajout `lean_lib ProgramGames` — EPIC #15062
-- (Math for AI Safety), tranche L1 noyau borné. Équilibre en programmes
-- (Barasz et al. 2014, arXiv:1401.5577 ; Critch 2016, arXiv:1602.04184)
-- LIMITÉ aux agents bornés : `ProgramAgent` = fonction totale des profils
-- de sondes triviales (CoopBot/DefectBot), sémantique `outcome` sans
-- récursion, table de confrontations finie, organes décidables
-- (MutualCooperation, Unexploitable), `ProgramNash` sur famille finie.
-- Réutilise `RepeatedGames.PDAction` / `PrisonersDilemma` / `stagePayoff`
-- (import RepeatedGames.Stage). PAS de Löb (L2/L3 hors scope). 0 sorry.
-- Théorèmes-phare : `outcome_probeBot_probeBot` (rfl, coopération par
-- sondage bornée), `programNash_probeBot_probeBot` (la coopération EST
-- un Nash de la famille : dévier vers DefectBot est puni P < R),
-- `probeBot_unexploitable_in_family`, `probeBot_exploited_by_exploiterBot`
-- (limite exacte du L1 hors famille : exploitable, non insondable).
--
-- Tranche L2 (po-2025) : `ProgramGames/FairBot.lean` (+ sibling `_en`) —
-- EPIC #15062, FairBot par le théorème de Löb. Interface
-- `ModalProvability box` (D1 nécessitation, D2 distribution, D3
-- introspection positive, + schéma de Löb en CHAMP de structure),
-- point fixe coordonné `loeb_mutual_fixedpoint` (la dérivation de
-- Barasz et al. 2014), `fairBot_fairBot_cooperation` (FairBot × FairBot
-- = (C,C)), inexploitabilité sous fiabilité locale explicite
-- (`fairBot_unexploitable`). AUCUN axiome ad hoc : l'indépendance du
-- schéma vis-à-vis de D1/D2/D3 est mesurée dans le module
-- (`bump_loeb_fails`), et le champ `loeb` reste une hypothèse explicite
-- de l'interface — sa non-vacuité est attestée par le témoin
-- noyau-vérifié `FormalLogic.GLBridge.loeb_schema` (lake voisin
-- `formal_logic_lean`, PR #15923), cité par RÉFÉRENCE et jamais importé ;
-- ce module ne définit aucune instance de `ModalProvability`, conformément
-- au gate L3 de l'EPIC (pas de dépendance forcée entre les deux lakes).
-- 0 sorry ajouté.
@[default_target]
lean_lib ProgramGames where
  globs := #[`ProgramGames.*]
