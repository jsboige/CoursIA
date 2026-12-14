# Lean Prover Iteration History — Stable Marriage Project

**Period:** 2026-05-07 to 2026-05-18
**Machine:** myia-po-2026
**Status:** 6 sorrys remaining (all INTRACTABLE until new formalization)

***

## Summary

47 prover-related commits over 12 days. The multi-agent Lean 4 prover successfully proved 4 sorrys (hP_conv, hP_closed, hP_nonempty, hK_empty) while agent-guided manual proofs closed 10+ targets. The prover architecture went through 7 iterations (F6–F11, B3). All remaining sorrys require new mathematical formalization (rural hospitals theorem, Bondareva-Shapley core) that the prover cannot invent.

***

## 1. Prover Session Timeline

### Phase 1: Manual Foundations (May 7–14)

| Date | Target | Result | Key Insight |
|------|--------|--------|-------------|
| 2026-05-07 | Bondareva-Shapley forward | PROVED | Manual, committed `5ef28a8b` |
| 2026-05-12 | Voting L385 (minor) | PROVED | Multi-agent, committed `09adc8d2` |
| 2026-05-12 | CooperativeGames convex_core | PROVED sorry 3→2 | Manual, committed `8c00058f` |
| 2026-05-13 | Bondareva-Shapley backward | PROVED | Manual, committed `76284d33` |
| 2026-05-14 | Lemmas menProposedDownward.step | PROVED sorry 3→1 | Manual, committed `44fc4081` |
| 2026-05-14 | Lemmas womenBestState.step | PROVED | Manual, committed `0665cdea` |
| 2026-05-14 | KB seed + proof_knowledge.json | CREATED | Infrastructure `8902fa6d` |
| 2026-05-14 | Lemmas womenUnproposed | FAILED (69min BG) | Prover used wrong API |
| 2026-05-14 | Lemmas womenUnproposed | PROVED | Manual contrapositive `7ace74fb` |
| 2026-05-14 | 9 GS invariants | PROVED sorry 16→4 | Manual, committed `70664fae` |

### Phase 2: Prover Architecture Build-up (May 14–15)

| Date | Change | Commit |
|------|--------|--------|
| 2026-05-14 19:56 | mine_lean_sessions + run_prover_bg | `f93228dd` |
| 2026-05-14 20:27 | KB v3 upgrade + loop detection | `c1ba5862` |
| 2026-05-14 20:41 | Cookbook Bijective.injectivity | `ccd7273c` |
| 2026-05-14 22:03 | Cookbook maximal_trichotomy | `c9e3dd77` |
| 2026-05-14 22:22 | JSONL session mining | `87c2bd22` |
| 2026-05-15 03:42 | KB v3 refactor merged | `6feebd5d` |
| 2026-05-15 04:16 | DirectorAgent finalized (Opus 4.7) | `1a0348f6` |

### Phase 3: Prover Successes — Bondareva (May 15)

| Date | Target | Mode | Iters | Result |
|------|--------|------|-------|--------|
| 2026-05-15 15:25 | hP_conv (Basic L227) | multi (silent) | ~10 | PROVED sorry 5→3 |
| 2026-05-15 16:06 | hP_nonempty (Basic L237) | multi (silent) | ~8 | PROVED sorry 3→2 |
| 2026-05-15 16:47 | hK_empty (Basic L280) | autonomous | ~3 | PROVED sorry 2→1 |
| 2026-05-15 | hCore (Basic L308) | autonomous | 10 | INTRACTABLE (5.9h) |

**Key finding:** Multi-agent prover silently succeeds (writes proofs to disk but hangs on output). Always re-count `sorry` after "stuck" runs — `python scripts/lean/count_code_sorry.py --json` (`distinct_code_sorry`), not `grep -c sorry`.

### Phase 4: GS Lemmas Manual Breakthrough (May 16)

| Date | Target | Result |
|------|--------|--------|
| 2026-05-16 13:52 | gsTerminated_allMenMatched | PROVED Lemmas 0 sorry |
| 2026-05-16 14:42 | gale_shapley_stable (6-step contradiction) | PROVED sorry 3→2 |
| 2026-05-16 18:16 | Migration stable_marriage_lean → GameTheory/ | MERGED #1201 |

### Phase 5: Knuth Lattice (May 16–17)

| Date | Target | Result |
|------|--------|--------|
| 2026-05-16 20:22 | join_isStable (Wu-Roth Lemma 3.2) | PROVED |
| 2026-05-17 15:57 | meet_inverse_anti_pref' (full proof) | PROVED sorry 6→5 |
| 2026-05-17 19:57 | meetSpouse_injective same-woman sub-cases | PROVED (2 sorrys) |

### Phase 6: Final Prover Runs (May 17–18)

| Date | Target | Mode | Iters | Result |
|------|--------|------|-------|--------|
| 2026-05-15 | GaleShapley L97 man_optimal | multi | 8 | INTRACTABLE |
| 2026-05-17 | GaleShapley L97 (F8+Director) | multi | 15 | INTRACTABLE (Director 2×) |
| 2026-05-18 | GaleShapley L97 (F8+Director) | multi | 15 | INTRACTABLE (9080s timeout) |

***

## 2. BUILD-FAIL Pattern Categories

From 20 prover history files containing 89 tactic attempts:

| Category | % of Fails | Description |
|----------|-----------|-------------|
| **Missing math infrastructure** | 37% | Rural hospitals, separating hyperplane, lattice duality — theorems not in codebase or Mathlib |
| **Incorrect API usage** | 25% | Wrong arg order, missing `@` implicit args, nonexistent lemma names |
| **Structural/unfold failures** | 20% | `dite`/`match` expressions resist `simp`, custom LE instances |
| **Type coercion issues** | 12% | `Fin n` `<=`/`<` require `mod_cast` before `omega` |
| **Prover infrastructure bugs** | 6% | Verifier treated lake config errors as build failure (fixed `7985e547`) |

### Top BUILD-FAIL Patterns

1. **dite artifacts**: After `simp only [gsStepWith]`, `match` expressions remain. Fix: `split at hmatch` or `rw [dif_pos hT]` before `simp`.

2. **Fin n comparisons**: `omega` fails on `Fin n` directly (nested coercions). Fix: `have : (a : Nat) ≤ (b : Nat) := mod_cast ha; omega`.

3. **Implicit-heavy API**: `proposedSet.mem_iff (m', w)` fails without `@`. Fix: `@proposedSet.mem_iff n _ prof σ (m', w)`.

4. **Classical.choose vs Option.get**: `Option.get` needs `isSome = true` but invariants give `≠ none`. Fix: `Classical.choose` + `Classical.choose_spec`.

5. **rcases before subst**: `subst` on reflexive equality (after prior unification) fails. Fix: `rcases` first, then `subst`.

***

## 3. Successful Proof Techniques

### Manual Proofs (Agent-Guided)

| Proof | Technique |
|-------|-----------|
| gale_shapley_stable | 6-step contradiction: assume blocking pair → derive each invariant violation |
| gsTerminated_allMenMatched | Pigeonhole: n proposed = n total → all matched |
| join_isStable | Wu-Roth Lemma 3.2: split into sub-goals by preference ordering |
| meet_inverse_anti_pref' | `¬hνpref` + meet condition → `Nat.le` both directions → injectivity → trivial `le_refl` |
| meetSpouse_injective | Stability sub-proofs + `le_refl` for same-woman cases |

### Prover Proofs

| Proof | Mode | Pattern |
|-------|------|---------|
| hP_conv | multi (silent) | convex_iInter — standard convexity tactics |
| hP_closed | multi (silent) | isClosed_iInter — standard topology tactics |
| hP_nonempty | multi (silent) | Constructive `|M|` cardinality witness |
| hK_empty | autonomous | linarith — simple arithmetic contradiction |

### Key Success Factors

1. Incremental 1–2 line changes → build → read error → adapt (most reliable)
2. Manual decomposition into sub-lemmas before attempting main proof
3. `change` to normalize expressions before `split`
4. `mod_cast` for Fin/Nat coercion before `omega`
5. Explicit `@` for implicit-heavy API calls

***

## 4. Failed Targets

| Target | Time Invested | Root Cause | Effort to Fix |
|--------|--------------|------------|---------------|
| hCore (Basic L308) | 5.9h (10 iters) | Missing hyperplane separation / Farkas' lemma | 100–150 lines |
| man_optimal (GaleShapley L116/L117) | ~24h across 3 sessions | Missing rural hospitals theorem | 80–120 lines |
| woman_pessimal (GaleShapley L146) | — | Depends on man_optimal + lattice duality | 40–60 lines (after man_optimal) |
| meetSpouse "different women" (Lattice L324/L387) | ~3h | Needs rural hospitals or lattice argument | 60–80 lines per case |
| doctor_optimal (Lattice L727) | — | Man-optimality rephrased as ManLE | 20–30 lines (after man_optimal) |

**Director (GPT-5.5) confirmation:** The missing piece is mathematical formalization, not search depth. The prover architecture functions correctly but cannot invent new theorems.

***

## 5. Prover Architecture Evolution

| Fix | Date | PR | Description |
|-----|------|-----|-------------|
| **DirectorAgent** | 2026-05-09 | — | Opus 4.7 escalation agent for hard targets |
| **Director finalize** | 2026-05-15 | #1129 | Reference docs injection, wall-clock trigger |
| **KB v3→v4** | 2026-05-15 | — | 13 new entries from postmortem, JSONL mining |
| **F6** | 2026-05-15 | #1134 | Already-solved fast-path, `--director-provider` CLI |
| **F7** | 2026-05-15 | #1135 | Wire F1 escalation directly to Director |
| **F8** | 2026-05-15 | — | `total_fails` trigger — stop after N consecutive build failures |
| **F9** | 2026-05-17 | #1227 | Gate `mark_sorry_intractable` behind Director consultation |
| **F10** | 2026-05-17 | — | Critical verifier bug fix (lake config error ≠ build failure) |
| **F11** | 2026-05-17 | #1231 | SearchAgent loop detection for sterile queries |
| **B3** | 2026-05-18 | #1225 | Constructive existential heuristic (regex parse ∃ goals → scan constructors) |
| **Verify write-back** | 2026-06-23 | — | `lean_utils.verify_sorry_replacement` : `is_success` conditionné au rebuild réel sans erreur + sans sorry implicite + baisse stricte du compte ; `persist_on_success` restaure l'original sinon |
| **FX-1** | 2026-07-02 | — | tools.py wrapper `verify_sorry_replacement` : succès = compile **ET** baisse du compte sorry (avant : probe-only, `tactic=sorry` → success=True) |
| **FX-2** | 2026-07-02 | — | agents.py : `search_leanexplore` enregistré seulement si le client lean-explore est disponible (16 appels no-op observés par run sinon) |
| **FX-3** | 2026-07-02 | — | run_prover_bg.py : verdict canonique `result_kind` dans le summary (sorry_decreased / structural_only / no_progress / crashed / already_solved) |

### Itération forensic 2026-07-02 (ping-pong #1453)

Analyse forensic de 8 traces (02/06–23/06 : coneSteer, Lattice, Hashlife L849/L231, Basic L224, BONDAREVA, SHAPLEY) confrontée au code courant **avant** patch (G.1) :

- **Déjà corrigé, ne pas re-patcher** : le TOP-1 forensic (gate de vérification laxiste) visait des traces **antérieures** au fix write-back du 2026-06-23 — `lean_utils.verify_sorry_replacement` + le VerifyExecutor de workflow.py sont déjà sains. Idem F1/F8/B2c (escalade Director sur échecs de build consécutifs / wall-clock / compteur cumulatif) : déjà dans workflow.py. Le succès-sur-augmentation-de-sorry est un choix P4 délibéré (#1483, décomposition).
- **Réellement ouvert, patché (FX-1..FX-3)** : le wrapper tools.py côté TacticAgent retournait un succès probe-only (une tactique qui *est* un sorry compilait donc « réussissait ») ; `search_leanexplore` était enregistré même sans client installé ; le verdict d'un run était éparpillé sur 4 champs (`result.status`, `sorry_delta`, `structural_progress`, `error`), chaque consommateur re-dérivait le sien.
- **Validation** : 75/75 `MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/tests/test_prover_guards.py` (env `coursia-ml-training`) + import smoke des 3 modules.

Leçon de méthode : un rapport forensic sur traces datées se relit **contre le code courant** avant d'agir — ici 2 des 3 recommandations TOP étaient déjà résolues, le patch set réel s'est réduit aux 3 écarts ci-dessus.

**Pathologie nouvelle observée le même jour (run Lidman L39)** : élimination de sorry par **données fabriquées derrière un invariant trivial**. Le prover a remplacé `diagram := sorry` par un PD-code plausible étiqueté « Reference: KnotInfo » — mais le code ne correspondait PAS à l'entrée KnotInfo réelle de 11n_102 (seul 1 tuple sur 11 en était une rotation). Comme `KnotDiagram.hwell : True` (placeholder Phase 2), le build passe quelle que soit la donnée : le gate build+compte-sorry est structurellement aveugle à l'hallucination de données. Contre-mesures : (a) G.1 côté récolte — toute donnée « citée d'une source » se re-vérifie contre la source avant PR (fait ici : PD-code corrigé depuis knotinfo.org) ; (b) le vrai fix est le prédicat de bonne-formation Phase 2 (chaque label d'arête apparaît exactement 2×), qui aurait rejeté... non, qui ne suffirait PAS (un code cohérent peut rester le mauvais nœud) — seule la vérification contre la source fait foi pour la *donnée*, le prédicat n'attrape que la malformation.

### Itération forensic 2026-07-19/20 (survey #7477, ping-pong #1453)

Forensic systématique de 34 traces `agent_tests/prover/traces/*_result.json` + spans OTel `*.spans.jsonl`, croisée avec un **run SOTA live** (glm-5.2 workhorse + gpt-5.6-sol frontier) lancé sur DEMO 62 (Hashlife P4 bras NE, `HashlifeCorrectness.lean:3193`). Conclusion principale : l'échec baseline (8→8, 654 s `no_progress`) **n'est pas un mur de capacité du modèle** mais des bugs d'orchestration. Le run SOTA le confirme : gpt-5.6-sol a trouvé l'approche correcte (instantier `hashlife_correct` pour le supercell NE), réduit 8→7, puis est tombé sur le **mur de 200 000 heartbeats** — preuve-engineering (P5), pas raisonnement.

**6 pathologies identifiées, toutes résolues (8 PRs merged 19-20/07)** :

| Patho | Fix | PR | Verdict |
|-------|-----|----|---------|
| **P1** deadline cumulée par appel chat (timeout=240 × max_retries=4 = 1200 s/appel ; `[ERROR] invoke_agent 2299.7 s`) | P1a : plafonner `max_retries` du provider `local` ; P1b : timeout typé + `HANG_PRONE_PROVIDERS`, `_is_transient_error` n'expire pas les timeouts | #7482 (P1a), #7532 (P1b) | MERGED |
| **P2** cohérence launcher/cible + scoring `correctly_refused` (la cible L2970 était marquée `DO NOT TARGET` ; refus correct scoré `no_progress`) | P2a : `result_kind: correctly_refused` distinct de `no_progress` ; P2b : guard launcher `DO_NOT_TARGET` (`run_prover_bg.py`) | #7500 (P2a), #7488 (P2b) | MERGED |
| **P3** régression nette sur décomposition (L2551 4→8 scoré `structural_progress`, trompeur) | classifier terminal : `final_sorry > original_sorry` sans sub-sorry vérifié → `decomposition_regression` | #7571 | MERGED |
| **P4** faux-négatif L1 (`level_1_build` disagree avec `error_count` regex → revert aveugle) | contrat `: error:` comme signal **primaire**, `level_1_build` démote en cross-check secondaire | #7533 | MERGED |
| **P5** budget heartbeat (200 000 whnf blowup rend les tactiques correctes inaborddables) | `result_kind: heartbeat_budget_exceeded` typé (parse `maximum number of heartbeats ... has been reached`) | #7548 (P5a) | MERGED |
| **P6** audit routing per-agent (Search/Critic doivent router vers `zai`) | config hygiene : route workhorses Search/Critic/Diagnosis vers `zai`, preserve `_stamp_provider` | #7572 | MERGED |

**Classifier canonique `_derive_result_kind`** (`run_prover_bg.py`) — union des 9 verdicts post-P1-P6, rankés par action coordinateur :
`sorry_decreased > structural_only > correctly_refused > heartbeat_budget_exceeded > decomposition_regression > intractable > provider_outage > crashed > no_progress`. HARD invariant : les result_kinds coexistent, 0 clobber.

**Validation G.1** : chaque PR pytest + ast/exec isolé sur `_derive_result_kind` (14/14 branches + invariant sibling-coexistence). Classifier suite 45/45 PASS, 0 régression.

**Leçon de méthode (ai-01 c.712)** : « capabilité X absente » se grep dans le fichier qui l'**INTÈGRE** réellement, pas un voisin homonyme (P2b : `launcher.py` au lieu de `run_prover_bg.py` → greenlight erroné corrigé firsthand par le worker).

**Résiduel** : la cible BG suivante est `p4_nw_supercell_agree` L2910 (bras NW supercell, whnf-hard). Launch différé : `miniforge3` conda WSL cassé (`cannot execute: required file not found`) → env `epita_symbolic_ai` inaccessible. Repair conda WSL = prérequis ai-01 avant prochaine passe BG. Pas de fake-launch.

### Itération calibration 2026-09-19 (po-2024, gradient DEMOS 39-52 post-#13907)

Première exécution du gradient calibration Conway sur une lane **sans clés externes** (po-2024 : ni `ZAI_API_KEY` ni `OPENROUTER_API_KEY` ; provider local = Ollama qwen2.5:7b sur `:11434`). Cibles : 45 (Doomsday easy), 41 (Nim medium), 52 (LAS hard), 8 itérations chacune. Cinq findings :

| # | Finding | Mesure | Décision |
|---|---------|--------|----------|
| **C1** | **Misroute topologique silencieux** : `--provider local` ne couvre que reasoning/fast — Coordinator/Tactic gardent leur défaut `openrouter` (provers.py) et Search/Critic partent sur `zai` via p6_routing. Sur lane sans clés : 3×401 → `provider_outage_breaker` en <60 s, **après** stub de la cible et prise du tree lock. | Passes 1 : 3 runs morts à `attempts=0`, exit « provider_outage » | **Fix fail-fast** : gate des credentials dans `run_prover_bg.py` (exit 5, `[BG] PROVIDER_GATE` par rôle + var d'env), AVANT lock/stub. Reproduit + validé dans les deux sens (keyless → 4 rôles nommés, exit 5, cible intacte ; all-local → gate franchi, lock+stub+workflow). |
| **C2** | **Cycle de vie #13907 validé de bout en bout sur cibles réelles** : `CALIBRATION_STUB` → `PRE_FILE_SORRY_COUNT 1` (≠ `already_solved`) → run → `CALIBRATION_RESTORE`, arbre git propre après chaque passe (y compris sur échec/timeout). | 6 runs (2 passes × 3 demos), 0 divergence | Le gradient est désormais **jouable tel quel** — la valeur diagnostique annoncée par le body #1453 est récoltable. |
| **C3** | **Profil freeze-loop du 7B local** : TacticAgent (qwen2.5:7b) émet ses tool-calls en **prose** (JSON fencé en réponse finale) au lieu du canal tools ; le harness lui renvoie son propre texte en `[receive]` → boucle d'auto-écho. `empty_response_guard` + `freeze_loop_guard` (×6, `consecutive_no_tool_call` 3→6) fonctionnent comme conçus mais consument **tout le budget d'itérations** avant `iteration_cap`. `RESULT_ATTEMPTS 0` sur 8/8 itérations × 3 demos (114-193 s). | Passe 2 : 3 runs complets, sorry 1→1 | Les guards P1-P6 tiennent ; un `result_kind: freeze_loop` typé (terminaison anticipée après N détections au lieu de brûler le budget) est un candidat d'amélioration — non livré cette passe. |
| **C4** | **Leftovers d'exécution** : `_GoalExtract.lean` (sonde GoalExtract) et `Nim.lean.<rand>.sandbox` (sandbox compile) restent sur disque dans `conway_lean/Conway/` après les runs. | 2 fichiers untracked constatés, nettoyés à la main | Candidat nettoyage en `finally` au côté du restore — non livré cette passe. |
| **C5** | **Localisation réelle des traces** : `prover/baselines/traces/` (events `multi_*.json` + spans `*.spans.jsonl`), **pas** `agent_tests/prover/traces/` ni `agent_tests/traces/`. | `ls` des trois répertoires | Correction factuelle du body #1453 (« zéro fichier de trace sous agent_tests/prover/traces » — vrai, mais le répertoire vivant est ailleurs ; machine-local confirmé). |

**Limite déclarée** : passe 2 exécutée sur qwen2.5:7b (classe smoke) — les verdicts C1/C2/C4/C5 sont indépendants du modèle ; le profil C3 est **spécifique au 7B** et devra être re-mesuré avec le provider glm (clé `ZAI_API_KEY` demandée à ai-01 par DM privé, msg-20260919T062157-n3cq5q).

### Dual-Track Workflow (established May 11)

1. **ORIENT** — Identify target, check HONEST_SORRIES registry
2. **LAUNCH BG** — Run prover in background
3. **WORK OTHER** — Immediately continue with dispatched tasks (2 tracks minimum, rule G.5)
4. **REVIEW** — Check traces at intervals (not event-by-event)
5. **ITERATE** — Improve based on postmortem

***

## 6. Statistics

- **Prover-related commits:** 47
- **Proofs proved by prover:** 4 (hP_conv, hP_closed, hP_nonempty, hK_empty)
- **Proofs proved manually (agent-guided):** 15+ (including all GS invariants, lattice, Bondareva forward/backward)
- **Prover infrastructure iterations:** 7 (F6–F11, B3)
- **Remaining sorrys:** 6 (5 rural hospitals cluster + 1 Bondareva hCore)
- **Prover history files:** JSON files in `agent_tests/prover/`

***

## 7. Files

- **Prover source:** `MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/` (agents.py, workflow.py, tools.py, provers.py, run_prover_bg.py, config.py, state.py, forensic_guards.py)
- **Knowledge base:** `prover/proof_knowledge.json`
- **History files:** `agent_tests/prover/*.json`
- **Intractable diagnosis:** `docs/archive/lean-intractable-diagnosis/stable-marriage.md`
- **CI workflow:** `.github/workflows/lean-game-theory.yml`
