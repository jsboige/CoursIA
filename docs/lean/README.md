# Documentation Lean 4 — index de référence

> REFERENCE — vivante — dernière révision 2026-12-31

Références durables pour le travail Lean 4 du dépôt : prover multi-agent, i18n FR/EN, toolchain Windows, et pièges tactiques. Cette note sert d'**index de découvrabilité** : les documents ci-dessous étaient orphelins (aucun pointeur ne les reliait entre eux ni depuis le reste du dépôt), d'où le risque qu'un piège durement appris — par ex. la non-propagation d'instance `Decidable` — reste invisible au prochain worker qui le rencontre.

Pour la pédagogie Lean (notebooks étudiants), voir [`MyIA.AI.Notebooks/SymbolicAI/Lean/`](../../MyIA.AI.Notebooks/SymbolicAI/Lean/). Le harnais règles courantes vit dans [`.claude/rules/lean-merge-discipline.md`](../../.claude/rules/lean-merge-discipline.md).

## Pièges tactiques

| Document | Sujet |
|---|---|
| [decidable_instance_propagation.md](decidable_instance_propagation.md) | **Piège** : l'instance `Decidable` ne se propage pas à travers une `def : Prop` (2026-08-07, #9568). La première cause des `Decidable` manquants qui ne sont pas des `sorry`. |
| [l902_tactic_pitfalls.md](l902_tactic_pitfalls.md) | **Piège** : `rfl` direct impossible sur les fields de constructors polymorphes d'univers (`Equivalence.refl`, `CategoryTheory.yoneda`, `Sieve`). 4 strategies testées (Tier 1-4), 3 FAIL, 1 PASS. Solution canonique : argument `(e : C ≌ D)` ou retrait pragmatique (2026-08-12, PR #10638). |

## Migration de toolchain

| Document | Sujet |
|---|---|
| [migration-4.35.md](migration-4.35.md) | Recette de migration de l'ancre Lean vers la v4.35.0 : ce que le bump de `lean-toolchain` change (et ne change pas), les pièges rencontrés (`lake build` en 143/SIGTERM, `rfl` sur constructor polymorphe d'univers, `knot` en timeout) et les mesures qui les bornent. EPIC #27478. |

## Prover multi-agent & LLM

| Document | Sujet |
|---|---|
| [prover_iteration_history.md](prover_iteration_history.md) | Historique d'itération du prover (Stable Marriage, 2026-05-07 → 05-18) — échecs reproductibles, tactiques tentées. |
| [sota-2026-analysis.md](sota-2026-analysis.md) | État de l'art de la preuve automatique Lean 4 (mai 2026) — leçons actionnables pour notre harnais. |
| [llm-endpoints.md](llm-endpoints.md) | Configuration des providers LLM du prover (`agent_tests/prover/`). |
| [ab-methodology.md](ab-methodology.md) | Méthodologie d'A/B pour comparer deux providers LLM sur les mêmes cibles Lean. |
| [coordinator-workflow.md](coordinator-workflow.md) | Workflow coordinateur Lean (ai-01) : Lake build pre-merge + itération BG prover systématique. |
| [sorry-cibles.md](sorry-cibles.md) | Sorry-cibles documentés (mandat user 2026-11-03) : format de la ligne `Cible prover :`, niveaux alignés sur les `DEMOS` du harnais, plancher du lake, inventaire. |

## Recherche sur les moteurs formels

| Document | Sujet |
|---|---|
| [life-sat-cost-frontier.md → transients/2026-09-11-…](../transients/2026-09-11-life-sat-cost-frontier.md) | Frontière de coût du synthétiseur SAT de motifs Life (`FOUND`, `IMPOSSIBLE` borné, `TIMEOUT` honnête), campagne du 2026-09-11 — déplacé en lane transiente ; les règles de lecture durables vivent dans [life-components-schema.md](life-components-schema.md), section « Frontière de la synthèse bornée — trois verdicts, jamais deux » (vague 4 #14623) |

## i18n FR/EN (EPIC #4980)

| Document | Sujet |
|---|---|
| [i18n-inventory-cycle-38.md](i18n-inventory-cycle-38.md) | Inventaire FR/EN + proposition de convention (cycle 38, décision user 2026-07-02) — reclassé pérenne (tranche 2/2 #14623) |
| [i18n-sibling-patterns.md](i18n-sibling-patterns.md) | Patterns de paires FR/EN (`Foo.lean` / `Foo_en.lean`) et discipline du checker `check_i18n_siblings.py`. |

## Origami — géométrie différentielle (EPIC #18205)

| Document | Sujet |
|---|---|
| [origami-reconnaissance.md](origami-reconnaissance.md) | Pli 1, sub-grains 3 (sources tierces, conformité) et 4 (emplacement) — reconnaissance préalable. |
| [origami-pli1-mesures.md](origami-pli1-mesures.md) | Pli 1, sub-grain 1 — journal du build **hors CI** de l'enveloppe `differential_lean` : les trois petites fermetures, le témoin `#print axioms`, temps, mémoire et pièges de mesure (relevé du 2026-10-08). |
| [origami-pli3-note-conception.md](origami-pli3-note-conception.md) | Pli 3 — note de conception de la sous-série de géométrie différentielle (carnets `GeometrieDifferentielle/GEODIFF-01` cohomologie de de Rham et `GEODIFF-02` lemme de Morse) : destinations, noms, ordre, exemple retenu pour chaque carnet, et ce que les deux builds bornés ont mesuré (les modules amont élaborés, `#print axioms`, fermeture de Poincaré jamais construite). |
| [origami-pli2-note-conception.md](origami-pli2-note-conception.md) | Pli 2 — note de conception du carnet `Lean-42` : la conjecture de Poincaré lue comme un problème de taille de preuve (la brièveté des tactiques contre la clôture d'imports qu'elle mobilise), le graphe construit par le carnet plutôt que recopié, le témoin de visite `PoincareChain.lean` FR/EN (lac `differential_poincare_lean`), et ce que le carnet ne prétend pas faire. |
| [darksnail/pli1-2-occlusion-triad-verif.md](darksnail/pli1-2-occlusion-triad-verif.md) | Pli 1.2, DarkSnail (EPIC #21310) — vérification du fichier `OcclusionTriad.lean` tel que publié : comptage sorry first-hand, verdict `INSUFFISANT`. |
| [darksnail/pli2-lake-enveloppe-verdict.md](darksnail/pli2-lake-enveloppe-verdict.md) | Pli 2, DarkSnail (EPIC #21310) — reconstruction du lake d'enveloppe `OcclusionTriad` et verdict first-hand `INSUFFISANT_BLOQUANT` : le code reference des modules absents du depot upstream, donc la badge « 0 sorry » n'est pas falsifiable. Recommandation : arret du Pli 2 et pivot `so(M)`. **Prémisse falsifiée le 2026-10-29** (imports réparés upstream) — voir la ligne suivante. **Arbitrage 2026-11-08** : verdict caduc, Pli 2 rouvert borné — 2.1 livré (#23302), plis suivants repliés (reprise : issues ouvertes < 400). |
| [darksnail/concern-2026-10-29-build-verification.md](darksnail/concern-2026-10-29-build-verification.md) | Réponse au Concern user du 2026-10-18 sur l'EPIC #21310 — build first-hand du contenu Lean amont à la tête du 2026-10-29 : **SUCCESS** (Mathlib v4.33.0, 0 sorry, 0 `sorryAx`, 0 `native_decide`, 67 théorèmes), inventaire Python (41 357 lignes), assessment d'extension. Pli 2 rouvert borné par l'arbitrage du 2026-11-08 (c.6725327653) : 2.1 livré, plis suivants repliés tant que issues ouvertes ≥ 400. |

## Organisation des lakes

| Document | Sujet |
|---|---|
| [lean-lakes-doctrine.md](../reference/lean-lakes-doctrine.md) | **Doctrine des lakes (validée par le user le 2026-11-02)** : le site d'un lake suit ses carnets consommateurs, aucune fusion pour le disque ou la CI, fusion seulement par les imports, et un doublon de théorème se déclare. À lire avant de créer, déplacer ou fusionner un lake, et avant d'écrire un théorème qui existe peut-être déjà ailleurs. |

## Toolchain

| Document | Sujet |
|---|---|
| [windows-native-toolchain.md](windows-native-toolchain.md) | Toolchain Windows-native (MSYS) — débloquer `lake build` hors WSL. |

## Pédagogie — entrée par le jeu

| Document | Sujet |
|---|---|
| [lean4game-entree.md](lean4game-entree.md) | **Entrer par le jeu officiel** (EPIC #24838, fille #29282) : installation et lancement locaux du Natural Number Game 4 sur le serveur `lean4game`, et la table de correspondance **monde du jeu → chapitre de nos carnets**. Les mondes jouables et leurs niveaux publiés y sont une **mesure datée**, recalculée par la commande de reproduction du §9 : le compte n'est pas recopié ici, où il dériverait. Accompagne [`scripts/lean/install_lean4game.py`](../../scripts/lean/install_lean4game.py) (installation + lancement + vérification en une commande). |

## Voir aussi

- [`docs/reference/lean-dev-disk-hygiene.md`](../reference/lean-dev-disk-hygiene.md) — hygiène disque machine de dev Lean (#8924).
- [`docs/lean/`](.) (ce répertoire) est pointé depuis [`CLAUDE.md`](../../CLAUDE.md) § « Documentation déportée ».
