import Sudoku.Basic
import Sudoku.Propagation
import Sudoku.ExactCover
import Sudoku.Certificate
import Sudoku.State
import Sudoku.Step
import Sudoku.Uniqueness
import Sudoku.Singles
import Sudoku.NakedSets
import Sudoku.HiddenSets
import Sudoku.LockedCandidates
import Sudoku.Wings
import Sudoku.Fish
import Sudoku.FinnedFish
import Sudoku.Chains
import Sudoku.CaseBounded
import Sudoku.TraceCheck
import Sudoku.Stalled
import Sudoku.StalledUnique

/-!
# Sudoku — soundness de la propagation + réduction exact-cover (Lean 4)

Formalisation de la **soundness des règles de propagation** d'un Sudoku (naked single,
hidden single) et de la **réduction Sudoku ⇔ couverture exacte** (Knuth), fondement
formel des solveurs enseignés dans la série `Sudoku` (backtracking, OR-Tools, .NET).
Voir issue #4055 (roadmap Lean #4038).

## Contenu
- `Sudoku.Basic` : structure de contraintes abstraite — `Scopes` (portées
  toutes-distinctes), `Solution`, `IsSolution`, `AllDistinctOn`, `IsPeer`, `PresentIn`.
  L'abstraction capture tout CSP « à portées toutes-distinctes » (le 9×9 est une
  instance, non un cas spécial).
- `Sudoku.Propagation` : la **clé de voûte** `peer_excludes_value` (une cellule
  affectée exclut sa valeur de ses paires) et les deux théorèmes de soundness
  `naked_single_sound` + `hidden_single_sound`, 0 `sorry`.
- `Sudoku.ExactCover` : la réduction Sudoku ⇔ couverture exacte (Knuth, encodage
  4 familles → 2 dans le cadre abstrait). Le théorème capstone `sudoku_iff_exact_cover`
  prouve l'**équivalence complète** : `solution_imp_exact_cover` (sens direct, via
  `toSelection` et le lemme de pleine maison `full_house_present`) +
  `exact_cover_imp_solution` (sens retour, via la construction inverse `fromSelection`),
  0 `sorry`.
- `Sudoku.Certificate` : les **certificats DLX concrets** vérifiés par le lake natif
  (issue #22375) — `sudokuScopes` (les 27 portées concrètes du 9×9), un checker
  calculable par étages `checkCertificate` (doublon brut, conflit de cellule,
  complétude, couverture exacte, respect des indices), et le pont de soundness
  `checkOk_isExactCover` : l'acceptation du checker entraîne `ExactCover.IsExactCover`
  puis `checkOk_givesSolution` extrait une vraie `Solution`, 0 `sorry`.
- `Sudoku.State` : les **états partiels** — `State` (une valeur ou `none` par
  cellule), `Compatible` et `CompatibleSolutions` (les solutions qui respectent les
  valeurs fixées), `HasUniqueSolution` (l'énoncé d'unicité `∃! σ`), `Candidate` (une
  valeur possible en une cellule libre) et `Extends` (une extension qui ne retire
  aucune valeur fixée), 0 `sorry`. Ces définitions portent l'énoncé du volet 4 de
  #29197.
- `Sudoku.Step` : les **étapes d'inférence justifiées** — `Board` (état + candidats),
  `Effect` (placement ou élimination) et son `apply`, `Justified` (placement **forcé**
  sur cellule vide, élimination **exclue**) et le théorème du volet 4 :
  `justified_preserves` — une étape justifiée **préserve exactement** l'ensemble des
  solutions compatibles (égalité, pas inclusion) — puis `traceJustified_preserves` par
  induction sur une trace, 0 `sorry`. Deux témoins bornent la prémisse : elle est
  satisfiable (`witness_place_fin_one`) et non gratuite
  (`witness_place_fin_two_not_justified`).
- `Sudoku.Uniqueness` : l'**unicité** — `UniqueSolution` et `UniqueExactCover`, et le
  lemme de transfert `unique_solution_iff_unique_exact_cover` sous l'hypothèse « pleine
  maison » (les deux sens lisibles séparément), avec un témoin de non-vacuité et un
  témoin négatif ; l'hypothèse y est bornée — nécessaire à l'existence
  (`card_le_of_isExactCover`, `not_exists_exactCover_of_card_lt`) et non retirable
  (`uniqueSolution_not_imp_uniqueExactCover`), 0 `sorry`. L'étude d'un checker d'arbre de réfutation conclut à un
  abandon motivé, dépendance T7 nommée (tranche T8 de #29197).
- `Sudoku.Singles` : les **deux singles reliés à l'état** — le jeu de candidats
  calculé par le code Python (`candidateBoard`), l'**hypothèse manquante**
  `CandidatesComplete` (le jeu de candidats ne perd aucune solution) et sa
  démonstration `candidateBoard_complete`, le pont `compatible_candidateBoard_iff`,
  puis les deux instances `naked_single_justified` et `hidden_single_justified` et
  leurs corollaires de préservation, 0 `sorry`. Sur le 9×9, `sudokuScopes_full_house`
  établit l'hypothèse de maison pleine et `hidden_single_justified_nine` en tire
  l'instance pour les 27 portées du Sudoku standard. Deux témoins négatifs montrent
  que les prémisses ne sont pas gratuites
  (`witness_naked_single_not_justified`, `witness_hidden_single_not_justified`).
- `Sudoku.NakedSets` : les **ensembles nus** (T5a de #29197) — la prémisse
  `NakedCombo` (`n` cellules libres d'une portée dont l'union des candidats compte
  `n` valeurs), le principe des tiroirs `NakedCombo.values_eq_image`, l'énoncé de la
  règle `naked_combo_elim_justified` et son corollaire `naked_combo_preserves`, puis
  les trois instances gelées dans `RULE_ORDER` : `naked_pair_elim_justified` (avec la
  prémisse du code, `NakedPair`), `naked_triple_elim_justified` et
  `naked_quad_elim_justified`, 0 `sorry`. Trois témoins bornent l'énoncé : la paire
  nue élimine une valeur encore candidate (`witness_naked_pair_fires`), la variante
  sans égalité des cardinaux est fausse
  (`counterexample_naked_combo_unbalanced`), et sans contrainte rien n'est justifié
  (`witness_naked_combo_not_justified`).
- `Sudoku.HiddenSets` : les **ensembles cachés** (T5b de #29197), la règle duale des
  ensembles nus — la prémisse `HiddenCombo` (`n` valeurs d'une portée dont les
  positions candidates sont confinées à `n` cellules libres), la prémisse de
  **présence** que la règle exige de plus (`hidden_present_of_full_house`), le cœur
  `HiddenCombo.values_eq_image`, l'énoncé `hidden_combo_elim_justified` et son
  corollaire `hidden_combo_preserves`, puis les trois instances `n = 2`, `3`, `4`
  (`hidden_pair_elim_justified`, `hidden_triple_elim_justified`,
  `hidden_quad_elim_justified`) et l'instance 9×9
  `hidden_combo_elim_justified_nine`, 0 `sorry`. Quatre témoins bornent l'énoncé :
  la paire cachée élimine une valeur encore candidate
  (`witness_hidden_pair_fires`), elle ne dit rien des cellules hors du combo
  (`witness_hidden_pair_outside_not_justified`) ni de la case du combo qui porte
  chaque valeur (`witness_hidden_pair_inside_not_justified`), et sans la maison
  pleine un vrai `HiddenCombo` justifie une élimination fausse
  (`counterexample_hidden_combo_without_presence`).
- `Sudoku.LockedCandidates` : les **candidats verrouillés** (T5c de #29197) — la
  prémisse `Locked` (les positions candidates d'une valeur dans une portée sont
  toutes confinées dans une seconde portée, et il y en a au moins une), la prémisse de
  **présence** héritée de l'ensemble caché (`hidden_present_of_full_house`), le cœur
  `Locked.cell_of`, l'énoncé `locked_elim_justified` et son corollaire
  `locked_preserves`, puis les deux instances gelées dans `RULE_ORDER`
  (`pointing_elim_justified`, `claiming_elim_justified`) — une seule preuve, lue dans
  les deux sens — et l'instance 9×9 `locked_elim_justified_nine`, 0 `sorry`. Les
  témoins bornent l'énoncé : le pointing et le claiming éliminent chacun une valeur
  encore candidate (`witness_pointing_fires`, `witness_claiming_fires`), la règle ne
  dit rien d'une position (`witness_pointing_spot_not_justified`), et trois variantes
  sont fausses — sans présence (`counterexample_locked_without_presence`), sans
  confinement (`counterexample_locked_without_confined`), sans position
  (`counterexample_locked_without_spot`).
- `Sudoku.Wings` : les **règles à aile** (T5e de #29197) — le motif `XYWing` (pivot à
  deux valeurs `{x, y}`, deux ailes paires du pivot à deux valeurs `{x, z}` et `{y, z}`)
  et le motif `XYZWing` (pivot à **trois** valeurs `{x, y, z}`), les énoncés
  `xy_wing_elim_justified` / `xyz_wing_elim_justified` et leurs corollaires de
  préservation, les prémisses de valeur étant énoncées **au niveau des solutions**
  (le plateau `candidateBoard` Lean est le plateau initial, il ne peut pas exprimer la
  grille de travail du solveur Python — les énoncés sont donc plus faibles que la règle
  Python, ce qui suffit pour la soundness), 0 `sorry`. Les témoins bornent l'énoncé :
  le motif XY déclenche bien l'élimination (`witness_xy_wing_fires`), de même le motif
  XYZ (`witness_xyz_wing_fires`), et la géométrie de la cible est indispensable — sans
  la seconde aile (`counterexample_xy_wing_target_blind_to_wing₂`) ni le pivot
  (`counterexample_xyz_wing_target_blind_to_pivot`) l'élimination n'est plus justifiée.
- `Sudoku.FinnedFish` : les **poissons à ailerons** (T5i de #31021) — la prémisse
  `FinnedFish` (bases disjointes, autant de couvertures que de bases, positions
  candidates et ailerons confinés dans un même bloc), le cœur
  `finned_elim_justified` (deux cas : un aileron porte la valeur, ou le principe
  des tiroirs remplit les couvertures), les instances `finned_x_wing_elim_justified`
  et `finned_swordfish_elim_justified`, l'instance 9×9
  `finned_elim_justified_nine`, 0 `sorry`. Les témoins bornent l'énoncé : l'X-Wing
  à ailerons élimine bien une valeur encore candidate
  (`witness_finned_x_wing_fires`), et cinq variantes sont fausses — sans `fins_mem`
  (`counterexample_finned_without_fins_mem`), sans égalité des cardinaux
  (`counterexample_finned_without_equal_card`), et cible aileron
  (`counterexample_finned_target_is_fin`), position
  (`counterexample_finned_target_is_spot`) ou hors du bloc
  (`counterexample_finned_target_outside_block`).
- `Sudoku.Chains` : les **règles de chaîne** (T5f de #29197) — la **liaison forte**
  (deux cases d'une portée, seules candidates d'une valeur qui doit y figurer : l'une
  ou l'autre la porte, jamais ensemble), la chaîne alternée `ChainS` (lien fort /
  paire) et son lemme d'extrémité `chainS_endpoint`, puis les cinq règles de la
  famille « chaîne » du solveur Python : `xchain_elim`, `skyscraper_elim`,
  `twostringkite_elim` (chaînes à trois maillons, prouvées par dichotomie),
  `remote_pairs` (chaîne bi-valeur, induction de parité) et `simple_coloring`
  (chemin de liens forts, alternance), chacune avec sa version `Justified`,
  0 `sorry`. Les témoins bornent l'énoncé : chaque règle s'applique sur un petit
  plateau (`witness_x_chain_fires`, `witness_skyscraper_fires`,
  `witness_two_string_kite_fires`, `witness_remote_pairs_fires`), et cinq
  contre-exemples montrent que les hypothèses structurelles ne sont pas gratuites
  (`witness_x_chain_not_justified`, `witness_skyscraper_not_justified`,
  `witness_two_string_kite_not_justified`, `witness_remote_pairs_not_justified`,
  `witness_coloring_not_justified`).
- `Sudoku.CaseBounded` : les **règles à cas borné** (T5g de #31021) — `xy_chain_elim`
  (chaîne XY par induction sur la dérivation, fermeture sur `z`), `w_wing_elim_justified`
  et `empty_rectangle_elim_justified` (prémisses au niveau des solutions, dichotomie),
  chacune avec sa version de préservation exacte, 0 `sorry`. Les témoins bornent
  l'énoncé : chaque règle déclenche bien son élimination (`witness_xy_chain_fires`,
  `witness_w_wing_fires`, `witness_empty_rectangle_fires`), et trois contre-exemples
  montrent que la géométrie de la cible est indispensable
  (`counterexample_xy_chain_target_blind_to_last`,
  `counterexample_w_wing_target_blind_to_wing₂`,
  `counterexample_empty_rectangle_pivot_blind_to_row`).
- `Sudoku.TraceCheck` : le **checker calculable des prémisses d'une étape et le rejeu
  d'une trace** (T6 de #29197) — la géométrie du 9×9 en portées indexées (`Scope9`),
  la paire et le candidat dérivés de l'état (`isPeer9`, `candB`) prouvés égaux aux
  prédicats abstraits, le certificat `StepCert` des quinze règles prouvées dans le
  lake et son prédicat `checkStep` (son acceptation prouve `Justified`), le rejeu
  `checkTrace` (une trace acceptée est `TraceJustified` et préserve exactement les
  solutions compatibles), 0 `sorry`. Quatre témoins sont décidés par le noyau : la
  trace réelle de 52 pas d'une grille d'Easy51 est acceptée (`trace_corpus_acceptee`),
  sa grille rejouée est complète (`trace_corpus_complete`), et deux traces fausses
  sont rejetées (`trace_faussee_valeur`, `trace_faussee_portee`).
- `Sudoku.Stalled` : le **témoin d'un état où les règles s'arrêtent** (T7 de #29197) —
  une seule portée de deux cellules, l'état vide : deux solutions compatibles
  distinctes (`stalled_two_solutions`), aucun effet `Justified`, ni placement ni
  élimination (`stalled_system_stops`, `stalled_no_place`, `stalled_no_elim`), huit
  enveloppes `stalled_no_*` qui réfutent les prémisses des quinze règles comptées par
  `rule_class_coverage.py`, et `stalled_not_unique`. Limite assumée : le témoin a deux
  solutions, la question d'un arrêt sur un état à solution unique reste ouverte.
- `Sudoku.StalledUnique` : l'instance **non dégénérée** de T7 étape 2 — un état 9×9
  réel (23 cases libres, 48 candidats) dont la solution témoin est vérifiée
  compatible, et dont le noyau **refuse** les prémisses du naked single et du hidden
  single (`stalledUnique_no_naked_single`, `stalledUnique_no_hidden_single`,
  `stalledUnique_singles_stop`) ; l'unicité de la solution est certifiée par l'organe
  `scripts/stalled_unique_witness.py`, pas prouvée en Lean.

## Statut
- Prouvé sans `sorry` : (1) la soundness des règles naked/hidden single (clé de
  voûte `peer_excludes_value`, la propagation ne retire aucune solution valide) ;
  (2) l'**équivalence complète** Sudoku ⇔ couverture exacte — `(∃ σ, IsSolution
  scopes σ) ↔ (∃ sel, IsExactCover sel scopes)` sous l'hypothèse « pleine maison »
  (satisfaite par le 9×9 où chaque portée a 9 cellules pour 9 valeurs), en deux
  temps : sens direct `solution_imp_exact_cover` + sens retour
  `exact_cover_imp_solution` ; (3) le **transfert d'unicité**
  `unique_solution_iff_unique_exact_cover` — unicité de solution et unicité de
  couverture exacte sont la même propriété, toujours sous « pleine maison » ;
  (4) un **témoin d'arrêt** — un état qui garde des solutions compatibles alors
  qu'aucun effet n'y est justifié (`stalled_system_stops`).
- Axiomes : trio standard du noyau Lean 4 (`propext`, `Classical.choice`,
  `Quot.sound`) — `Classical.choice` intervient pour la construction non
  constructive `fromSelection` (extraire un témoin par cellule depuis l'`∃!` de
  couverture). Aucun axiome ad hoc.
- Hors scope : le résultat « 17 indices minimum » (calcul massif, non formalisable).

## Référence croisée
- Série `Sudoku` (C#/.NET + Python) : les solveurs backtracking/OR-Tools/Infer.NET
  dont ce lake fonde formellement l'étape de propagation.
- #2978 (Sudoku comme regex symbolique) : angle Lean = `finiteness-derivatives`
  (terminaison de reconnaisseur), **sans chevauchement** avec la propagation/exact-cover
  formalisés ici (coordination vérifiée).
-/
