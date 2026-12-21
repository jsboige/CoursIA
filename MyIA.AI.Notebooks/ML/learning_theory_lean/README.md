# learning_theory_lean — Learning theory (Perceptron / Novikoff + PAC / Valiant + GradientFlow + EffectiveTheory + MathUniverse + Renaming + Generators + MutualGen / Tegmark MUH), Lean 4

Lake Lean 4 (Mathlib) à la racine de la série **ML**, mutualisant des résultats
fondamentaux de **théorie de l'apprentissage** sous un même umbrella généraliste
(cf `decision_theory_lean` qui co-localise Gittins + Utility + Coherence) :

1. **Module `Perceptron`** — convergence du Perceptron (théorème de Novikoff,
   1962) : pour des données linéairement séparables de marge `γ > 0` et de rayon
   `R`, l'algorithme effectue au plus `(R/γ)²` mises à jour avant de trouver un
   classifieur correct. Le sous-module `Tightness` montre en outre que cette borne
   est **serrée** (atteinte avec égalité par un témoin concret sur `ℂ`).
2. **Module `PacLearning`** — théorie PAC (Valiant, 1984) : cadre de la
   **généralisation** — *quand* une hypothèse bien classée sur l'échantillon
   généralise-t-elle, et avec *combien d'exemples* ? Le module pose le modèle
   (distribution, erreur vraie `trueError`, erreur empirique `empError`) et livre
   la chaîne complète de la **borne de complexité d'échantillon** classe finie
   `m ≥ (1/ε)(ln|H| + ln(1/δ))` (concentration de Hoeffding pour Bernoulli + union
   bound, `PacFiniteBound.lean`) ainsi que la **borne de généralisation
   agnostic** (`Agnostic.lean`, itération 2) — toutes deux **0-sorry**.
3. **Module `GradientFlow`** — digestion #13106 (forme formalisation) :
   mécanique du **gradient profond** du notebook
   `CV-02-ConvNet-Profonde-Residuelles-Python`. Si chaque bloc contracte la dérivée
   (`|f'_k| ≤ c`), une pile *plain* voit sa dérivée bornée par `c ^ n`
   (évanouissement exponentiel, ancre `0,4 ^ 20 < 1e-7`) tandis qu'une pile de
   blocs *résiduels* `h ↦ h + f h` la voit **minorée** par `(1-c) ^ n` (survie,
   ancre `3e-5 < 0,6 ^ 20`) — le raccourci identité (He et al. 2015) rend
   géométriquement improbable ce que la pile plain tue géométriquement.
4. **Module `EffectiveTheory`** — digestion #16741/arc B (issue #16752) :
   théorie effective de la représentation (corpus Tegmark R02/R06/R10) —
   R02 *Grokking* : δ-parallélogrammes (Déf. 1), Prop. 1 (perte nulle ⟹
   `i + j = m + n`), Prop. 2 (décodeur injectif ⟹ formation) et les deux
   identités de l'appendice F portant les lois de conservation
   `C = Σ E k` / `Z₀ = Σ E k²` ; R06 *GenEFT* : Théorème 1 (décodeur
   injectif ⟹ clustering par classe) + quantité conservée hyperbolique
   `C = a₂²/(2η_A) − c²/η_x` (`dC/dt = 0`, preuve calculatoire) +
   contenu informationnel `b = log₂(n!/|Aut G|)` (ancres : groupe trivial
   `b = 0`, groupe à deux éléments `b = 1`) + **Statics sur graphes**
   (Section III : re-labellage par `Equiv.Perm (Fin n)`, pont
   `mem_aut_iff` stabilisateur = automorphismes, orbit-stabilizer
   `card_orbit_mul_card_aut` `|orbite|·|Aut G| = n!`, longueur de
   description `descLength`/`descLength_eq` `b = log₂(n!/|Aut G|)`) +
   **Eq. 16** `rel_eqn_autonomous` (forçage common-mode s'annule dans
   `x₁ − x₂` : séparation autonome) — migrés du module dissous
   `GenEFT.lean` (#17480) ; R10 *circle of days* : la
   représentation de `C₇ = ZMod 7` (`rotation_cyclicSeven`) est
   **irréductible** (`circleOfDays_irreducible` — aucune droite stable, le
   discriminant `4(cos²(2π/7) − 1) < 0` exclut toute valeur propre
   réelle). S'y ajoute le module frère **`GrokkingLemmas`** (recadrage
   #16752) : conservation de `C` le long du flot de `ℓ₀` sans hypothèse,
   invariance de l'hyperplan centré le long du flot effectif, lemmes
   génériques de calcul différentiel.
5. **Module `MathUniverse`** — digestion #16741/arc B (issue #16753) : l'**Annexe A**
   de R16, *The Mathematical Universe* (Tegmark, arXiv:0704.0646) — la définition
   opérationnelle d'une **structure mathématique** sur laquelle repose l'hypothèse
   de l'univers mathématique (MUH) : des entités (un type fini) et une
   **signature** `σ : Fin n → ℕ` donnant l'arité de chacune des `n` relations,
   chaque relation étant un prédicat **décidable** — une structure finie se
   spécifie par ses tableaux, et un tableau fini se parcourt entièrement. Trois
   apports : **`aut`** — les bijections préservant chaque relation forment un
   sous-groupe de `Equiv.Perm` (le « easy to see » de l'Annexe A), avec le témoin
   concret `aut_bool8_trivial` (le groupe d'automorphismes de l'algèbre de Boole
   à deux éléments est **trivial** — ancre déjà mobilisée par
   `EffectiveTheory.InfoBits`) ; **`EquivStruct`** et son instance `Decidable` —
   le « simple halting algorithm » qui décide si deux définitions finies sont
   équivalentes, rendu par **énumération exhaustive des tableaux**
   (« l'énumération des tableaux » du papier : `decide` **est** l'algorithme) ; et
   les exemples du **§A.2** : **C₂** (table d'addition de Z/2), **C₃** (Z/3), et
   l'**algèbre de Boole à deux éléments** — les huit relations F, T, ¬, ∧, ∨, ⇒, ⇔, |
   de l'équation **(A1)** — générée par **NAND seul** (équation **A2**) : les sept
   formules de composition du papier (`nand_false`, `nand_true`, `nand_not`,
   `nand_and`, `nand_or`, `nand_implies`, `nand_iff`), puis
   `equivStruct_bool8_nand8` (le témoin est l'identité), et la confirmation par
   l'algorithme de décision lui-même, à qui le témoin n'est **pas** donné.
6. **Module `Renaming`** — tranche 2 de l'issue #16753 : l'équivalence de
   structures **sous renommage**, ce que le §III de R16 appelle le
   *baggage* — les noms des entités ne font pas partie de la structure.
   Quatre volets : **`EquivStruct` est une équivalence** à travers les types
   porteurs (`equivStruct_refl`/`_symm`/`_trans`) ; **invariants** —
   équipotence des porteurs (`equivStruct_card_eq`, d'où C₂ ≇ C₃) et taille
   de chaque tableau préservée (`equivStruct_rel_card` via `relFinset` :
   C₃ ≇ point3, 9 contre 1 ; C₂ ≇ diag2, 4 contre 2) ; **renommage =
   énumération de permutations** (`equivStruct_iff_perm` : `m!` candidats
   et non `m^m`) ; **torseur des renommages sous Aut(S)** — deux
   isomorphismes diffèrent d'un automorphisme (`iso_symm_mul_aut`), Aut(S)
   agit à droite (`iso_mul_aut`), l'appartenance à Aut se transporte par
   conjugaison (`mem_aut_conj_iff`), corollaire `aut_trivial_of_equiv_bool8`
   : toute structure équivalente à l'algèbre de Boole à deux éléments a un
   groupe d'automorphismes trivial — le pont vers
   `EffectiveTheory.InfoBits` (`b = log₂(n!/|Aut G|)` est un invariant du
   renommage). Les discriminations sont confirmées par le noyau
   (`decide +kernel`, sans témoin fourni).
7. **Module `Generators`** — suite de #16753 : le critère « générateurs +
   composition » que `MathUniverse` laissait en exhibition concrète (sept
   lemmes ponctuels) est **réifié** — une syntaxe de termes `Term ν` sur un
   générateur binaire, une évaluation `Term.eval`, un prédicat `Generates`,
   et l'équation **(A2) comme donnée** : les huit termes `termA2` dont
   l'évaluation redonne les huit opérations de (A1), avec le pont prouvé vers
   les tables des deux structures (`relA1_iff_generated`,
   `relA2_iff_generated`) et le corollaire « les deux définitions se génèrent
   l'une l'autre » (`relA1_iff_relA2`).
8. **Module `MutualGen`** — digestion #16741/arc B (issue #16753, tranche 4) : la
   **génération mutuelle générale** du §A.2 de l'Annexe A — « two structure
   definitions are equivalent if they generate each other ». Le terme `TermSig`
   porte une **signature quelconque** `σ : Fin n → ℕ` (`n` symboles d'arités
   `σ i` — le tuple d'arité quelconque, multi-générateurs), et le théorème
   `mutual_gen_iff` établit que deux familles de générateurs qui se définissent
   l'une l'autre engendrent **exactement les mêmes fonctions**, de toute arité —
   par double substitution de termes (`translate`), le lemme moteur
   (`eval_subst`, `eval_translate`) étant l'« easy to see » du papier rendu
   précis. Témoins au noyau (`decide`) : une fonction d'arité 3 engendrée par le
   seul NAND binaire, et la signature à deux symboles (¬ unaire, ∧ binaire)
   engendrant ∨ par De Morgan.

C'est le **premier lake Lean de la série ML** (aucun lake Lean en ML auparavant,
roadmap #4038 Tier 2). La preuve de Novikoff est **géométrique élémentaire** :
deux inégalités de croissance du vecteur de poids `wₖ`, combinées par
Cauchy–Schwarz, donnent la borne. Les deux modules sont **entièrement 0-sorry**
sur leur périmètre prouvé : le module `Perceptron` est complet (Novikoff +
serrage `Tightness`) ; le module `PacLearning` livre la chaîne complète —
modèle (`Data`), échantillonnage (`Sample`/`SampleExpect`), concentration
(`Concentration` Markov + `MGF`/`BernoulliMGF`/`Hoeffding`), union bound
(`UnionBound`), concentration uniforme (`UniformConcentration`), puis les deux
bornes phares **0-sorry** : `PacFiniteBound` (Valiant classe finie,
`m ≥ (1/ε)(ln|H| + ln(1/δ))`) et `Agnostic` (généralisation agnostic itération 2,
argument ERM dans `ERM`).

## Comment lire ce README — trois questions derrière une courbe d’apprentissage

| Observation dans le carnet | Ce qu’on y apprend | Hypothèse à retrouver dans la preuve |
|---|---|---|
| Le [perceptron](../DataScienceWithAgents/02-ML-Cours/2.8d-Lean-Novikoff-Convergence.ipynb) cesse de se tromper sur les exemples présentés. | Borner le nombre de corrections avant stabilisation. | Un séparateur de marge strictement positive et un rayon borné. |
| Une [hypothèse compatible](../ApprentissageSymbolique/SL-01b-LogicalLearning-Lean.ipynb) explique les exemples reçus. | Distinguer erreur observée et erreur sous la loi des exemples à venir. | Le cadre fini et le mécanisme de tirage retenus dans le modèle PAC. |
| Le gradient traverse plusieurs couches. | Comparer ce qui se compose dans une chaîne de transformations et dans une architecture résiduelle. | Les bornes imposées aux opérateurs de chaque couche. |

La première ligne concerne ce qui se passe **pendant l’apprentissage**. La seconde porte sur la probabilité d’une erreur hors de l’échantillon. Utiliser une borne sur le nombre de corrections comme taux d’erreur sur de nouvelles données ferait passer silencieusement d’un énoncé à l’autre.

## Statut

- **Toolchain** : `leanprover/lean4:v4.33.0` + Mathlib4 (`db584cd6`)
- **Sorry** : **0** sur tout le module (comptage code-only, voir § Modules).
  Côté Perceptron, la borne `novikoff_mistake_bound` (`n · γ² ≤ R²`), le Lemme A
  d'alignement (`⟪wₖ, u⟫ ≥ kγ`) et le Lemme B de norme (`‖wₖ‖² ≤ kR²`) sont
  entièrement prouvés, ainsi que le **serrage** `novikoff_bound_is_sharp` (témoin
  sur `ℂ` atteignant l'égalité `n·γ² = R²`). Côté PacLearning, les deux bornes
  phares `PacFiniteBound` (Valiant) et `Agnostic` sont 0-sorry. Côté
  EffectiveTheory, Props 1-2 (`prop1_zeroLoss`, `prop2_injectiveDecoder`),
  les identités de l'appendice F (`loss0_grad_sum_zero`,
  `loss0_grad_dot_self`) et les lois de conservation
  (`flow_sumsq0_constant`, `flow_deriv_sum_apply` ; côté `GrokkingLemmas` :
  `C_conserved_l0`, `meanZero_invariant`, `Z0_conserved`) sont 0-sorry. Côté
  MathUniverse, `mem_aut_iff`, `aut_bool8_trivial`, les sept lemmes `nand_*`,
  `equivStruct_iff_functions` et `equivStruct_bool8_nand8` sont 0-sorry. Côté
  Renaming, les lois d'équivalence (`equivStruct_refl`/`_symm`/`_trans`), les
  invariants (`equivStruct_card_eq`, `equivStruct_rel_card`),
  `equivStruct_iff_perm`, le torseur (`iso_mul_aut`, `iso_symm_mul_aut`,
  `mem_aut_conj_iff`) et `aut_trivial_of_equiv_bool8` sont 0-sorry. Côté
  Generators, `termA2_generates`, `relA1_iff_generated`, `relA2_iff_generated`
  et `relA1_iff_relA2` sont 0-sorry. Côté MutualGen, `eval_subst`,
  `eval_translate`, `mutual_gen_iff`, `nand_generates_and2`,
  `nand_generates_and3` et `notAnd_generates_or2` sont 0-sorry (les témoins
  d'arité quelconque sont clos par `decide` au noyau).
- **Build** : `lake build Perceptron` / `lake build PacLearning` /
  `lake build GradientFlow` / `lake build EffectiveTheory` /
  `lake build MathUniverse` / `lake build Renaming` / `lake build Generators` /
  `lake build MutualGen` (dépend de Mathlib4)

## Ce qui est formalisé

Sur un **espace préhilbertien réel abstrait** `V` (la borne est indépendante de la
dimension), la règle de mise à jour du perceptron est :

```
w_{k+1} = wₖ + yₖ · xₖ        (w₀ = 0)
```

lancée sur chaque erreur de classification `(xₖ, yₖ)` (étiquettes `yₖ ∈ {±1}`). Une
**exécution valide** (`PerceptronRun`) enregistre qu'on se place sur `n` mises à
jour consécutives, chacune étant une **erreur** (`yₖ · ⟨wₖ, xₖ⟩ ≤ 0`), sur des points
de norme `≤ R` séparés par un vecteur unitaire `u` avec marge `γ`.

Ces deux invariants (erreur + marge) sont exactement ce qui fait fonctionner la
preuve de Novikoff : l'erreur plafonne la croissance de `‖w‖`, la marge garantit
celle de `⟨w, u⟩`.

### Prouvé (0 sorry)

- **Lemme A — alignement** (`align_growth`) : `⟪wₖ, u⟫_ℝ ≥ k · γ`. Chaque erreur
  ajoute `yₖ · xₖ` à `w`, et l'hypothèse de marge garantit
  `yₖ · ⟪u, xₖ⟫_ℝ ≥ γ`, donc l'alignement sur le séparateur croît d'au moins `γ`.
- **Lemme B — norme** (`norm_bound`) : `‖wₖ‖² ≤ k · R²`. Chaque erreur ajoute au
  plus `R²` à `‖w‖²` (via le développement `‖a + b‖² = ‖a‖² + 2⟪a, b⟫ + ‖b‖²`), le
  terme croisé étant `≤ 0` car la mise à jour est une erreur.
- **Théorème de convergence** (`novikoff_mistake_bound`) : Cauchy–Schwarz
  `⟪wₙ, u⟫ ≤ ‖wₙ‖ · ‖u‖ = ‖wₙ‖` (avec `‖u‖ = 1`) donne `n · γ ≤ ‖wₙ‖`, donc
  `(n · γ)² ≤ ‖wₙ‖² ≤ n · R²`, i.e. **`n · γ² ≤ R²`**.

#### Structure de la preuve de Novikoff

Les deux invariants d'une exécution valide (erreur + marge) nourrissent deux
lemmes de croissance aux directions opposées, que Cauchy–Schwarz combine en la
borne de convergence :

```mermaid
flowchart TD
    INV["Exécution valide (PerceptronRun)<br/>erreur : yₖ·⟪wₖ,xₖ⟫ ≤ 0 ; marge : yₖ·⟪u,xₖ⟫ ≥ γ ; ‖xₖ‖ ≤ R"]
    INV --> LA["Lemme A — alignement (align_growth)<br/>⟪wₖ, u⟫ ≥ k·γ"]
    INV --> LB["Lemme B — norme (norm_bound)<br/>‖wₖ‖² ≤ k·R²"]
    LA --> CS{"Cauchy–Schwarz<br/>⟪wₙ, u⟫ ≤ ‖wₙ‖·‖u‖ = ‖wₙ‖  (‖u‖ = 1)"}
    LB --> CS
    CS --> B1["n·γ ≤ ‖wₙ‖"]
    B1 --> B2["(n·γ)² ≤ ‖wₙ‖² ≤ n·R²"]
    B2 --> TH["Borne de Novikoff<br/>n · γ² ≤ R²  ⟺  erreurs ≤ (R/γ)²"]
    TH -->|"serrage Tightness.lean"| SH["n·γ² = R² atteint sur ℂ ⟹ (R/γ)² optimale"]
```

### Serrage de la borne (sharpness)

- **`novikoff_bound_is_sharp`** (`Tightness.lean`) : la borne `(R/γ)²` est
  **optimale** — on exhibe une exécution valide sur `ℂ` (espace préhilbertien réel
  de dimension 2) qui l'**atteint avec égalité** `n · γ² = R²`. Deux points
  `x₀ = 1 + I`, `x₁ = 1 − I` (demi-droites orthogonales), tous deux d'étiquette
  `+1`, séparés par `u = 1` avec marge `γ = 1`, de norme `‖xₖ‖ = √2` (donc
  `R = √2`), et `n = 2` : on a `n · γ² = 2 = (√2)² = R²`. Puisque l'inégalité
  universelle `≤ R²` et l'égalité du témoin coexistent, aucune borne de la forme
  `n · γ² ≤ c · R²` avec `c < 1` n'est valable sur toutes les exécutions : la
  constante `1` devant `(R/γ)²` est la meilleure possible.

La preuve ne dépend d'aucune hypothèse de dimension : tout vient de la structure
d'espace préhilbertien réel (`InnerProductSpace ℝ V`), de la commutativité du
produit scalaire réel, de Cauchy–Schwarz (`real_inner_le_norm`) et du développement
du carré de la norme d'une somme (`real_inner_add_add_self`), tous fournis par
Mathlib.

## Approfondissements — faire varier une hypothèse

Reprenez la borne de Novikoff. Diviser par deux la marge garantie à rayon fixe multiplie par quatre le plafond du nombre de corrections. Cela laisse ouverte la durée de l’apprentissage sur une présentation particulière. Cherchez ensuite le témoin qui atteint la borne dans le module de précision du résultat.

Dans [la chaîne classique](GradientFlow/Plain.lean) et [la version résiduelle](GradientFlow/Residual.lean), écrivez la dérivée d’un seul bloc. Le chemin identité ajoute un terme qui se retrouve au moment de composer les dérivées. Suivez ce terme jusqu’à l’inégalité finale avant d’interpréter les expériences du cours de réseaux profonds.

## Modules

Tous les fichiers listés ci-dessous sont **0-sorry** (comptage code-only, après
suppression des commentaires/docstrings — le grep brut sur-compte via la prose
des docstrings « 0-sorry »). Chaque fichier FR possède un **sibling anglais**
`Foo_en.lean` (voir § i18n FR/EN plus bas).

### Module `Perceptron` (théorème de Novikoff)

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `Perceptron/Data.lean` | 0 | Espace préhilbertien réel, `norm_sq_eq_inner_self`, développement `norm_add_sq_eq` (`‖a+b‖² = ‖a‖² + 2⟪a,b⟫ + ‖b‖²`), étiquettes `±1` (`IsLabel`, `LabeledPoint`). |
| `Perceptron/Perceptron.lean` | 0 | Suite des poids `perceptronWeights` (`w₀ = 0`, `w_{k+1} = wₖ + yₖ · xₖ`), structure `PerceptronRun` (données séparables + trace d'erreurs + invariants de marge/rayon). |
| `Perceptron/Convergence.lean` | 0 | Lemme A `align_growth` (`⟪wₖ,u⟫ ≥ kγ`), Lemme B `norm_bound` (`‖wₖ‖² ≤ kR²`), Cauchy–Schwarz ⟹ **`novikoff_mistake_bound`** (`n · γ² ≤ R²`). |
| `Perceptron/Tightness.lean` | 0 | **Saturation de la borne** : témoin concret sur `ℂ` (`x₀ = 1+I`, `x₁ = 1−I`, séparés par `u = 1`, `n = 2`, `γ = 1`, `R = √2`) atteignant l'égalité `n·γ² = R²` ⟹ **`novikoff_bound_is_sharp`** (la borne `(R/γ)²` est optimale — aucune constante `< 1` ne l'améliore). Utilitaire `complex_inner_re` (produit scalaire réel de `ℂ` en coordonnées). |
| `Perceptron.lean` | 0 | Imports parapluie + doc de statut. |

### Module `PacLearning` (théorie PAC, chaîne complète)

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `PacLearning/Data.lean` | 0 | Cadre PAC (Valiant 1984) : `Distribution` (poids normalisé `X → ℝ`), erreur vraie `trueError`, erreur empirique `empError`. Propriétés symétriques (`nonneg`, `le_one`, `self`, `comm`). |
| `PacLearning/Sample.lean` | 0 | Distribution produit sur l'espace des échantillons (tirage iid). |
| `PacLearning/SampleExpect.lean` | 0 | Espérance empirique sur l'espace des échantillons. |
| `PacLearning/Concentration.lean` | 0 | Espérance et inégalité de Markov (poids ℝ). |
| `PacLearning/MGF.lean` | 0 | Fonction génératrice de moments de l'indicateur (brique Hoeffding 2a). |
| `PacLearning/BernoulliMGF.lean` | 0 | Borne analytique de la MGF de Bernoulli (brique Hoeffding 2c/3). |
| `PacLearning/Hoeffding.lean` | 0 | Concentration de Hoeffding-for-Bernoulli (brique 2c/3). |
| `PacLearning/UnionBound.lean` | 0 | Probabilité d'échantillon + union bound (inégalités de Boole). |
| `PacLearning/UniformConcentration.lean` | 0 | Concentration uniforme sur une classe finie. |
| `PacLearning/PacFiniteBound.lean` | 0 | **Borne de complexité d'échantillon** (flagship PAC) : `m ≥ (1/ε)(ln\|H\| + ln(1/δ))`. |
| `PacLearning/Agnostic.lean` | 0 | **Borne de généralisation PAC agnostic** (flagship itération 2). |
| `PacLearning/ERM.lean` | 0 | Argument ERM (Empirical Risk Minimization) — brique agnostic 6/6. |
| `PacLearning.lean` | 0 | Imports parapluie + doc de statut. |

### Module `GradientFlow` (digestion #13106 — gradient profond plain vs résiduel)

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `GradientFlow/Plain.lean` | 0 | Pile « plain » `plainStack` (composition sans raccourci) : lemme central par induction (`plainStack_deriv_bound`), **majoration** `abs_deriv_plainStack_le` (`\|f'_{n-1} ∘ … \| ≤ c ^ n`), évanouissement exponentiel `plainStack_gradient_vanishes` (`c ^ n → 0`), ancre numérique du cours `two_fifths_pow_twenty_lt` (`0,4 ^ 20 < 1e-7`). |
| `GradientFlow/Residual.lean` | 0 | Bloc résiduel `residualBlock` (`h ↦ h + f h`, He et al. 2015) + pile `residualStack` : lemme central (`residualStack_deriv_bound` via l'anti-inégalité triangulaire), **minoration** `abs_deriv_residualStack_ge` (`(1-c) ^ n ≤ \|g'\|`), ancre jumelle `three_fifths_pow_twenty_gt` (`3e-5 < 0,6 ^ 20`). |
| `GradientFlow.lean` | 0 | Imports parapluie + **grille de digestion 10 points** (énoncé, provenance He/Veit, nouveauté, dépendances, trivial/neuf, friction, chemin de découverte, limites, raccord corpus, transmission). |

### Module `EffectiveTheory` (digestion #16741 — corpus Tegmark R02/R06/R10)

Addition modulaire jouet sur `Fin p` : le modèle `M = (Dec, R)` plonge chaque
entier `k` en `E k` ; l'entraînement à perte nulle exige `Dec (E i + E j) =
Y (i + j)` pour toute paire. Le papier (arXiv:2205.10343) explique le grokking
par la dynamique de ces plongements sous la perte effective `ℓ_eff = ℓ₀/Z₀`.

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `EffectiveTheory/Grokking.lean` | 0 | R02 : Déf. 1 δ-parallélogrammes, Prop. 1 `prop1_zeroLoss` (perte nulle ⟹ `i + j = m + n`), Prop. 2 `prop2_injectiveDecoder` (décodeur injectif ⟹ formation), App. F : identités `loss0_grad_sum_zero` / `loss0_grad_dot_self` (Euler degré 2) + lois de conservation du flot `flow_sumsq0_constant` (`Z₀` inconditionnel), `flow_sum_constant_of_zero_loss` (`C` sur le régime post-grokking). |
| `EffectiveTheory/GrokkingLemmas.lean` | 0 | **Recadrage #16752** (delta propre du grain, porté du cadre `EuclideanSpace ℝ ι` vers `Fin p → ℝ`) : `C_conserved_l0` (`C = Σ E k` conservée le long du flot de `ℓ₀`, **sans hypothèse** — via l'identité 1 de l'appendice F), `meanZero_invariant` (l'hyperplan centré `C = 0` est invariant le long du flot effectif : `dC/dt = κ·C`, facteur intégrant `exp(−∫κ)`), et lemmes génériques `hasDerivAt_line` / `euler_zero_homogeneous` / `fderiv_of_translateInvariant` / `eq_of_hasDerivAt_zero` / `Z0_conserved` (cadre préhilbertien quelconque, indépendant de `Fin p → ℝ`). |
| `EffectiveTheory/Repons.lean` | 0 | R06 : Théorème 1 `clustering_iff_injective_decoder` (décodeur injectif + perte nulle ⟹ clustering par classe exact, témoin `k = i`), Eq. 11 `conservedHyperbola_deriv_zero` (`d/dt (a₂²/2η_A − c²/η_x) = 0`, anéantissement mutuel), **Eq. 16 `rel_eqn_autonomous`** (forçage common-mode s'annule dans `x₁ − x₂` : ressort de Hooke autonome) — ce dernier migré de `GenEFT.lean` (#17480). |
| `EffectiveTheory/InfoBits.lean` | 0 | R06 : `infoBits G = log₂(n!/\|Aut G\|)` + ancres (trivial `b = 0`, deux éléments `b = 1`, `C₇` `b = log₂ 840`) ; **Statics graphes (Section III, migrées de `GenEFT.lean` #17480)** : re-labellage `permSmul` + instance `MulAction` de `Equiv.Perm (Fin n)` sur `SimpleGraph (Fin n)`, pont `mem_aut_iff` (stabilisateur ↔ automorphismes : adjacence préservée dans les deux sens), orbit-stabilizer `card_orbit_mul_card_aut` (`\|orbite\|·\|Aut G\| = n!`), longueur de description `descLength` + forme quotient `descLength_eq` (`b = log₂(n!/\|Aut G\|)`, éq. 4). |
| `EffectiveTheory/CircleOfDays.lean` | 0 | R10 : la rotation des jours comme représentation de `C₇ = ZMod 7` (`rotation_cyclicSeven`) et son **irréductibilité** `circleOfDays_irreducible` (aucune droite stable : le discriminant `4(cos²(2π/7) − 1) < 0` exclut toute valeur propre réelle). |
| `EffectiveTheory.lean` | 0 | Imports parapluie + cartographie du corpus (R02 `88CE88DB` / R06 `B589C4EF` / R10 `7DEAC929`). |

### Module `MathUniverse` (digestion #16741/arc B — Annexe A de R16, Tegmark)

L'Annexe A de *The Mathematical Universe* donne la définition opérationnelle sur
laquelle repose la MUH : « une structure mathématique est un ensemble d'entités
abstraites et de relations entre elles ». Le module la formalise, sépare la
**signature** de sa **réalisation** (ce que fait la théorie des modèles, et ce qui
rend l'équivalence de deux définitions de la *même* structure énonçable sans
transport d'arité), et prend au mot la phrase du papier : il existe « un simple
algorithme haltant » pour décider l'équivalence de deux structures finies — ici,
`decide` **est** cet algorithme, rendu comme instance `Decidable`.

Les fonctions non booléennes se codent en relations par leur graphe (note 20 du
papier), ce qui ramène les tables d'addition de C₂/C₃ et les tables de vérité de
l'algèbre de Boole au même objet.

**Copie pédagogique déclarée** vis-à-vis de
`SymbolicAI/Lean/tegmark_muh_lean/` (MUH, série Lean-36), qui formalise la même
Annexe A **en noyau seul** (zéro Mathlib, cf son lakefile) : là-bas `Aut` porte
ses axiomes de groupe démontrés à la main (`autComp_assoc`, `autId_comp`,
`comp_autId`) et `MUH/Decidable.lean` décide l'égalité stricte des tables
binaires (`sameBinaryOperation`, avec théorème de correction) — sans renommage
des éléments. Ici, la structure de groupe est **héritée** de Mathlib
(`Subgroup (Equiv.Perm α)`) et l'équivalence est décidée **à renommage près**,
entre types porteurs différents (`EquivStruct.decidable`, confirmé par
`decide +kernel`). Ce que l'un prouve à la main, l'autre l'obtient par
héritage : l'écart entre les deux formalisations est lui-même le contenu
pédagogique. La décidabilité à renommage près ne peut pas migrer dans
`tegmark_muh_lean` sans y introduire Mathlib — ce qui y détruirait l'objet du
cours (Lean-36 enseigne précisément ce que le noyau fait seul).

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `MathUniverse.lean` | 0 | **Définition** : `FinRelStruct` (entités = type fini `α`, signature `σ : Fin n → ℕ`, relations décidables via le champ `rel_dec` — le « all these functions must be computable » du §A.2). **Aut(S)** : `Preserves` + `aut` (sous-groupe de `Equiv.Perm` : identité, composée, symétrique), pont `mem_aut_iff`, et le témoin **`aut_bool8_trivial`** (préserver la relation « x = F » épingle la constante fausse). **Décidabilité** : `EquivStruct` (isomorphisme relationnel), `equivStruct_iff_functions` (déploiement sur `α → β`, le type énumérable par excellence) et l'instance `EquivStruct.decidable` — énumération exhaustive des tableaux, les deux `letI` locaux exposant les champs `rel_dec` comme instances sans quoi la résolution ne saurait pas remonter de `Decidable (S.rel i t)` au champ qui l'atteste. **Exemples §A.2** : `nand` (symbole de Sheffer), **C₂** (`c2`, table d'addition de Z/2), **C₃** (`c3`, Z/3), **algèbre de Boole (A1)** (`bool8`, les huit relations F, T, ¬, ∧, ∨, ⇒, ⇔, \| ; signatures `c2Sig`/`c3Sig`/`bool8Sig` en `@[reducible]` — la résolution d'instances travaille à transparence `reducible` et ne déplie pas un `def` ordinaire), **génération par NAND seul (A2)** : les sept lemmes de composition `nand_false`/`nand_true`/`nand_not`/`nand_and`/`nand_or`/`nand_implies`/`nand_iff`, la structure `nand8`, l'équivalence `equivStruct_bool8_nand8` (témoin : l'identité) et la confirmation par l'algorithme — `decide (EquivStruct bool8 nand8) = true`, obtenu par `decide +kernel` (transparence complète) et **non** `native_decide`, qui ajouterait l'axiome `Lean.ofReduceBool` (banni par la discipline de preuve du dépôt). **Critère partiel, nommé puis couvert** : la *génération par composition* n'est pas réifiée dans ce fichier — les compositions y sont prouvées nommément (les sept `nand_*`) ; la réification (syntaxe de termes + prédicat `Generates` + (A2) comme donnée) vit dans le module frère **`Generators.lean`** ci-dessous. |
| `MathUniverse_en.lean` | 0 | Sibling anglais (Epic #4980) — code byte-identique, docstrings et commentaires traduits. |

Une difficulté de fond rencontrée (et corrigée, pas contournée) : écrite d'abord
avec `<formule> = false` pour les deux constantes, l'équivalence (A1)/(A2) était
**fausse** — les formules de NAND rendent la constante, elles ne l'affirment pas.
Les lignes R₁/R₂ de `nand8` sont donc `t 0 = <formule>`, et c'est `decide` qui a
révélé l'erreur avant toute publication.

### Module `Renaming` (digestion #16741/arc B — le renommage, R16 §III « baggage »)

`MathUniverse` décide l'équivalence de deux définitions finies ; `Renaming`
formalise **ce que cette équivalence veut dire** : le §III de R16 appelle
*baggage* les noms des entités — renommer les entités d'une définition donne *la
même* structure. Le module établit les propriétés structurelles de
`EquivStruct` que l'algorithme haltant de l'Annexe A exploite : c'est une
équivalence à travers les types porteurs, elle conserve des invariants
mesurables (cardinalité des porteurs, taille de chaque tableau), et sur un
porteur fixé elle se réduit à l'énumération des `m!` permutations.

**Relation déclarée à l'organe frère** : `SymbolicAI/Lean/tegmark_muh_lean/`
(MUH, série Lean-36, noyau seul) décide l'égalité **stricte** des tables — son
propre en-tête nomme ses bornes (« ce cas particulier ne couvre ni le renommage
des éléments ni la génération mutuelle »). La tranche renommage est précisément
la part qu'il exclut : elle vit ici, côté Mathlib, où `Equiv.Perm`,
`Fintype.card_congr` et `Finset.card_image_of_injOn` portent les invariants
(copie pédagogique déclarée, même motif que `MathUniverse` — cf ci-dessus).

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `Renaming.lean` | 0 | **§1 Équivalence** : `equivStruct_refl`/`_symm`/`_trans` — `EquivStruct` est réflexive, symétrique, transitive à travers les types porteurs `α`, `β`, `γ`. **§2 Invariants** : `equivStruct_card_eq` (le témoin EST une équipotence — d'où `not_equivStruct_c2_c3` : 2 ≠ 3) ; `relFinset` (le tableau d'une relation comme ensemble fini d'uplets, champ `rel_dec` passé explicitement) et `equivStruct_rel_card` (la taille de chaque tableau est invariante — preuve par double inclusion d'images via `Finset.card_image_of_injOn`), avec les discriminations **C₃ ≇ point3** (structure pointée, 9 triplets contre 1) et **C₂ ≇ diag2** (structure diagonale, 4 contre 2), paires équipotentes de même signature distinguées par la seule taille du tableau. **§3 Permutations** : `equivStruct_iff_perm` — sur un porteur fixé, l'équivalence revient à exister parmi les `m!` permutations et non les `m^m` applications. **§4 Torseur** : `IsoWit` (témoin déplié), `iso_mul_aut` (Aut(S) agit à droite sur les isomorphismes), `iso_symm_mul_aut` (deux isomorphismes diffèrent d'un automorphisme), `mem_aut_conj_iff` (l'appartenance à Aut se transporte par conjugaison), corollaire **`aut_trivial_of_equiv_bool8`** — toute structure équivalente à l'algèbre de Boole à deux éléments a un Aut trivial : le « 1 bit » de `EffectiveTheory.InfoBits` est un invariant du renommage. **§5 Exemples** : les quatre discriminations ci-dessus, toutes confirmées par `decide +kernel` (le noyau, sans témoin fourni). |
| `Renaming_en.lean` | 0 | Sibling anglais (Epic #4980) — code byte-identique, docstrings et commentaires traduits. |

### Module `Generators` (suite #16753 — réification « générateurs + composition »)

Le quatrième critère de l'Annexe A — une structure se donne aussi par ses
**générateurs** et ses **règles de composition** — était couvert par
`MathUniverse` en **exhibition concrète** : sept lemmes `nand_*` prouvant que
chaque relation de (A1) est composée de NAND. Ce module la **réifie** — la
composition devient une donnée du langage, pas un artifice de preuve :

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `Generators.lean` | 0 | **Syntaxe** : `Term ν` (variable \| générateur binaire sur deux sous-termes) — les formules `R(R(X, Y), R(X, X))` de l'équation (A2) deviennent des arbres. **Sémantique** : `Term.eval` (terme + générateur concret `g : α → α → α` + environnement `ν → α` ↦ valeur) et `Term.funOf` (la fonction `ν → α` définie par un terme). **Prédicat** : `Generates g f` — `f` générée par `g` quand un terme la définit ; c'est le « generated by » de l'Annexe A en un énoncé générique. **(A2) comme donnée** : `termA2 : Fin 8 → Term V` (les huit formules du papier, R₈ étant le générateur lui-même), `opA1` (les huit opérations de (A1) comme fonctions `V → Bool`) et **`termA2_generates`** — chaque opération de (A1) est générée par NAND seul, témoin syntaxique explicite. **Pont vers la structure** : `opGraph` (le graphe d'une opération lu à l'indice `i` de `bool8Sig`, la dernière composante portant le résultat — note 20 du papier), **`relA1_iff_generated`** et **`relA2_iff_generated`** — les relations de `bool8` **et** de `nand8` sont composante par composante les graphes des opérations générées — d'où le corollaire **`relA1_iff_relA2`** : « two structure definitions are equivalent if they generate each other », version réifiée de `equivStruct_bool8_nand8`. |
| `Generators_en.lean` | 0 | Sibling anglais (Epic #4980) — code byte-identique, docstrings et commentaires traduits. |

La frontière des deux modules est pédagogique : `MathUniverse` prouve que les
**tables** de (A1) et (A2) coïncident (l'algébriste vérifie), `Generators`
montre **pourquoi** — un seul opérateur et une syntaxe de composition
suffisent à écrire les huit (le logicien explique).

### Module `MutualGen` (digestion #16741/arc B — Annexe A de R16, tranche 4)

Le critère partiel nommé dans la table `MathUniverse` (la génération par
composition non réifiée) trouve ici sa moitié générale : `TermSig` donne le
**tuple d'arité quelconque** et la génération mutuelle son **théorème général** —
si chaque générateur de `g₁` se définit par un terme sur `g₂` et réciproquement,
les deux familles engendrent exactement les mêmes fonctions (`mutual_gen_iff`,
deux directions par `choose`/`translate`, l'identité des fonctions étant
transportée par `eval_translate`). Le lemme moteur est la compatibilité de
l'évaluation avec la substitution (`eval_subst`) : remplacer un symbole par sa
définition dans un terme ne change pas la fonction calculée.

| Fichier | sorry | Contenu |
|---------|-------|---------|
| `MutualGen.lean` | 0 | **Termes sur signature quelconque** : `TermSig` (variable \| symbole `i` appliqué à `σ i` sous-termes), `TermSig.eval` / `TermSig.funOf`, `GeneratesSig` (∃ terme définissant `f` — généralisation multi-symboles, arités quelconques, du `Generates` binaire). **Substitution** : `TermSig.subst` + `TermSig.eval_subst` (l'évaluation commute à la substitution, par induction avec `congrArg`/`funext`), `translate` (chaque symbole remplacé par son terme définitionnel) et `eval_translate` (la traduction préserve l'évaluation — l'« easy to see » du §A.2). **Théorème** : `mutual_gen_iff` — génération mutuelle des générateurs ⟺ mêmes fonctions engendrées, toute arité `ν`. **Exemples** (ancre `nand` de `MathUniverse`) : `nand_generates_and2` (`x ∧ y = R(R(x,y), R(x,y))`), `nand_generates_and3` (arité 3 par composition du binaire seul — le tuple d'arité quelconque), `notAnd_generates_or2` (signature à deux symboles ¬ unaire + ∧ binaire via le filtrage structurel `⟨j+1, _⟩`, ∨ par De Morgan) — chacun clos par `decide` (`Pi.instDecidableEqFintype`), le témoin vivant dans la preuve. |
| `MutualGen_en.lean` | 0 | Sibling anglais (Epic #4980) — code byte-identique, docstrings et commentaires traduits ; seuls divergent les qualifieurs intrinsèques (import `MathUniverse_en`, référence `MathUniverse_en.Examples.nand`). |

### i18n FR/EN

Chaque module est doublé d'un **sibling anglais** `Foo_en.lean` (namespace
`PacLearning` ↔ `PacLearning_en`, `Perceptron` ↔ `Perceptron_en`,
`GradientFlow` ↔ `GradientFlow_en`,
`EffectiveTheory.GrokkingLemmas` ↔ `EffectiveTheory.GrokkingLemmas_en`
(le reste d'`EffectiveTheory` attend son twin, #17481),
`MathUniverse` ↔ `MathUniverse_en`, `MathUniverse.Renaming` ↔
`MathUniverse.Renaming_en`, `MathUniverse.Generators` ↔
`MathUniverse.Generators_en` (suffixe sur le dernier segment, comme
`GrokkingLemmas`), imports
`_en`-suffixés, **byte-identical hors docstrings/commentaires**) — livré sous
l'Epic **#4980** (Option A, pattern sibling-pair ratifié 2026-07-04). Les twins
`_en` couvrent PacLearning, Perceptron, GradientFlow, `GrokkingLemmas`,
`MathUniverse`, `Renaming`, `Generators` et `MutualGen` :

`PacLearning_en.lean`, `PacLearning/{Agnostic,BernoulliMGF,Concentration,Data,
ERM,Hoeffding,MGF,PacFiniteBound,Sample,SampleExpect,UniformConcentration,
UnionBound}_en.lean`, `Perceptron_en.lean`,
`Perceptron/{Convergence,Data,Perceptron,Tightness}_en.lean`,
`GradientFlow_en.lean`, `GradientFlow/{Plain,Residual}_en.lean`,
`EffectiveTheory/GrokkingLemmas_en.lean`, `MathUniverse_en.lean`,
`Renaming_en.lean`, `Generators_en.lean`, `MutualGen_en.lean`.

**Conséquence** : les futurs raffinements doivent conserver la symétrie FR/EN
(les deux fichiers évoluent ensemble ou pas du tout). La CI `check_i18n_siblings`
vérifie l'absence de drift (164/166 byte-identical, 0 orphan cluster-wide au
2026-07-17).

## Build

```bash
# Depuis ce répertoire (WSL recommandé)
lake build Perceptron    # théorème de Novikoff
lake build PacLearning   # cadre PAC (modèle + propriétés élémentaires)
lake build EffectiveTheory # corpus Tegmark : grokking + conservation + R06/R10
lake build MathUniverse  # Annexe A de R16 : structure finie, Aut(S), equivalence decidable
lake build Renaming      # R16 §III : equivalence sous renommage, invariants, torseur Aut(S)
lake build Generators    # suite #16753 : generation par composition reifiee (Term, Generates, A2)
lake build MutualGen     # Annexe A de R16 : generation mutuelle generale, arite quelconque
# Dépend de Mathlib4 — le premier build est lourd, les builds suivants utilisent le cache
```

## Notebooks compagnons

Le lake est le **livrable formel** (convention des lakes frères : `lake build`
SUCCESS = preuve d'exécution). Il vient en pendant prouvé des notebooks de la
série **ML** : [`ML.Net/`](../ML.Net/) (classification linéaire, entraînement et
évaluation de classifieurs en C#/.NET), dont le perceptron est l'ancêtre
historique de la classification linéaire. La formalisation Lean démontre *pourquoi*
le perceptron converge — la garantie algorithmique que la pratique ML.NET met en
œuvre.

Exposition par la moitié :

- **Moitié `Perceptron`** — [`02-ML-Cours/2.8d-Lean-Novikoff-Convergence.ipynb`](../DataScienceWithAgents/02-ML-Cours/2.8d-Lean-Novikoff-Convergence.ipynb) (companion natif, kernel `lean4-wsl`) : la borne de Novikoff, ses deux lemmes de croissance et le témoin de saturation `#check`és et exécutés en direct depuis le lake, avec la dynamique rejouée sur des entiers (issue #13199). [`2.8c`](../DataScienceWithAgents/02-ML-Cours/2.8c-Borne-Temoin-Concentration.ipynb) en simule le témoin en Python.
- **Moitié `PacLearning`** — [`02-ML-Cours/2.8b-Theorie-PAC-Lean.ipynb`](../DataScienceWithAgents/02-ML-Cours/2.8b-Theorie-PAC-Lean.ipynb) (companion natif, kernel `lean4-wsl`) : Hoeffding, borne de l'union, ERM, complexité d'échantillon, déclaration par déclaration ; le pendant empirique en est [`2.8-Theorie-PAC`](../DataScienceWithAgents/02-ML-Cours/2.8-Theorie-PAC.ipynb) (issue #4294).
- **Moitié `GradientFlow`** — [`04-Vision/4.2b-Lean-GradientFlow-Vanishing.ipynb`](../DataScienceWithAgents/04-Vision/4.2b-Lean-GradientFlow-Vanishing.ipynb) (companion natif, kernel `lean4-wsl`) : la paire plafond/plancher `c ^ n` vs `(1-c) ^ n`, l'anti-inégalité triangulaire et les ancres numériques `#check`és depuis le lake, avec le balayage en profondeur rejoué en `Float` (See #13106). [`CV-02-ConvNet-Profonde-Residuelles-Python`](../DataScienceWithAgents/04-Vision/CV-02-ConvNet-Profonde-Residuelles-Python.ipynb) en mesure le facteur ≈ 0,4/bloc.

**Compagnons kernel Lean (`lean4-wsl`)** — le lake exécuté déclaration par
déclaration dans un notebook :

- [`02-ML-Cours/2.8b-Theorie-PAC-Lean.ipynb`](../DataScienceWithAgents/02-ML-Cours/2.8b-Theorie-PAC-Lean.ipynb) — côté série ML : modèle, échantillon, concentration uniforme (EPIC #11703) ;
- [`04-Vision/4.2b-Lean-GradientFlow-Vanishing.ipynb`](../DataScienceWithAgents/04-Vision/4.2b-Lean-GradientFlow-Vanishing.ipynb) — côté série Vision : évanouissement `c ^ n` vs survie `(1-c) ^ n`, table Float du balayage en profondeur et 3 exercices (See #13106) ;
- [`ML/ApprentissageSymbolique/SL-01b-LogicalLearning-Lean.ipynb`](../ApprentissageSymbolique/SL-01b-LogicalLearning-Lean.ipynb) — côté série SymbolicLearning : chaîne complète des bornes (Valiant classe finie, agnostique, Hoeffding-Chernoff) et branche perceptron (Novikoff + serrage), avec 3 exercices de preuve (See #11703).

## Référence

- A. B. J. Novikoff, *On convergence proofs for perceptrons*, Symposium on the
  Mathematical Theory of Automata, Polytechnic Institute of Brooklyn (1962).
- L. G. Valiant, *A theory of the learnable*, Communications of the ACM **27**
  (1984).
- S. Shalev-Shwartz & S. Ben-David, *Understanding Machine Learning*, Cambridge
  University Press (2014), §2 (classes finies) et §6 (VC dimension).
- K. He, X. Zhang, S. Ren & J. Sun, *Deep Residual Learning for Image
  Recognition*, arXiv:1512.03385 (2015) — le raccourci identité.
- A. Veit, M. Wilber & S. Belongie, *Residual Networks Behave Like Ensembles of
  Relatively Shallow Networks*, arXiv:1605.06431 (2016) — la lecture ensembliste.
- Z. Liu, E. J. Michaud & M. Tegmark, *Towards Understanding Grokking — An
  Effective Theory of Representation Learning*, arXiv:2205.10343 (2022) —
  parallélogrammes de représentation (Partie 3) et lois de conservation
  (Appendice F).
- M. Tegmark, *The Mathematical Universe*, Foundations of Physics (2008),
  arXiv:0704.0646 — Annexe A : la définition d'une structure mathématique
  (entités + relations), Aut(S) comme groupe, l'algorithme haltant d'équivalence
  de deux définitions finies, et les équations (A1)/(A2) — l'algèbre de Boole à
  deux éléments engendrée par NAND seul.

## Voir aussi

- **Issue #4051** — création du lake + module Perceptron (roadmap Lean #4038, Tier 2 « first ML theorem »)
- **Issue #4293** — renommage `perceptron_lean → learning_theory_lean` + module PacLearning (mutualisation, cf `decision_theory_lean`)
- **EPIC #13106** — digestion : le module `GradientFlow` en est la tranche « forme formalisation » (grille 10 points dans `GradientFlow.lean`)
- **Issue #16752 / EPIC #16741** — module `EffectiveTheory` : base `Grokking.lean` (#16794) + module frère `GrokkingLemmas.lean` (recadrage ai-01 2026-09-23 : delta propre du grain R02, arc « ouverte, responsable, prouvable, explicable »)
- **Issue #16753 / EPIC #16741** — module `MathUniverse` (arc B) : Annexe A de R16 — `FinRelStruct` (signature + relations décidables), `aut` (Aut(S) est un groupe, témoin `aut_bool8_trivial`), `EquivStruct` et son instance `Decidable` (l'algorithme haltant rendu exécutable), exemples §A.2 (C₂, C₃, algèbre de Boole engendrée par NAND seul) ; tranche 2 : module `Renaming` — l'équivalence sous renommage (R16 §III « baggage ») : lois d'équivalence à travers les porteurs, invariants de cardinalité et de taille des tableaux, énumération des permutations, torseur des renommages sous Aut(S) ; module `MutualGen` (tranche 4) : génération mutuelle générale — `TermSig` sur signature quelconque, `mutual_gen_iff` (se générer l'un l'autre ⟺ mêmes fonctions engendrées), témoins `decide` (arité 3 par NAND seul, De Morgan sur ¬/∧)
- **`ML/`** — série Machine Learning (ML.NET C#, Data Science with Agents Python)
- **Epic #2651** — prose pédagogique README
