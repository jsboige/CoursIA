/-
Knots.ReidemeisterInvariance — Invariance des invariants sous Reidemeister
=========================================================================

Domicile du theoreme d'invariance : `alexanderPolynomialSigned` est invariant
sous les trois mouvements de Reidemeister (issue #16650, tranche 3 du socle
Alexander, cadrage `docs/lean/alexander-strategy/c652-reidemeister-invariance.md`).

Etat (section 7, #2874) : le theoreme n'est pas etabli. L'invariance « a une
unite pres » est refutee (sections 4 et 6), et le move R3 connecte est pour
l'instant caracterise par une **congruence** : sous tete et partition d'arcs
preservees, `Δ₂ = -t · Δ₁ + (t² - 1) · q`.

Pourquoi un module separe : le theoreme croise `Reidemeister3Connected`
(`Knots.Reidemeister`) et `alexanderPolynomialSigned` (`Knots.Conway`).
`Knots.Conway` importe `Knots.Invariant`, qui importe `Knots.Reidemeister` —
importer `Knots.Conway` suffit donc a voir les deux, et l'inverse serait un
cycle. Ce module est le point ou les deux theories se rencontrent.

Convention i18n (EPIC #4980) : ce fichier est **FR canonique**, avec son miroir
anglais dans le sibling `ReidemeisterInvariance_en.lean`.
-/

import Knots.Conway

namespace Knots

/-! ## 1. La bifurcation `i = 0` / `i ≥ 1` (mise au point du cadrage)

Le cadrage c652 (§4.1) presente R3 comme « trivial par reindexation ». La
section 7 infirme cette lecture pour les deux positions du triangle : meme hors
de la ligne eliminee du mineur designe, le mineur change, d'un multiple de
`t² - 1`.

`alexanderPolynomialSigned` supprime la **premiere** ligne (`rest` = queue de
`crossings`) et la derniere colonne du mineur. Donc :

* **`i ≥ 1`** — les trois lignes reecrites du triangle sont dans le corps de la
  matrice ; la chirurgie ne change ni le nombre de croisements, ni le nombre
  d'aretes, et la partition d'arcs est preservee au niveau des classes
  (section 5 ci-dessous). Ce n'est pourtant pas une reindexation : la ligne
  `i + 2` devient `-t` fois l'ancienne ligne `i` plus `(t² - 1)` fois une ligne
  de correction, et le mineur designe suit la congruence
  `Δ₂ = -t · Δ₁ + (t² - 1) · q` (section 7). Sur un temoin sans kink, il
  n'est meme pas invariant a une unite pres.
* **`i = 0`** — la ligne 0 porte un sommet du triangle, et c'est precisement
  celle que le mineur designe **elimine**. L'identite de ligne de la section 7
  fait alors intervenir une ligne absente du mineur : ce cas n'est pas couvert
  par la congruence. Sous tete de liste preservee, il est vide ; sans elle,
  l'argument determinantiel des sections 4.2-4.3 du cadrage (colonne non
  partagee, rang du mineur augmente) reste a ecrire — le temoin des sections 3
  a 6 en est l'illustration (triangle en position `0`, tetes differentes).

Les deux cas sont donc de nature differente et doivent etre des theoremes
distincts. Les confondre ferait passer `i = 0` pour un oubli de preuve alors que
l'identite de ligne n'y suffit pas, et `i ≥ 1` pour une reindexation alors que le
mineur y change aussi.

## 2. L'obligation de preservation de la partition d'arcs

L'argument attendu pour `i ≥ 1` (cadrage : reindexation) repose sur une premisse que le cadrage
**suppose sans la prouver** : `arcPartition` est preservee par la chirurgie.

Precisons l'obstacle sur le temoin : la chirurgie R3 connectee reecrit les
paires `(e2, e4)` des trois croisements du triangle (cf `Conway.lean`,
`pairs := d.crossings.map (fun c => (c.e2, c.e4))`). Sur le temoin du lake
(`reidemeister3Connected_satisfiable`), ces paires coincident comme paires
**non orientees** —

    X : (2,8), (7,4), (8,6)      Y : (4,7), (2,8), (8,6)

— mais seule l'**orientation** de la paire centrale differe ((7,4) contre
(4,7)), et les croisements reecrits changent de **position** dans la liste du
repli. Le repli voit des paires orientees prises dans l'ordre de la liste :
la preservation n'y est donc **pas vide** — elle exige d'absorber l'une et
l'autre difference, par l'insensibilite a l'orientation d'une paire
(`mergePair_symm`, #17429) puis par la commutation des fusions au niveau des
classes (`mergePair_mergePair_comm_equiv`, #17646). Ce qui est preserve par
ailleurs est le **multi-ensemble des etiquettes** (docstring de
`Reidemeister3Connected`), d'ou `wf`.

Ce temoin ne suffit pas, a lui seul, a fonder la preservation generale : un
diagramme ou les paires `(e2, e4)` du triangle different reellement comme
multi-ensemble reste a exhiber. C'est le premier verrou de la tranche, avant
tout argument de reindexation.
-/

/-! ## 3. Controle : la partition d'arcs du temoin R3 est preservee

Le temoin est celui de `reidemeister3Connected_satisfiable` (litteraux repris
tel quels) : les deux diagrammes sont bien formes (`decide` sur `wf` au lake),
et leur partition d'arcs — 5 classes pour 10 aretes — est **la meme** de part et
d'autre de la chirurgie. C'est le controle positif de la section 2 : les paires
`(e2,e4)` du triangle y coincident non orientees, avec une orientation et une
position de repli differentes — le repli produit la meme partition, et c'est
`foldl_mergePair_swap` (orientation) puis `foldl_mergePair_permute_adjacent`
(transposition des positions) qui le justifient. La forme generale (sur des
diagrammes ou les paires du triangle different) est etablie en section 5.
-/

/-- Controle de la tranche 3 (etape 1) : sur la paire temoin du move R3
    connecte, la chirurgie preserve `arcPartition` — les paires `(e2,e4)` du
    triangle coincident non orientees, et le repli absorbe leurs differences
    d'orientation et de position (`foldl_mergePair_swap`,
    `foldl_mergePair_permute_adjacent`). C'est la premiere que l'argument de
    reindexation (cas `i ≥ 1`) suppose ; la forme generale est etablie par
    `Reidemeister3Connected.arcPartition_sameRel` (section 5). -/
theorem reidemeister3Connected_arcPartition_witness :
    arcPartition
        { crossings := [⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
      = arcPartition
        { crossings := [⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 } := by
  decide

/-! ## 4. Controle negatif : le mineur designe s'effondre sur le temoin Y

La section 3 etablit la **premiere** de l'argument de reindexation (la
partition d'arcs est preservee). Le controle de **conclusion** attendu — le
polynome signe du temoin est le meme des deux cotes — est **refute sur ce
temoin**, et c'est une information de cadrage, pas un echec de preuve :

* cote X, le mineur designe vaut `t³ - t²` (chiralite toute positive) ;
* cote Y, le mineur designe est **identiquement nul** — et la sonde Python
  fidele a la construction (validee sur les valeurs kernel de `trefoil` et
  `figureEight` signe) mesure la meme nullite pour chacune des cinq colonnes
  supprimables et chacune des 32 chiralites.

La cause se lit sur les lignes de la matrice : la chirurgie reecrit
`(9, 8, 5, 6)` en `(7, 8, 1, 6)`, dont toutes les etiquettes non singleton
(`7`, `8`, `6`) tombent dans la grande classe du temoin — sa ligne, comme
celle du kink `(1, 2, 10, 10)` (kink R1 exact : `e3 = e4`), ne porte plus que
sur la colonne de l'arc singleton `{1}` et sur la colonne supprimee de la
grande classe. Deux lignes proportionnelles : le rang tombe a 3 et tout
mineur `4 × 4` s'annule.

Le classique « tout mineur `(n-1) × (n-1)` de la matrice d'Alexander vaut
`± t^k · Δ` » suppose la matrice de rang `n - 1` ; le kink ajoute une
relation, et la normalisation designee (premiere ligne et derniere colonne
supprimees, **fixes**) ne survit pas a la chirurgie. Consequence pour la
section 1 : l'argument de reindexation du cas `i ≥ 1` devra soit s'entenir
de diagrammes sans kink, soit rendre le couple (ligne, colonne) supprime
adaptatif. La section 7 corrige cette consequence : le cas `i ≥ 1` change lui
aussi le mineur, et le critere « sans kink » ne suffit pas.
-/

/-- Determinant 4×4 generique, meme esprit que `det_two_aux` / `det_three_aux`
    de `Conway.lean` : expansion de Laplace le long de la premiere colonne, les
    mineurs 3×3 etant traites par `det_three_aux`. -/
theorem det_four_aux (A : Matrix (Fin 4) (Fin 4) (Polynomial ℤ)) :
    A.det = A 0 0 * (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det
          - A 1 0 * (A.submatrix (Fin.succAbove 1) (Fin.succAbove 0)).det
          + A 2 0 * (A.submatrix (Fin.succAbove 2) (Fin.succAbove 0)).det
          - A 3 0 * (A.submatrix (Fin.succAbove 3) (Fin.succAbove 0)).det := by
  rw [Matrix.det_succ_column_zero]
  simp (config := { decide := true }) [Fin.sum_univ_succ]
  simp (config := { decide := true }) [det_three_aux, Matrix.submatrix_apply,
    Fin.succAbove]
  ring

/-- Controle de la tranche 3 : cote X, le mineur designe du polynome signe
    (chiralite toute positive) vaut `t³ - t²` — il n'est pas degenere. C'est la
    contrepartie positive du controle negatif suivant : c'est bien la chirurgie
    qui effondre le mineur, pas une degenerescence anterieure. -/
theorem reidemeister3Connected_alexanderSigned_witness_X :
    alexanderPolynomialSigned
        { crossings := [⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
        [true, true, true, true, true]
      = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
  simp only [alexanderPolynomialSigned]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry,
    alexanderEntryNeg]
  ring

/-- Controle negatif de la tranche 3 : cote Y, **le meme mineur designe est
    identiquement nul** — la chirurgie R3 du temoin aligne la ligne du
    croisement reecrit `(7, 8, 1, 6)` sur celle du kink `(1, 2, 10, 10)`
    (toutes deux ne portent plus que sur l'arc singleton `{1}` et la grande
    classe supprimee), le rang tombe a 3 et le determinant s'annule (sonde :
    nullite pour les cinq colonnes supprimables et les 32 chiralites). La
    normalisation designee ne survit pas a la chirurgie sur un temoin porteur
    de kink — cf section 4 du module. -/
theorem reidemeister3Connected_alexanderSigned_witness_Y_zero :
    alexanderPolynomialSigned
        { crossings := [⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
        [true, true, true, true, true]
      = 0 := by
  simp only [alexanderPolynomialSigned]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry,
    alexanderEntryNeg]
/-! ## 5. Preservation generale de la partition d'arcs (premier verrou, #16650)

La chirurgie R3 connectee reecrit les trois croisements du triangle X en le
triangle Y. Lue sur les paires de passage-dessus `(e2, e4)` qui alimentent le
repli `arcPartition`, la chirurgie ne change que les **positions `i` et `i+1`**
de la liste de paires :

* triangle X — `⟨a₂,a₁,g₁,g₂⟩, ⟨a₃,g₁,g₃,b₃⟩, ⟨g₃,g₂,b₂,b₁⟩` — paires
  `(a₁,g₂), (g₁,b₃)`, puis `(g₂,b₁)` inchangee en position `i+2` ;
* triangle Y — `⟨a₃,b₃,g₃,g₁⟩, ⟨g₃,a₁,b₂,g₂⟩, ⟨g₁,g₂,a₂,b₁⟩` — paires
  `(b₃,g₁), (a₁,g₂)`, meme `(g₂,b₁)` en `i+2`.

Le passage de X a Y est donc exactement : une **transposition adjacente** des
deux premieres paires, composee d'une **symetrie interne** de la paire en
position `i` (`(g₁,b₃)` devenant `(b₃,g₁)`). La symetrie interne est absorbee
par `mergePair_symm` / `foldl_mergePair_swap` ; la transposition adjacente est
absorbee par la commutation au niveau des classes
`mergePair_mergePair_comm_equiv` (#17646) : les deux partitions intermediaires
different comme listes (contre-exemple documente sur #16650) mais portent la
meme relation « partager une classe ».

L'etape restante etablie ici : cette equivalence au niveau des classes
**traverse le reste du repli** — deux partitions qui portent la meme relation
SameClass la portent encore apres tout suffixe commun de fusions
(`sameRel_foldl`), sous l'hypothese `ClassesDisjoint` (garantie pour toute
partition issue du repli depuis les singletons, `foldl_partition_inv`).
Le resultat est la preservation **generale** de la partition d'arcs — le
« premier verrou » nomme en section 2, desormais etabli au niveau des classes.

Ce qui reste hors de ce theoreme : la remontee au niveau de la **matrice**.
Elle est amorcee en section 7 pour la partition prise **egale** (en listes) :
la congruence `Δ₂ = -t · Δ₁ + (t² - 1) · q` y est etablie sous cette
hypothese. De l'equivalence de classes a cette egalite, il manque une
permutation des colonnes du mineur, qui vaudrait la meme congruence au signe
pres.
-/

/-- Sous disjonction des classes, le premier disjonctif de la
    caracterisation de `SameClass` apres fusion se lit en `SameClass` purs :
    une classe commune qui n'est pas touchee, c'est `x ~ y` sans `x ~ u` ni
    `x ~ v` (l'unicite de la classe de `x` vient de la disjonction). -/
lemma exists_class_not_hit_iff {P : List (List Nat)} (hd : ClassesDisjoint P)
    {x y u v : Nat} :
    (∃ C ∈ P, x ∈ C ∧ y ∈ C ∧ ¬((C.contains u || C.contains v) = true)) ↔
      SameClass P x y ∧ ¬ SameClass P x u ∧ ¬ SameClass P x v := by
  constructor
  · rintro ⟨C, hC, hx, hy, hnot⟩
    refine ⟨⟨C, hC, hx, hy⟩, ?_, ?_⟩ <;> rintro ⟨D, hD, hxD, hzD⟩
    · by_cases hCD : C = D
      · have : (C.contains u || C.contains v) = true := by
          rw [hit_iff_mem]; exact Or.inl (by rw [hCD]; exact hzD)
        exact hnot this
      · exact hd C hC D hD hCD x hx hxD
    · by_cases hCD : C = D
      · have : (C.contains u || C.contains v) = true := by
          rw [hit_iff_mem]; exact Or.inr (by rw [hCD]; exact hzD)
        exact hnot this
      · exact hd C hC D hD hCD x hx hxD
  · rintro ⟨⟨C, hC, hx, hy⟩, h1, h2⟩
    refine ⟨C, hC, hx, hy, ?_⟩
    rw [hit_iff_mem]
    push_neg
    exact ⟨fun huC => h1 ⟨C, hC, hx, huC⟩, fun hvC => h2 ⟨C, hC, hx, hvC⟩⟩

/-- `SameClass` apres une fusion, caracterise uniquement en `SameClass` de la
    partition d'origine (sous disjonction des classes) : soit une classe
    commune hors du groupe fusionne, soit deux etiquettes happes par la
    fusion. C'est la forme qui rend l'equivalence de partitions transportable. -/
lemma sameClass_mergePair_iff_rel {P : List (List Nat)} (hd : ClassesDisjoint P)
    {u v x y : Nat} :
    SameClass (mergePair P u v) x y ↔
      (SameClass P x y ∧ ¬ SameClass P x u ∧ ¬ SameClass P x v) ∨
      ((SameClass P u x ∨ SameClass P v x) ∧ (SameClass P u y ∨ SameClass P v y)) := by
  rw [sameClass_mergePair_iff, exists_class_not_hit_iff hd,
    touches_iff_sameClass, touches_iff_sameClass]

/-- Deux partitions sont equivalentes quand elles portent la meme relation
    « partager une classe ». C'est le bon niveau d'invariance de `arcPartition`
    sous la chirurgie R3 : l'egalite des listes est refusee par le
    contre-exemple documente sur #16650, mais la relation de classes — celle
    dont la matrice d'Alexander depend — est preservee. -/
def SameRel (P Q : List (List Nat)) : Prop :=
  ∀ x y : Nat, SameClass P x y ↔ SameClass Q x y

/-- L'equivalence de partitions traverse une etape de fusion : la
    caracterisation `sameClass_mergePair_iff_rel` ne parle que de `SameClass`
    de la partition d'origine, donc deux partitions equivalentes le restent
    apres la meme fusion. -/
lemma sameRel_mergeStep {P Q : List (List Nat)} (hrel : SameRel P Q)
    (hdP : ClassesDisjoint P) (hdQ : ClassesDisjoint Q) (p : Nat × Nat) :
    SameRel (mergeStep P p) (mergeStep Q p) := by
  intro x y
  simp only [mergeStep]
  rw [sameClass_mergePair_iff_rel hdP, sameClass_mergePair_iff_rel hdQ]
  simp only [SameRel] at hrel
  simp only [hrel]

/-- L'equivalence de partitions traverse un repli complet : deux partitions
    equivalentes (et disjointes) le restent apres tout suffixe commun de
    fusions. -/
lemma sameRel_foldl {P Q : List (List Nat)} (hrel : SameRel P Q)
    (hdP : ClassesDisjoint P) (hdQ : ClassesDisjoint Q)
    (pairs : List (Nat × Nat)) :
    SameRel (pairs.foldl mergeStep P) (pairs.foldl mergeStep Q) := by
  induction pairs generalizing P Q with
  | nil => exact hrel
  | cons p ps ih =>
      rw [List.foldl_cons]
      exact ih (sameRel_mergeStep hrel hdP hdQ p)
        (classesDisjoint_mergePair hdP) (classesDisjoint_mergePair hdQ)

/-! ### Lecriture `List.set` en take/drop

La chirurgie etant un triple `List.set`, la lecture take/cons/drop de ces
reecritures est l'outil du decoupage du repli. Trois lemmes standards, prouves
par induction — les bornes sont necessaires : sur liste trop courte, `set`
est sans effet alors que le membre de droite tronque.
-/

/-- `List.set` en lecture take/cons/drop (indice borne). -/
lemma set_take_drop {α : Type} (l : List α) (i : Nat) (x : α)
    (h : i < l.length) :
    l.set i x = l.take i ++ [x] ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons a as ih =>
      rcases i with _ | j
      · simp
      · have hj : j < as.length := by simpa using h
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append,
          List.drop_succ_cons, ih j hj]

/-- Reecriture d'une valeur deja en place : `set` a l'indice borne avec la
    valeur courante est l'identite. -/
lemma set_get_self {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    l.set i (l.get ⟨i, h⟩) = l := by
  rw [set_take_drop l i _ h, take_cons_drop_eq l i h]

/-- Double `List.set` consecutif en lecture take/drop. -/
lemma set2_take_drop {α : Type} (l : List α) (i : Nat) (x₀ x₁ : α)
    (h1 : i + 1 < l.length) :
    (l.set i x₀).set (i + 1) x₁ = l.take i ++ [x₀, x₁] ++ l.drop (i + 2) := by
  induction l generalizing i with
  | nil => exact absurd h1 (Nat.not_lt_zero (i + 1))
  | cons a as ih =>
      rcases i with _ | j
      · have hA : 0 < as.length := by simpa using h1
        simp only [List.set_cons_zero, List.set_cons_succ, List.cons_append,
          List.drop_succ_cons, List.drop_drop, List.nil_append, List.cons_append]
        simpa using set_take_drop as 0 x₁ hA
      · have hj : j + 1 < as.length := by simpa using h1
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append,
          List.drop_succ_cons, ih j hj]

/-- Triple `List.set` consecutif en lecture take/drop — la forme exacte de la
    chirurgie R3 connectee lue sur la liste de paires. -/
lemma set3_take_drop {α : Type} (l : List α) (i : Nat) (x₀ x₁ x₂ : α)
    (h2 : i + 2 < l.length) :
    ((l.set i x₀).set (i + 1) x₁).set (i + 2) x₂ =
      l.take i ++ [x₀, x₁, x₂] ++ l.drop (i + 3) := by
  induction l generalizing i with
  | nil => exact absurd h2 (Nat.not_lt_zero (i + 2))
  | cons a as ih =>
      rcases i with _ | j
      · have hB : 0 + 1 < as.length := by
          simp only [List.length_cons] at h2 ⊢; omega
        have h2as := set2_take_drop as 0 x₁ x₂ hB
        simp only [List.set_cons_zero, List.set_cons_succ, List.cons_append]
        simpa using h2as
      · have hj : j + 2 < as.length := by
          simp only [List.length_cons] at h2 ⊢; omega
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append,
          List.drop_succ_cons, ih j hj]

/-- `map` commute a `List.set` : reecrire un croisement puis projeter, ou
    projeter puis reecrire la projection, donne la meme liste de paires. -/
lemma map_set {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
      rcases i with _ | j
      · simp
      · simpa using ih j

/-! ### `wf` donne `EdgesInRange`

La couverture des paires par les singletons (`crossings_covered_singles`)
exige `EdgesInRange` ; or la branche non degeneree de `wf` contient
exactement cette condition — l'extraire evite d'ajouter une hypothese ad hoc
aux mouvements de Reidemeister, qui portent deja `wf`. -/

/-- La branche non degeneree de `wf` contient exactement `EdgesInRange` : un
    diagramme bien forme non vide a toutes ses etiquettes dans la plage
    `1..numEdges`. -/
lemma wf_edgesInRange {d : KnotDiagram} (hne : d.crossings ≠ [])
    (hwf : d.wf = true) : EdgesInRange d := by
  simp only [KnotDiagram.wf, if_neg hne, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hwf
  intro c hc
  have hall : ∀ z ∈ [c.e1, c.e2, c.e3, c.e4], 1 ≤ z ∧ z ≤ d.numEdges := by
    intro z hz
    exact hwf.1 z (List.mem_flatMap.mpr ⟨c, hc, hz⟩)
  have h1 := hall c.e1 (by simp)
  have h2 := hall c.e2 (by simp)
  have h3 := hall c.e3 (by simp)
  have h4 := hall c.e4 (by simp)
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩

/-- Triple `List.set` consecutif qui re-set les valeurs deja en place :
    la chirurgie R3 vue cote `d₁` reecrit chaque position avec sa valeur
    courante. Lemme outil generique (termes closes sur des variables de
    liste), isole pour tenir le cout d'elaboration : la machinerie
    identite + decoupage s'elabore une fois pour toutes ici, sur des
    petits termes. -/
private lemma set3_self_decomp {α : Type} (L : List α) (i : Nat) (x₀ x₁ x₂ : α)
    (h0 : i < L.length) (h1 : i + 1 < L.length) (h2 : i + 2 < L.length)
    (e0 : L.get ⟨i, h0⟩ = x₀) (e1 : L.get ⟨i + 1, h1⟩ = x₁)
    (e2 : L.get ⟨i + 2, h2⟩ = x₂) :
    ((L.set i x₀).set (i + 1) x₁).set (i + 2) x₂ = L ∧
    ((L.set i x₀).set (i + 1) x₁).set (i + 2) x₂ =
      L.take i ++ [x₀, x₁, x₂] ++ L.drop (i + 3) := by
  have s0 : L.set i x₀ = L := by
    have hs := set_get_self L i h0
    rwa [e0] at hs
  have s1 : (L.set i x₀).set (i + 1) x₁ = L := by
    rw [s0]
    have hs := set_get_self L (i + 1) h1
    rwa [e1] at hs
  have s2 : ((L.set i x₀).set (i + 1) x₁).set (i + 2) x₂ = L := by
    rw [s1]
    have hs := set_get_self L (i + 2) h2
    rwa [e2] at hs
  exact ⟨s2, set3_take_drop L i x₀ x₁ x₂ h2⟩

/-- Pont get/map : la forme `List.get` (celle que produisent les `rw` de ce
    fichier) n'est pas celle de `List.getElem_map` (getElem), et le passage
    de la preuve de `i < l.length` a `i < (l.map f).length` exige un
    transport que `rw` refuse. Lemme generique par induction, isole ici pour
    garder des petits termes dans `pairs_append_forms`. -/
private lemma map_get_bridge {α β : Type} (f : α → β) (l : List α) (i : Nat)
    (h : i < l.length) (h' : i < (l.map f).length) :
    (l.map f).get ⟨i, h'⟩ = f (l.get ⟨i, h⟩) := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons a as ih =>
      rcases i with _ | j
      · simp
      · simpa using ih j (by simpa using h) (by simpa using h')


/-- Lecture de la chirurgie R3 sur les listes de paires (e2, e4) : les deux
    listes de paires de `d₁` et `d₂` partagent prefixe et suffixe, et ne
    different que sur deux positions consecutives — transposition adjacente
    `(a₁,g₂) (g₁,b₃)` vs `(b₃,g₁) (a₁,g₂)`. La couverture des singletons est
    transportee pour les deux milieux. Lemme intermediaire du theoreme
    `arcPartition_sameRel`, separe pour tenir le cout d'elaboration : le gros
    terme `d₁.crossings.map (fun c => (c.e2, c.e4))` est plie par `set`, et la
    machinerie identite/decoupage vit dans `set3_self_decomp`. -/
private lemma pairs_append_forms {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) :
    ∃ A B : List (Nat × Nat), ∃ a₁ b₁ b₃ g₁ g₂ : Nat,
      d₁.crossings.map (fun c => (c.e2, c.e4)) = A ++ [(a₁, g₂), (g₁, b₃), (g₂, b₁)] ++ B ∧
      d₂.crossings.map (fun c => (c.e2, c.e4)) = A ++ [(b₃, g₁), (a₁, g₂), (g₂, b₁)] ++ B ∧
      (∀ q ∈ A ++ [(a₁, g₂), (g₁, b₃)],
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2) ∧
      (∀ q ∈ A ++ [(b₃, g₁), (a₁, g₂)],
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
        Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2) := by
  obtain ⟨hwf₁, _, _, _, i, hi, a₁, a₂, a₃, b₁, b₂, b₃, g₁, g₂, g₃,
      hnd, hg0, hg1, hg2, hsurg⟩ := h
  have hne : d₁.crossings ≠ [] := by
    intro hc
    rw [hc] at hi
    exact absurd hi (Nat.not_lt_zero _)
  have hEIR := wf_edgesInRange hne hwf₁
  set L := d₁.crossings.map (fun c => (c.e2, c.e4)) with hL
  have hlen : L.length = d₁.crossings.length := by
    rw [hL]
    exact List.length_map _
  have hi0 : i < L.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hi2 : i + 2 < L.length := by omega
  have hic0 : i < d₁.crossings.length := by omega
  have hic1 : i + 1 < d₁.crossings.length := by omega
  have hic2 : i + 2 < d₁.crossings.length := hi
  have hg0' : d₁.crossings.get ⟨i, hic0⟩ = { e1 := a₂, e2 := a₁, e3 := g₁, e4 := g₂ } := hg0
  have hg1' : d₁.crossings.get ⟨i + 1, hic1⟩ = { e1 := a₃, e2 := g₁, e3 := g₃, e4 := b₃ } := hg1
  have hg2' : d₁.crossings.get ⟨i + 2, hic2⟩ = { e1 := g₃, e2 := g₂, e3 := b₂, e4 := b₁ } := hg2
  have hgp0 : L.get ⟨i, hi0⟩ = (a₁, g₂) := by
    show (d₁.crossings.map (fun c => (c.e2, c.e4))).get ⟨i, hi0⟩ = (a₁, g₂)
    rw [map_get_bridge _ _ _ hic0 hi0, hg0']
  have hgp1 : L.get ⟨i + 1, hi1⟩ = (g₁, b₃) := by
    show (d₁.crossings.map (fun c => (c.e2, c.e4))).get ⟨i + 1, hi1⟩ = (g₁, b₃)
    rw [map_get_bridge _ _ _ hic1 hi1, hg1']
  have hgp2 : L.get ⟨i + 2, hi2⟩ = (g₂, b₁) := by
    show (d₁.crossings.map (fun c => (c.e2, c.e4))).get ⟨i + 2, hi2⟩ = (g₂, b₁)
    rw [map_get_bridge _ _ _ hic2 hi2, hg2']
  have hpairs₂' : d₂.crossings.map (fun c => (c.e2, c.e4)) =
      ((L.set i (b₃, g₁)).set (i + 1) (a₁, g₂)).set (i + 2) (g₂, b₁) := by
    rw [hsurg, map_set, map_set, map_set]
  obtain ⟨s2eq, hdec₁⟩ :=
    set3_self_decomp L i (a₁, g₂) (g₁, b₃) (g₂, b₁) hi0 hi1 hi2 hgp0 hgp1 hgp2
  have hdec₂ : ((L.set i (b₃, g₁)).set (i + 1) (a₁, g₂)).set (i + 2) (g₂, b₁) =
      L.take i ++ [(b₃, g₁), (a₁, g₂), (g₂, b₁)] ++ L.drop (i + 3) :=
    set3_take_drop L i _ _ _ hi2
  have hP1 : L = L.take i ++ [(a₁, g₂), (g₁, b₃), (g₂, b₁)] ++ L.drop (i + 3) := by
    rw [← hdec₁, s2eq]
  have hP2 : d₂.crossings.map (fun c => (c.e2, c.e4)) =
      L.take i ++ [(b₃, g₁), (a₁, g₂), (g₂, b₁)] ++ L.drop (i + 3) := by
    rw [hpairs₂', hdec₂]
  have hmem0 : d₁.crossings.get ⟨i, hic0⟩ ∈ d₁.crossings := List.getElem_mem hic0
  have hmem1 : d₁.crossings.get ⟨i + 1, hic1⟩ ∈ d₁.crossings := List.getElem_mem hic1
  have hEIR0 := hEIR _ hmem0
  have hEIR1 := hEIR _ hmem1
  rw [hg0] at hEIR0
  rw [hg1] at hEIR1
  obtain ⟨_, _, ha₁, ha₁', hg₁lo, hg₁hi, hg₂lo, hg₂hi⟩ := hEIR0
  obtain ⟨_, _, _, _, _, _, hb₃lo, hb₃hi⟩ := hEIR1
  have hcovA : ∀ q ∈ L.take i,
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2 := by
    intro q hq
    refine crossings_covered_singles hEIR q ?_
    rw [← hL]
    exact List.mem_of_mem_take hq
  have hcovmid1 : ∀ q ∈ [(a₁, g₂), (g₁, b₃)],
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨covered_singles ha₁ ha₁', covered_singles hg₂lo hg₂hi⟩
    · exact ⟨covered_singles hg₁lo hg₁hi, covered_singles hb₃lo hb₃hi⟩
  have hcovmid2 : ∀ q ∈ [(b₃, g₁), (a₁, g₂)],
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.1 ∧
      Covered ((List.range d₁.numEdges).map (fun k => [k + 1])) q.2 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨covered_singles hb₃lo hb₃hi, covered_singles hg₁lo hg₁hi⟩
    · exact ⟨covered_singles ha₁ ha₁', covered_singles hg₂lo hg₂hi⟩
  refine ⟨L.take i, L.drop (i + 3), a₁, b₁, b₃, g₁, g₂, hP1, hP2, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hcovA q hq
    · exact hcovmid1 q hq
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hcovA q hq
    · exact hcovmid2 q hq


/-- **Preservation generale de la partition d'arcs sous R3 connecte**
    (premier verrou de #16650) : si `d₂` s'obtient de `d₁` par le move
    triangulaire, les deux partitions d'arcs portent la meme relation
    « partager une classe » — pour tout couple d'etiquettes, partager une
    classe dans `arcPartition d₁` et partager une classe dans `arcPartition d₂`
    sont equivalents. La forme liste n'est PAS preservee (contre-exemple
    documente sur #16650 : deux fusions consecutives de memes paires dans
    l'ordre inverse produisent des listes differentes) ; la forme classe —
    celle dont depend la matrice d'Alexander colonne par colonne — l'est. -/
theorem Reidemeister3Connected.arcPartition_sameRel {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) :
    SameRel (arcPartition d₁) (arcPartition d₂) := by
  obtain ⟨A, B, a₁, b₁, b₃, g₁, g₂, hP1, hP2, hcov1, hcov2⟩ := pairs_append_forms h
  obtain ⟨hwf₁, _, _, henum, _, _⟩ := h
  rw [arcPartition_eq, arcPartition_eq, hP1, hP2]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [← henum]
  set S := (List.range d₁.numEdges).map (fun k => [k + 1]) with hS
  have hfoldA1 : (A ++ [(a₁, g₂), (g₁, b₃)]).foldl mergeStep S =
      mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃) := by
    simp
  have hfoldA2 : (A ++ [(b₃, g₁), (a₁, g₂)]).foldl mergeStep S =
      mergeStep (mergeStep (A.foldl mergeStep S) (b₃, g₁)) (a₁, g₂) := by
    simp
  have hd1 := (foldl_partition_inv (P := S) (pairs := A ++ [(a₁, g₂), (g₁, b₃)])
    classesDisjoint_singles pairwise_singles hcov1).1
  have hd2 := (foldl_partition_inv (P := S) (pairs := A ++ [(b₃, g₁), (a₁, g₂)])
    classesDisjoint_singles pairwise_singles hcov2).1
  rw [hfoldA1] at hd1
  rw [hfoldA2] at hd2
  have hmid : SameRel (mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃))
      (mergeStep (mergeStep (A.foldl mergeStep S) (b₃, g₁)) (a₁, g₂)) := by
    intro x y
    have hq0 : mergeStep (A.foldl mergeStep S) (b₃, g₁) =
        mergeStep (A.foldl mergeStep S) (g₁, b₃) := by
      simp only [mergeStep]
      rw [mergePair_symm]
    show SameClass (mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃)) x y ↔ _
    rw [hq0]
    exact mergePair_mergePair_comm_equiv _ a₁ g₂ g₁ b₃ x y
  have hmid3 : SameRel
      (mergeStep (mergeStep (mergeStep (A.foldl mergeStep S) (a₁, g₂)) (g₁, b₃)) (g₂, b₁))
      (mergeStep (mergeStep (mergeStep (A.foldl mergeStep S) (b₃, g₁)) (a₁, g₂)) (g₂, b₁)) :=
    sameRel_mergeStep hmid hd1 hd2 (g₂, b₁)
  exact sameRel_foldl hmid3 (classesDisjoint_mergePair hd1)
    (classesDisjoint_mergePair hd2) B

/-- Corollaire de couverture : la relation de classes preservee donne
    l'equivalence des couvertures — une etiquette est portee par la partition
    d'arcs de `d₁` si et seulement si elle l'est par celle de `d₂`. -/
theorem Reidemeister3Connected.arcPartition_covered_iff {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) (z : Nat) :
    Covered (arcPartition d₁) z ↔ Covered (arcPartition d₂) z := by
  have heq := h.arcPartition_sameRel z z
  constructor
  · rintro ⟨C, hC, hz⟩
    obtain ⟨D, hD, hzD, _⟩ := heq.mp ⟨C, hC, hz, hz⟩
    exact ⟨D, hD, hzD⟩
  · rintro ⟨D, hD, hzD⟩
    obtain ⟨C, hC, hz, _⟩ := heq.mpr ⟨D, hD, hzD, hzD⟩
    exact ⟨C, hC, hz⟩

/-! ## 6. L'invariance naive est refutee (forme explicite, acceptance de #16650)

La section 4 a mesure les deux valeurs du mineur designe du temoin pour la
**meme** donnee de chiralite `[true, true, true, true, true]` : cote X,
`t³ - t²` (theoreme temoin de la brique 4) ; cote Y, `0` — la chirurgie
aligne la ligne du croisement reecrit sur celle du kink, le rang tombe a 3,
et **tout** mineur 4×4 s'annule. Aucune unite `ε · t^k` ne relie `t³ - t²`
a `0` : c'est la refutation formelle de l'invariance « a une unite pres »
pour `alexanderPolynomialSigned` sur les diagrammes porteurs de kink.

Le temoin est R3-connecte (`reidemeister3Connected_satisfiable`) : le
contre-exemple est interne au lake, kernel-verifie, sans hypothese
supplementaire. Portee — ce que la refutation ne dit pas :

* le cas `i ≥ 1` (section 1) n'est pas touche par ce temoin : son triangle est
  en position `0` et ses tetes different. La section 7 le traite a part et
  aboutit a la meme conclusion : hors de la ligne supprimee, sur un temoin sans
  kink, le mineur designe n'est pas invariant a une unite pres non plus ;
* la piste « diagrammes sans kink » ne suffit pas (section 7) : il reste a
  prendre l'hypothese de rang `n - 1` du classique (rappelee en section 4), ou
  a rendre le couple (ligne, colonne) supprime adaptatif ;
* la remontee au niveau de la matrice (fin de section 5) ne repare pas la
  refutation : le contre-exemple partage deja la **meme** partition d'arcs
  des deux cotes (controle de la section 3), la chirurgie n'y joue donc pas
  sur les colonnes — c'est la **ligne** reecrite qui s'aligne sur celle du
  kink.
-/

/-- Refutation explicite de l'invariance « a une unite pres » : sur la paire
    temoin R3-connectee, pour la donnee de chiralite commune `[true, true,
    true, true, true]`, aucune unite `ε · t^k` (`ε = ±1`) ne relie les deux
    valeurs du polynome signe — cote X `t³ - t²` (non nul : valeur `4` en
    `2`), cote Y `0`. C'est la reponse a la branche « ou refutation
    documentee et motivee » de l'acceptance de #16650. -/
theorem reidemeister3Connected_alexanderSigned_witness_not_unit_related :
    ¬ ∃ (k : ℕ) (ε : ℤ), ε * ε = 1 ∧
      alexanderPolynomialSigned
        { crossings := [⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩,
                        ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
        [true, true, true, true, true]
      = Polynomial.C ε * Polynomial.X ^ k *
        alexanderPolynomialSigned
          { crossings := [⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩,
                          ⟨1, 2, 10, 10⟩, ⟨3, 4, 5, 6⟩], numEdges := 10 }
          [true, true, true, true, true] := by
  rintro ⟨k, ε, -, h⟩
  rw [reidemeister3Connected_alexanderSigned_witness_X,
    reidemeister3Connected_alexanderSigned_witness_Y_zero, mul_zero] at h
  have h2 := congrArg (Polynomial.eval (2 : ℤ)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_zero] at h2
  norm_num at h2

/-- **L'invariance naive de `alexanderPolynomialSigned` est refutee** : il
    existe une paire de diagrammes R3-connectes et une donnee de chiralite
    commune pour lesquelles aucune unite `ε · t^k` ne relie les deux valeurs
    du polynome signe. Le couple temoin de
    `reidemeister3Connected_satisfiable` suffit — forme existentielle de la
    refutation ponctuelle ci-dessus. -/
theorem reidemeister3Connected_alexanderSigned_invariance_refuted :
    ∃ (d₁ d₂ : KnotDiagram) (s : List Bool),
      Reidemeister3Connected d₁ d₂ ∧
      ¬ ∃ (k : ℕ) (ε : ℤ), ε * ε = 1 ∧
        alexanderPolynomialSigned d₁ s =
          Polynomial.C ε * Polynomial.X ^ k * alexanderPolynomialSigned d₂ s :=
  ⟨_, _, [true, true, true, true, true], reidemeister3Connected_satisfiable,
    reidemeister3Connected_alexanderSigned_witness_not_unit_related⟩

/-! ## 7. Le mecanisme de lignes du triangle : congruence modulo `t² - 1`

La section 1 attendait d'un triangle hors de la ligne supprimee (`i ≥ 1`) un
mineur invariant « au transport des colonnes pres ». Cette section etablit la
forme exacte du changement et corrige cette attente : **le mineur designe
n'est pas invariant**, ni hors de la ligne supprimee, ni sans kink.

**L'enonce.** Sous trois hypotheses laterales — signes uniformes (le lemme
interne n'a besoin que de l'egalite des trois signes du triangle), partition
d'arcs preservee (`arcPartition d₁ = arcPartition d₂`), tete de liste
preservee — un move `Reidemeister3Connected` reecrit le mineur designe
selon

    Δ₂ = -t · Δ₁ + (t² - 1) · q

pour un polynome `q` explicite
(`Reidemeister3Connected.alexanderSigned_triangle_congruence`). La valeur en
`-1` est donc invariante, pour le polynome signe comme pour le polynome non
signe `alexanderPolynomialAux`.

**Le mecanisme.** Trois identites de lignes, lues sur une classe `C` de la
partition d'arcs commune. Elles valent pour les trois positions du triangle :

* position `i` — la ligne de `⟨a₃, b₃, g₃, g₁⟩` (triangle Y) egale celle de
  `⟨a₃, g₁, g₃, b₃⟩` (triangle X) : memes arcs du dessous, meme paire du
  dessus a l'ordre pres, pour tout signe ;
* position `i + 1` — la ligne de `⟨g₃, a₁, b₂, g₂⟩` (Y) egale celle de
  `⟨g₃, g₂, b₂, b₁⟩` (X), parce que `a₁` et `b₁` sont sur l'arc de `g₂`
  (`arcPartition_sameClass_overStrand`), pour tout signe ;
* position `i + 2` — la ligne de `⟨g₁, g₂, a₂, b₁⟩` (Y) egale `-t` fois celle
  de `⟨a₂, a₁, g₁, g₂⟩` (X), plus `(t² - 1)` fois une ligne de correction, les
  deux croisements portant le meme signe.

La matrice du mineur cote `d₂` est donc celle du cycle des trois lignes de
`d₁` (`i` recoit `i + 1`, `i + 1` recoit `i + 2`, `i + 2` recoit `i`), dont
le determinant est celui de `d₁` (`det_row_cycle3`), avec une seule ligne
retablie : la linearite du determinant par rapport a une ligne donne la
congruence, `q` etant le determinant du cycle muni de la seule ligne de
correction.

**Les deux hypotheses laterales.** Sous tete de liste preservee, un triangle en
position `0` est impossible : la tete serait a la fois `⟨a₂, a₁, g₁, g₂⟩` et
`⟨a₃, b₃, g₃, g₁⟩`, ce que refuse `List.Nodup` des neuf labels. Le cas `i = 0`
de la section 1 est donc vide sous cette hypothese, et l'identite de la
position `i + 2` ne fait jamais intervenir la ligne supprimee. Sans elle,
l'identite met en jeu une ligne absente du mineur : rien n'est dit ici. La
partition d'arcs est prise egale (en listes), non equivalente comme en
section 5 : les entrees ne dependent que de l'appartenance a une classe, et le
passage de `arcPartition_sameRel` a une permutation des colonnes (un signe)
reste a ecrire.

**Le kink n'est pas le coupable.** Sur une paire sans kink — triangle en
position `1`, partition d'arcs et tete communes — le mineur passe de `-t²` a
`t⁴ - t² + t` : aucune unite `ε · t^k` ne relie les deux
(`reidemeister3Connected_alexanderSigned_invariance_refuted_kinkfree`). La
refutation de la section 6 vaut sans l'hypothese « diagrammes sans kink », et
la variante positive cherchee n'est pas une invariance a une unite pres du
mineur designe.
-/

/-- La ligne d'Alexander signee d'un croisement ne depend pas de l'ordre de la
    paire du dessus : deux croisements de memes arcs du dessous (`e1`, `e3`) et
    de meme paire du dessus (`e2`, `e4`) ont la meme ligne, pour tout signe. -/
lemma alexanderEntrySigned_overPairSwap (c c' : PDCrossing) (s : Bool) (C : List Nat)
    (h1 : c.e1 = c'.e1) (h3 : c.e3 = c'.e3) (h2 : c.e2 = c'.e4) (h4 : c.e4 = c'.e2) :
    alexanderEntrySigned c s C = alexanderEntrySigned c' s C := by
  cases s <;>
    simp [alexanderEntrySigned, alexanderEntry, alexanderEntryNeg, h1, h3, h2, h4,
      Bool.or_comm]

/-- Position `i + 1` du triangle : la ligne de `⟨g₃, a₁, b₂, g₂⟩` (triangle Y)
    egale celle de `⟨g₃, g₂, b₂, b₁⟩` (triangle X) des que `a₁` et `b₁`
    appartiennent a la classe de `g₂`, pour tout signe. -/
lemma alexanderEntrySigned_triangleMiddle (s : Bool) (C : List Nat) (a₁ b₁ b₂ g₂ g₃ : Nat)
    (hga : C.contains a₁ = C.contains g₂) (hgb : C.contains b₁ = C.contains g₂) :
    alexanderEntrySigned ⟨g₃, a₁, b₂, g₂⟩ s C = alexanderEntrySigned ⟨g₃, g₂, b₂, b₁⟩ s C := by
  cases s <;>
    simp only [alexanderEntrySigned, alexanderEntry, alexanderEntryNeg, hga, hgb,
      Bool.or_self]

/-- Position `i + 2` du triangle : `t` fois la ligne de `⟨a₂, a₁, g₁, g₂⟩`
    (triangle X) plus la ligne de `⟨g₁, g₂, a₂, b₁⟩` (triangle Y) valent
    `(t² - 1)` fois une ligne de correction, pour un meme signe `s` des deux
    croisements. La correction ne depend que de la classe `C` : `[a₂] - [a₁]`
    pour un croisement positif, `[a₁] - [g₁]` sinon. -/
lemma alexanderEntrySigned_triangleFoot (s : Bool) (C : List Nat) (a₁ a₂ b₁ g₁ g₂ : Nat)
    (hga : C.contains a₁ = C.contains g₂) (hgb : C.contains b₁ = C.contains g₂) :
    (Polynomial.X : Polynomial ℤ) • alexanderEntrySigned ⟨a₂, a₁, g₁, g₂⟩ s C
        + alexanderEntrySigned ⟨g₁, g₂, a₂, b₁⟩ s C =
      (Polynomial.X ^ 2 - 1 : Polynomial ℤ) •
        (if s then
          (if C.contains a₂ then (1 : Polynomial ℤ) else 0)
            - if C.contains a₁ then (1 : Polynomial ℤ) else 0
          else
          (if C.contains a₁ then (1 : Polynomial ℤ) else 0)
            - if C.contains g₁ then (1 : Polynomial ℤ) else 0) := by
  cases s <;>
    simp only [alexanderEntrySigned, if_true, alexanderEntry, alexanderEntryNeg, hga,
      hgb, Bool.or_self, smul_eq_mul] <;>
    cases h2 : C.contains a₂ <;> cases h1 : C.contains g₁ <;> cases hg : C.contains g₂ <;>
    simp (config := { decide := true }) <;> ring

/-! ### Appartenance a une classe sous disjonction -/

/-- Sous disjonction des classes, deux etiquettes d'une meme classe
    appartiennent exactement aux memes classes : l'appartenance ne depend que de
    la classe de l'etiquette. -/
lemma contains_of_sameClass {P : List (List Nat)} (hd : ClassesDisjoint P) {x y : Nat}
    (hsc : SameClass P x y) {C : List Nat} (hC : C ∈ P) :
    C.contains x = C.contains y := by
  obtain ⟨D, hD, hxD, hyD⟩ := hsc
  have key : x ∈ C ↔ y ∈ C := by
    by_cases hCD : C = D
    · subst hCD
      simp [hxD, hyD]
    · have hx : x ∉ C := fun hxC => hd C hC D hD hCD x hxC hxD
      have hy : y ∉ C := fun hyC => hd C hC D hD hCD y hyC hyD
      simp [hx, hy]
  by_cases hxC : x ∈ C
  · have hyC : y ∈ C := key.mp hxC
    simp [hxC, hyC]
  · have hyC : y ∉ C := fun hyC => hxC (key.mpr hyC)
    simp [hxC, hyC]

/-! ### Depliage sur un diagramme non vide -/

/-- Depliage du polynome signe sur un diagramme non vide : determinant du mineur
    designe, sous la condition de cardinal `arcs = rest + 1`. Egalite
    definitionnelle. -/
lemma alexanderPolynomialSigned_cons (c : PDCrossing) (rest : List PDCrossing) (n : Nat)
    (signs : List Bool) :
    alexanderPolynomialSigned ⟨c :: rest, n⟩ signs =
      if (arcPartition ⟨c :: rest, n⟩).length = rest.length + 1 then
        (Matrix.of fun (k j : Fin rest.length) =>
          alexanderEntrySigned ((rest[k.1]?).getD ⟨1, 1, 1, 1⟩)
            ((signs[k.1 + 1]?).getD true) (((arcPartition ⟨c :: rest, n⟩)[j.1]?).getD [])).det
      else 0 := rfl

/-- Sans donnee de signes, le polynome signe est le polynome non signe
    `alexanderPolynomialAux` : le `getD true` designe la convention positive. -/
lemma alexanderPolynomialSigned_nil_signs (d : KnotDiagram) :
    alexanderPolynomialSigned d [] = alexanderPolynomialAux d := rfl

/-! ### Cycle de trois lignes consecutives : le determinant est inchange -/

/-- Le cycle de trois lignes consecutives `i`, `i + 1`, `i + 2` (la ligne `i`
    recoit `i + 1`, `i + 1` recoit `i + 2`, `i + 2` recoit `i`) ne change pas le
    determinant : c'est la composee de deux transpositions de lignes. -/
lemma det_row_cycle3 {m : Nat} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin m) R)
    (i : Nat) (hi : i + 2 < m) :
    (Matrix.of fun (k j : Fin m) =>
      if k.1 = i then M ⟨i + 1, by omega⟩ j
      else if k.1 = i + 1 then M ⟨i + 2, hi⟩ j
      else if k.1 = i + 2 then M ⟨i, by omega⟩ j
      else M k j).det = M.det := by
  have hi1 : i + 1 < m := by omega
  have hi0 : i < m := by omega
  have hneA : (⟨i + 1, hi1⟩ : Fin m) ≠ ⟨i + 2, hi⟩ := by
    intro hh
    have hv : i + 1 = i + 2 := congrArg Fin.val hh
    omega
  have hneB : (⟨i, hi0⟩ : Fin m) ≠ ⟨i + 1, hi1⟩ := by
    intro hh
    have hv : i = i + 1 := congrArg Fin.val hh
    omega
  have hneC : (⟨i, hi0⟩ : Fin m) ≠ ⟨i + 2, hi⟩ := by
    intro hh
    have hv : i = i + 2 := congrArg Fin.val hh
    omega
  have hP : (Matrix.of fun (k j : Fin m) =>
      if k.1 = i then M ⟨i + 1, hi1⟩ j
      else if k.1 = i + 1 then M ⟨i + 2, hi⟩ j
      else if k.1 = i + 2 then M ⟨i, hi0⟩ j
      else M k j)
      = (M.submatrix (Equiv.swap ⟨i, hi0⟩ ⟨i + 1, hi1⟩) id).submatrix
          (Equiv.swap ⟨i + 1, hi1⟩ ⟨i + 2, hi⟩) id := by
    ext k j
    show (if k.1 = i then M ⟨i + 1, hi1⟩ j
        else if k.1 = i + 1 then M ⟨i + 2, hi⟩ j
        else if k.1 = i + 2 then M ⟨i, hi0⟩ j
        else M k j)
      = M (Equiv.swap ⟨i, hi0⟩ ⟨i + 1, hi1⟩
          (Equiv.swap ⟨i + 1, hi1⟩ ⟨i + 2, hi⟩ k)) j
    by_cases hk : k.1 = i
    · have hk' : k = ⟨i, hi0⟩ := Fin.ext hk
      subst hk'
      rw [if_pos rfl, Equiv.swap_apply_of_ne_of_ne hneB hneC, Equiv.swap_apply_left]
    · rw [if_neg hk]
      by_cases hk1 : k.1 = i + 1
      · have hk' : k = ⟨i + 1, hi1⟩ := Fin.ext hk1
        subst hk'
        rw [if_pos rfl, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hneC.symm hneA.symm]
      · rw [if_neg hk1]
        by_cases hk2 : k.1 = i + 2
        · have hk' : k = ⟨i + 2, hi⟩ := Fin.ext hk2
          subst hk'
          rw [if_pos rfl, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · rw [if_neg hk2]
          have h1 : k ≠ ⟨i, hi0⟩ := fun hh => hk (congrArg Fin.val hh)
          have h2 : k ≠ ⟨i + 1, hi1⟩ := fun hh => hk1 (congrArg Fin.val hh)
          have h3 : k ≠ ⟨i + 2, hi⟩ := fun hh => hk2 (congrArg Fin.val hh)
          rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [hP, Matrix.det_permute, Matrix.det_permute, Equiv.Perm.sign_swap hneA,
    Equiv.Perm.sign_swap hneB]
  simp

/-! ### Congruence matricielle sur des listes de croisements -/

/-- Forme du theoreme de congruence sur les listes de croisements, avec les
    hypotheses les plus faibles : seuls les trois signes du triangle doivent
    coincider. Le triangle occupe `rest₁[i]`, `rest₁[i + 1]`, `rest₁[i + 2]`,
    derriere la tete `c₀`. -/
private lemma alexanderSigned_triangle_lists (c₀ : PDCrossing) (rest₁ : List PDCrossing)
    (n₁ n₂ : Nat) (i : Nat) (hi : i + 2 < rest₁.length)
    (a₁ a₂ a₃ b₁ b₂ b₃ g₁ g₂ g₃ : Nat)
    (hg0 : rest₁[i]? = some ⟨a₂, a₁, g₁, g₂⟩)
    (hg1 : rest₁[i + 1]? = some ⟨a₃, g₁, g₃, b₃⟩)
    (hg2 : rest₁[i + 2]? = some ⟨g₃, g₂, b₂, b₁⟩)
    (hclasses : ∀ C ∈ arcPartition ⟨c₀ :: rest₁, n₁⟩,
      C.contains a₁ = C.contains g₂ ∧ C.contains b₁ = C.contains g₂)
    (harcs : arcPartition ⟨c₀ :: rest₁, n₁⟩ =
      arcPartition ⟨c₀ :: ((rest₁.set i ⟨a₃, b₃, g₃, g₁⟩).set (i + 1)
        ⟨g₃, a₁, b₂, g₂⟩).set (i + 2) ⟨g₁, g₂, a₂, b₁⟩, n₂⟩)
    (signs : List Bool)
    (hsign : (signs[i + 2]?).getD true = (signs[i + 1]?).getD true ∧
      (signs[i + 3]?).getD true = (signs[i + 2]?).getD true) :
    ∃ q : Polynomial ℤ,
      alexanderPolynomialSigned ⟨c₀ :: ((rest₁.set i ⟨a₃, b₃, g₃, g₁⟩).set (i + 1)
          ⟨g₃, a₁, b₂, g₂⟩).set (i + 2) ⟨g₁, g₂, a₂, b₁⟩, n₂⟩ signs =
        -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialSigned ⟨c₀ :: rest₁, n₁⟩ signs
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • q := by
  rw [alexanderPolynomialSigned_cons, alexanderPolynomialSigned_cons, ← harcs]
  simp only [List.length_set]
  by_cases hcard : (arcPartition ⟨c₀ :: rest₁, n₁⟩).length = rest₁.length + 1
  · rw [if_pos hcard, if_pos hcard]
    set A := arcPartition ⟨c₀ :: rest₁, n₁⟩ with hA
    set rest₂ := ((rest₁.set i ⟨a₃, b₃, g₃, g₁⟩).set (i + 1) ⟨g₃, a₁, b₂, g₂⟩).set (i + 2)
      ⟨g₁, g₂, a₂, b₁⟩ with hrest₂
    have hlen : rest₂.length = rest₁.length := by
      rw [hrest₂]; simp only [List.length_set]
    rw [hlen]
    obtain ⟨hs12, hs23⟩ := hsign
    rw [hs12] at hs23
    set s := (signs[i + 1]?).getD true with hsdef
    have hsi : (signs[i + 1]?).getD true = s := hsdef.symm
    have hsii : (signs[i + 1 + 1]?).getD true = s := hs12
    have hsiii : (signs[i + 2 + 1]?).getD true = s := hs23
    let w : Fin rest₁.length → Polynomial ℤ := fun j =>
      if s then (if ((A[j.1]?).getD []).contains a₂ then (1 : Polynomial ℤ) else 0)
          - if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0
        else (if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0)
          - if ((A[j.1]?).getD []).contains g₁ then (1 : Polynomial ℤ) else 0
    let M₁ : Matrix (Fin rest₁.length) (Fin rest₁.length) (Polynomial ℤ) :=
      Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₁[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])
    let M₂ : Matrix (Fin rest₁.length) (Fin rest₁.length) (Polynomial ℤ) :=
      Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])
    let P : Matrix (Fin rest₁.length) (Fin rest₁.length) (Polynomial ℤ) :=
      Matrix.of fun (k j : Fin rest₁.length) =>
        if k.1 = i then M₁ ⟨i + 1, by omega⟩ j
        else if k.1 = i + 1 then M₁ ⟨i + 2, hi⟩ j
        else if k.1 = i + 2 then M₁ ⟨i, by omega⟩ j
        else M₁ k j
    refine ⟨(P.updateRow ⟨i + 2, hi⟩ w).det, ?_⟩
    have hM₂ : (Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])) = M₂ := rfl
    have hM₁ : (Matrix.of fun (k j : Fin rest₁.length) =>
        alexanderEntrySigned ((rest₁[k.1]?).getD ⟨1, 1, 1, 1⟩) ((signs[k.1 + 1]?).getD true)
          ((A[j.1]?).getD [])) = M₁ := rfl
    rw [hM₂, hM₁]
    have hi1 : i + 1 < rest₁.length := by omega
    have hi0 : i < rest₁.length := by omega
    have hAsub : ∀ j : Fin rest₁.length, ∃ C ∈ A, A[j.1]? = some C := by
      intro j
      have hj : j.1 < A.length := by rw [hA]; rw [hcard]; exact Nat.lt_succ_of_lt j.isLt
      refine ⟨A[j.1], List.getElem_mem hj, ?_⟩
      exact List.getElem?_eq_getElem hj
    have hcl : ∀ C ∈ A, C.contains a₁ = C.contains g₂ ∧ C.contains b₁ = C.contains g₂ := by
      rw [hA]
      exact hclasses
    have hrow0 : rest₂[i]? = some ⟨a₃, b₃, g₃, g₁⟩ := by
      rw [hrest₂]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact List.getElem?_set_self (by omega)
    have hrow1 : rest₂[i + 1]? = some ⟨g₃, a₁, b₂, g₂⟩ := by
      rw [hrest₂]
      rw [List.getElem?_set]
      rw [if_neg (by omega)]
      exact List.getElem?_set_self (by simp only [List.length_set]; omega)
    have hrow2 : rest₂[i + 2]? = some ⟨g₁, g₂, a₂, b₁⟩ := by
      rw [hrest₂]
      exact List.getElem?_set_self (by simp only [List.length_set]; omega)
    have hrow_other : ∀ k : Fin rest₁.length, k.1 ≠ i → k.1 ≠ i + 1 → k.1 ≠ i + 2 →
        rest₂[k.1]? = rest₁[k.1]? := by
      intro k hk0 hk1 hk2
      rw [hrest₂]
      simp only [List.getElem?_set]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hR0 : ∀ (k j : Fin rest₁.length), k.1 = i →
        M₂ k j = M₁ ⟨i + 1, hi1⟩ j := by
      intro k j hk
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = alexanderEntrySigned ((rest₁[i + 1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[i + 1 + 1]?).getD true) ((A[j.1]?).getD [])
      rw [hk, hrow0, hg1]
      simp only [hsi, hsii, Option.getD_some]
      exact alexanderEntrySigned_overPairSwap _ _ _ _ rfl rfl rfl rfl
    have hR1 : ∀ (k j : Fin rest₁.length), k.1 = i + 1 →
        M₂ k j = M₁ ⟨i + 2, hi⟩ j := by
      intro k j hk
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = alexanderEntrySigned ((rest₁[i + 2]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[i + 2 + 1]?).getD true) ((A[j.1]?).getD [])
      rw [hk, hrow1, hg2]
      simp only [hsii, hsiii, Option.getD_some]
      obtain ⟨C, hC, hCj⟩ := hAsub j
      rw [hCj]
      simp only [Option.getD_some]
      exact alexanderEntrySigned_triangleMiddle _ C a₁ b₁ b₂ g₂ g₃ (hcl C hC).1 (hcl C hC).2
    have hR2 : ∀ (k j : Fin rest₁.length), k.1 = i + 2 →
        M₂ k j = -(Polynomial.X : Polynomial ℤ) • M₁ ⟨i, hi0⟩ j
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • w j := by
      intro k j hk
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = -(Polynomial.X : Polynomial ℤ) •
            alexanderEntrySigned ((rest₁[i]?).getD ⟨1, 1, 1, 1⟩) ((signs[i + 1]?).getD true)
              ((A[j.1]?).getD [])
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • w j
      rw [hk, hrow2, hg0]
      simp only [hsiii, hsi, Option.getD_some]
      rw [show w j = (if s then
            (if ((A[j.1]?).getD []).contains a₂ then (1 : Polynomial ℤ) else 0)
              - if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0
            else
            (if ((A[j.1]?).getD []).contains a₁ then (1 : Polynomial ℤ) else 0)
              - if ((A[j.1]?).getD []).contains g₁ then (1 : Polynomial ℤ) else 0) from rfl]
      obtain ⟨C, hC, hCj⟩ := hAsub j
      rw [hCj]
      simp only [Option.getD_some]
      have h := alexanderEntrySigned_triangleFoot s C a₁ a₂ b₁ g₁ g₂ (hcl C hC).1 (hcl C hC).2
      linear_combination h
    have hRk : ∀ (k j : Fin rest₁.length), k.1 ≠ i → k.1 ≠ i + 1 → k.1 ≠ i + 2 →
        M₂ k j = M₁ k j := by
      intro k j hk0 hk1 hk2
      show alexanderEntrySigned ((rest₂[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
        = alexanderEntrySigned ((rest₁[k.1]?).getD ⟨1, 1, 1, 1⟩)
          ((signs[k.1 + 1]?).getD true) ((A[j.1]?).getD [])
      rw [hrow_other k hk0 hk1 hk2]
    have hPdef : ∀ (k j : Fin rest₁.length), P k j =
        if k.1 = i then M₁ ⟨i + 1, hi1⟩ j
        else if k.1 = i + 1 then M₁ ⟨i + 2, hi⟩ j
        else if k.1 = i + 2 then M₁ ⟨i, hi0⟩ j
        else M₁ k j := fun k j => rfl
    have hM₂eq : M₂ = P.updateRow ⟨i + 2, hi⟩
        ((-(Polynomial.X : Polynomial ℤ)) • P ⟨i + 2, hi⟩
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • w) := by
      refine Matrix.ext (fun k j => ?_)
      by_cases hk2 : k.1 = i + 2
      · have hkr : k = ⟨i + 2, hi⟩ := Fin.ext hk2
        subst hkr
        rw [Matrix.updateRow_self]
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [hPdef]
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact hR2 ⟨i + 2, hi⟩ j rfl
      · rw [Matrix.updateRow_ne (by intro hh; exact hk2 (congrArg Fin.val hh))]
        by_cases hk0 : k.1 = i
        · rw [hPdef, if_pos hk0]
          exact hR0 k j hk0
        · rw [hPdef, if_neg hk0]
          by_cases hk1 : k.1 = i + 1
          · rw [if_pos hk1]
            exact hR1 k j hk1
          · rw [if_neg hk1]
            rw [if_neg hk2]
            exact hRk k j hk0 hk1 hk2
    have hPdet : P.det = M₁.det := det_row_cycle3 M₁ i hi
    rw [hM₂eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self, hPdet]
    simp only [smul_eq_mul]
  · exact ⟨0, by simp [hcard]⟩

/-! ### Le theoreme de congruence et ses corollaires -/

/-- **Congruence du mineur designe sous R3 connecte** (etape de preuve de la
    reformulation de l'invariance, #2874) : si `d₂` s'obtient de `d₁` par le
    move triangulaire, pour des signes uniformes, avec la meme partition d'arcs
    et la meme tete de liste, alors `Δ₂ = -t · Δ₁ + (t² - 1) · q` pour un
    polynome `q` explicite. Le mineur designe n'est pas invariant par le move :
    ce qui le traverse est sa classe modulo `t² - 1`, a l'unite `-t` pres. -/
theorem Reidemeister3Connected.alexanderSigned_triangle_congruence {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) (signs : List Bool)
    (hsign : ∀ k : Nat, (signs[k]?).getD true = (signs[0]?).getD true)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    ∃ q : Polynomial ℤ,
      alexanderPolynomialSigned d₂ signs =
        -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialSigned d₁ signs
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • q := by
  obtain ⟨hwf₁, _, _, _, i, hi, a₁, a₂, a₃, b₁, b₂, b₃, g₁, g₂, g₃, hnd,
    hg0, hg1, hg2, hsurg⟩ := h
  obtain ⟨crs₁, n₁⟩ := d₁
  obtain ⟨crs₂, n₂⟩ := d₂
  simp only at hg0 hg1 hg2 hi hsurg hhead
  cases crs₁ with
  | nil =>
      simp only [List.length_nil] at hi
      omega
  | cons c₀ rest₁ =>
      simp only [List.length_cons] at hi
      by_cases hiz : i = 0
      · subst hiz
        exfalso
        have hm0 : c₀ = ⟨a₂, a₁, g₁, g₂⟩ := by simpa using hg0
        have hi' : 0 + 2 < (c₀ :: rest₁).length := by simp only [List.length_cons]; omega
        have hs := set3_take_drop (c₀ :: rest₁) 0 ⟨a₃, b₃, g₃, g₁⟩ ⟨g₃, a₁, b₂, g₂⟩
          ⟨g₁, g₂, a₂, b₁⟩ hi'
        rw [hsurg, hs] at hhead
        simp only [List.take_zero, List.nil_append, List.head?_cons] at hhead
        have heq : c₀ = ⟨a₃, b₃, g₃, g₁⟩ := Option.some.inj hhead
        rw [hm0] at heq
        have h23 : a₂ = a₃ := congrArg PDCrossing.e1 heq
        have hnot := (List.nodup_cons.mp hnd).1
        rw [h23] at hnot
        exact hnot (by simp)
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp only [List.set_cons_succ] at hsurg
        have hiR : i' + 2 < rest₁.length := by omega
        have hi1c : i' + 1 < (c₀ :: rest₁).length := by simp only [List.length_cons]; omega
        have hi2c : i' + 1 + 1 < (c₀ :: rest₁).length := by
          simp only [List.length_cons]; omega
        have hi3c : i' + 1 + 2 < (c₀ :: rest₁).length := by
          simp only [List.length_cons]; omega
        have hg0' : rest₁[i']? = some ⟨a₂, a₁, g₁, g₂⟩ := by
          have h1 := List.getElem?_eq_getElem (l := c₀ :: rest₁) (i := i' + 1) hi1c
          rw [List.getElem?_cons_succ] at h1
          rw [h1]
          exact congrArg some hg0
        have hg1' : rest₁[i' + 1]? = some ⟨a₃, g₁, g₃, b₃⟩ := by
          have h1 := List.getElem?_eq_getElem (l := c₀ :: rest₁) (i := i' + 1 + 1) hi2c
          rw [List.getElem?_cons_succ] at h1
          rw [h1]
          exact congrArg some hg1
        have hg2' : rest₁[i' + 2]? = some ⟨g₃, g₂, b₂, b₁⟩ := by
          have h1 := List.getElem?_eq_getElem (l := c₀ :: rest₁) (i := i' + 1 + 2) hi3c
          rw [List.getElem?_cons_succ] at h1
          rw [h1]
          exact congrArg some hg2
        have hne : (⟨c₀ :: rest₁, n₁⟩ : KnotDiagram).crossings ≠ [] := by simp
        have hEIR := wf_edgesInRange hne hwf₁
        have hX1mem : (⟨a₂, a₁, g₁, g₂⟩ : PDCrossing) ∈
            (⟨c₀ :: rest₁, n₁⟩ : KnotDiagram).crossings := by
          change PDCrossing.mk a₂ a₁ g₁ g₂ ∈ c₀ :: rest₁
          rw [← hg0]
          exact List.getElem_mem _
        have hX3mem : (⟨g₃, g₂, b₂, b₁⟩ : PDCrossing) ∈
            (⟨c₀ :: rest₁, n₁⟩ : KnotDiagram).crossings := by
          change PDCrossing.mk g₃ g₂ b₂ b₁ ∈ c₀ :: rest₁
          rw [← hg2]
          exact List.getElem_mem _
        have hsc1 := arcPartition_sameClass_overStrand ⟨c₀ :: rest₁, n₁⟩ hEIR hX1mem
        have hsc3 := arcPartition_sameClass_overStrand ⟨c₀ :: rest₁, n₁⟩ hEIR hX3mem
        have hdisj := (arcPartition_classes ⟨c₀ :: rest₁, n₁⟩ hEIR).1
        have hclasses : ∀ C ∈ arcPartition ⟨c₀ :: rest₁, n₁⟩,
            C.contains a₁ = C.contains g₂ ∧ C.contains b₁ = C.contains g₂ := by
          intro C hC
          exact ⟨contains_of_sameClass hdisj hsc1 hC,
            (contains_of_sameClass hdisj hsc3 hC).symm⟩
        have hsign' : (signs[i' + 2]?).getD true = (signs[i' + 1]?).getD true ∧
            (signs[i' + 3]?).getD true = (signs[i' + 2]?).getD true :=
          ⟨by rw [hsign (i' + 2), hsign (i' + 1)], by rw [hsign (i' + 3), hsign (i' + 2)]⟩
        rw [hsurg] at harcs
        rw [hsurg]
        exact alexanderSigned_triangle_lists c₀ rest₁ n₁ n₂ i' hiR a₁ a₂ a₃ b₁ b₂ b₃ g₁ g₂ g₃
          hg0' hg1' hg2' hclasses harcs signs hsign'

/-- La valeur en `-1` du polynome signe est invariante sous R3 connecte (memes
    hypotheses que la congruence) : c'est la premiere quantite que le move
    preserve reellement ici. -/
theorem Reidemeister3Connected.alexanderSigned_eval_neg_one {d₁ d₂ : KnotDiagram}
    (h : Reidemeister3Connected d₁ d₂) (signs : List Bool)
    (hsign : ∀ k : Nat, (signs[k]?).getD true = (signs[0]?).getD true)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    (alexanderPolynomialSigned d₂ signs).eval (-1) =
      (alexanderPolynomialSigned d₁ signs).eval (-1) := by
  obtain ⟨q, hq⟩ :=
    Reidemeister3Connected.alexanderSigned_triangle_congruence h signs hsign harcs hhead
  have hh := congrArg (Polynomial.eval (-1 : ℤ)) hq
  simp only [smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one] at hh
  norm_num at hh
  exact hh

/-- La meme congruence pour le polynome non signe `alexanderPolynomialAux`,
    sans donnee de signes. -/
theorem Reidemeister3Connected.alexanderPolynomialAux_triangle_congruence
    {d₁ d₂ : KnotDiagram} (h : Reidemeister3Connected d₁ d₂)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    ∃ q : Polynomial ℤ,
      alexanderPolynomialAux d₂ =
        -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialAux d₁
          + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • q := by
  have hs : ∀ k : Nat, (([] : List Bool)[k]?).getD true = (([] : List Bool)[0]?).getD true := by
    intro k; simp
  have hh :=
    Reidemeister3Connected.alexanderSigned_triangle_congruence h [] hs harcs hhead
  rw [alexanderPolynomialSigned_nil_signs, alexanderPolynomialSigned_nil_signs] at hh
  exact hh

/-- La valeur en `-1` du polynome d'Alexander `alexanderPolynomialAux` est
    invariante sous R3 connecte (partition d'arcs et tete preservees). -/
theorem Reidemeister3Connected.alexanderPolynomialAux_eval_neg_one
    {d₁ d₂ : KnotDiagram} (h : Reidemeister3Connected d₁ d₂)
    (harcs : arcPartition d₁ = arcPartition d₂)
    (hhead : d₁.crossings.head? = d₂.crossings.head?) :
    (alexanderPolynomialAux d₂).eval (-1) = (alexanderPolynomialAux d₁).eval (-1) := by
  obtain ⟨q, hq⟩ :=
    Reidemeister3Connected.alexanderPolynomialAux_triangle_congruence h harcs hhead
  have hh := congrArg (Polynomial.eval (-1 : ℤ)) hq
  simp only [smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_one] at hh
  norm_num at hh
  exact hh

/-! ### Temoin sans kink, triangle en position 1 -/

/-- Temoin sans kink, cote X : le triangle occupe les positions `1` a `3`,
    derriere la tete `⟨4, 3, 6, 10⟩` ; les dix labels apparaissent chacun
    exactement deux fois. -/
def r3KinkFreeX : KnotDiagram :=
  { crossings := [⟨4, 3, 6, 10⟩, ⟨1, 2, 7, 8⟩, ⟨3, 7, 9, 4⟩, ⟨9, 8, 5, 6⟩, ⟨1, 5, 10, 2⟩],
    numEdges := 10 }

/-- Le diagramme apres le move : triangle Y aux memes positions, tete et queue
    inchangees. -/
def r3KinkFreeY : KnotDiagram :=
  { crossings := [⟨4, 3, 6, 10⟩, ⟨3, 4, 9, 7⟩, ⟨9, 2, 5, 8⟩, ⟨7, 8, 1, 6⟩, ⟨1, 5, 10, 2⟩],
    numEdges := 10 }

/-- La paire temoin est R3-connectee : triangle en position `1`, `wf` des deux
    cotes par `decide`. -/
theorem reidemeister3Connected_kinkFree :
    Reidemeister3Connected r3KinkFreeX r3KinkFreeY := by
  refine ⟨by decide, by decide, rfl, rfl,
    ⟨1, by decide, 2, 1, 3, 6, 5, 4, 7, 8, 9, by decide, rfl, rfl, rfl, rfl⟩⟩

/-- Aucun croisement du temoin X n'est un kink (kink R1 : `e3 = e4`). -/
theorem r3KinkFreeX_noKink : ∀ c ∈ r3KinkFreeX.crossings, c.e3 ≠ c.e4 := by
  decide

/-- Aucun croisement du temoin Y n'est un kink (kink R1 : `e3 = e4`). -/
theorem r3KinkFreeY_noKink : ∀ c ∈ r3KinkFreeY.crossings, c.e3 ≠ c.e4 := by
  decide

/-- La tete de liste est preservee par le move. -/
theorem r3KinkFree_head : r3KinkFreeX.crossings.head? = r3KinkFreeY.crossings.head? := rfl

/-- La partition d'arcs est la meme des deux cotes : le temoin satisfait toutes
    les hypotheses du theoreme de congruence. -/
theorem r3KinkFree_arcPartition : arcPartition r3KinkFreeX = arcPartition r3KinkFreeY := by
  decide

/-- Mineur designe du cote X (chiralite toute positive) : `-t²`. -/
theorem r3KinkFreeX_alexander :
    alexanderPolynomialSigned r3KinkFreeX [true, true, true, true, true]
      = -Polynomial.X ^ 2 := by
  simp only [alexanderPolynomialSigned, r3KinkFreeX]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry]
  ring

/-- Mineur designe du cote Y, meme chiralite : `t⁴ - t² + t`. -/
theorem r3KinkFreeY_alexander :
    alexanderPolynomialSigned r3KinkFreeY [true, true, true, true, true]
      = Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.X := by
  simp only [alexanderPolynomialSigned, r3KinkFreeY]
  simp (config := { decide := true })
  rw [det_four_aux]
  simp only [det_three_aux]
  simp only [Matrix.submatrix_apply, Fin.succAbove, Matrix.of_apply]
  simp (config := { decide := true }) [alexanderEntrySigned, alexanderEntry]
  ring

/-- Controle positif du theoreme de congruence :
    `t⁴ - t² + t = -t · (-t²) + (t² - 1) · (t² - t)`. -/
theorem r3KinkFree_congruence :
    alexanderPolynomialSigned r3KinkFreeY [true, true, true, true, true]
      = -(Polynomial.X : Polynomial ℤ) • alexanderPolynomialSigned r3KinkFreeX
          [true, true, true, true, true]
        + (Polynomial.X ^ 2 - 1 : Polynomial ℤ) • (Polynomial.X ^ 2 - Polynomial.X) := by
  rw [r3KinkFreeX_alexander, r3KinkFreeY_alexander]
  simp only [smul_eq_mul]
  ring

/-- Aucune unite `ε · t^k` ne relie `t⁴ - t² + t` a `-t²` : argument par
    evaluation en `2`. -/
theorem r3KinkFree_not_unit_related :
    ¬ ∃ (k : Nat) (ε : ℤ), ε * ε = 1 ∧
      alexanderPolynomialSigned r3KinkFreeY [true, true, true, true, true]
        = Polynomial.C ε * Polynomial.X ^ k *
          alexanderPolynomialSigned r3KinkFreeX [true, true, true, true, true] := by
  rintro ⟨k, ε, hε, hh⟩
  rw [r3KinkFreeX_alexander, r3KinkFreeY_alexander] at hh
  have h2 := congrArg (Polynomial.eval (2 : ℤ)) hh
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C] at h2
  norm_num at h2
  have h0 : (ε - 1) * (ε + 1) = 0 := by nlinarith [hε]
  rcases mul_eq_zero.mp h0 with h | h
  · have : ε = 1 := by omega
    subst this
    omega
  · have : ε = -1 := by omega
    subst this
    omega

/-- **L'invariance a une unite pres est refutee sans kink** : il existe une
    paire de diagrammes R3-connectes, sans kink d'aucun cote, de memes tete et
    partition d'arcs, et une donnee de signes uniforme, pour lesquelles aucune
    unite `ε · t^k` ne relie les deux mineurs designes. La piste « diagrammes
    sans kink » de la section 6 ne suffit donc pas. -/
theorem reidemeister3Connected_alexanderSigned_invariance_refuted_kinkfree :
    ∃ (d₁ d₂ : KnotDiagram) (s : List Bool),
      Reidemeister3Connected d₁ d₂ ∧
      d₁.crossings.head? = d₂.crossings.head? ∧
      arcPartition d₁ = arcPartition d₂ ∧
      (∀ c ∈ d₁.crossings, c.e3 ≠ c.e4) ∧ (∀ c ∈ d₂.crossings, c.e3 ≠ c.e4) ∧
      ¬ ∃ (k : Nat) (ε : ℤ), ε * ε = 1 ∧
        alexanderPolynomialSigned d₂ s =
          Polynomial.C ε * Polynomial.X ^ k * alexanderPolynomialSigned d₁ s :=
  ⟨r3KinkFreeX, r3KinkFreeY, [true, true, true, true, true],
    reidemeister3Connected_kinkFree, r3KinkFree_head, r3KinkFree_arcPartition,
    r3KinkFreeX_noKink, r3KinkFreeY_noKink, r3KinkFree_not_unit_related⟩

end Knots

