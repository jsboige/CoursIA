/-
Enumeration des 172 enregistrements du fil Chain Theory.

Portage pedagogique du fichier amont `ChainAlpha.lean` de A. D. Wissner-Gross
(depot physical-superintelligence/chain-theory, revision a28db899). Le depot
declare Apache-2.0 et CC-BY-4.0 ; la licence qui couvre ce fichier n'est pas
etablie par l'archive, donc les deux sont nommees et l'attribution est
conservee. L'amont epingle Lean v4.35.0 ; ce portage est verifie sous la
toolchain du depot, v4.33.0. Le fichier amont est conserve au gisement
bibliographique ; il n'est pas importe ici. Les nombres 169 et 172 ne sont pas
lus dans une sortie : ils sont recalcules par le noyau a partir des
definitions de slots, de bases et de produits.

Le module puise dans les parties 0, 1 et 3 de l'amont (arithmetique exacte,
definitions, enregistrements et leurs secteurs), sans les reprendre en entier.
Les parties 2 (algebre du lien), 4 (la valeur), 5 (selection), 6 (faits
complementaires) et 7 (theoreme principal et rapport d'axiomes) ne sont pas
reprises, non plus que le paragraphe 1.9 de la partie 1 (definitions servant
seulement a la selection). La valeur et le theoreme principal attendent un
grain suivant : les chercher ici serait vain. La numerotation des sections
ci-dessous est celle de ce module ; elle ne suit pas celle de l'amont. Le seul
ajout au contenu amont est `sector_total`, calcule par le noyau.
-/
set_option autoImplicit false

namespace Chaines

-- Section 1. Outils exacts
def neZ (x : Int) : Bool := decide (x ≠ 0)
def eqZ (x y : Int) : Bool := decide (x = y)
/-- Chaque element satisfait `q`, et chaque paire de positions distinctes satisfait `p`. -/
def allPairs {α : Type} (q : α → Bool) (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => q x && xs.all (p x) && allPairs q p xs
/-- Entiers de Gauss. -/
structure GI where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GI
def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def I : GI := ⟨0, 1⟩
def ofInt (n : Int) : GI := ⟨n, 0⟩
def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GI) : GI := ⟨-a.re, -a.im⟩
def sub (a b : GI) : GI := add a (neg b)
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GI) : GI := ⟨a.re, -a.im⟩
def normSq (a : GI) : Int := a.re * a.re + a.im * a.im
/-- Racine quatrieme de l'unite i^k. -/
def ipow (k : Nat) : GI := match k % 4 with | 0 => one | 1 => I | 2 => ⟨-1, 0⟩ | _ => ⟨0, -1⟩
end GI
/-- Matrices representees par des listes de lignes. -/
abbrev Mat (α : Type) := List (List α)

namespace Mat
def get {α : Type} (z : α) (m : Mat α) (i j : Nat) : α := (m.getD i []).getD j z
def tabulate {α : Type} (n k : Nat) (f : Nat → Nat → α) : Mat α :=
  (List.range n).map (fun i => (List.range k).map (fun j => f i j))
/-- Matrices d'entiers. -/
def mulZ (a b : Mat Int) : Mat Int :=
  let k := (b.getD 0 []).length
  a.map (fun row => (List.range k).map (fun j =>
    (List.zipWith (fun x i => x * get 0 b i j) row (List.range row.length)).foldl (· + ·) 0))
def traceZ (a : Mat Int) : Int := ((List.range a.length).map (fun i => get 0 a i i)).foldl (· + ·) 0
def transposeZ (a : Mat Int) : Mat Int :=
  let k := (a.getD 0 []).length
  tabulate k a.length (fun i j => get 0 a j i)
def subZ (a b : Mat Int) : Mat Int := List.zipWith (List.zipWith (· - ·)) a b
def scaleZ (c : Int) (a : Mat Int) : Mat Int := a.map (·.map (c * ·))
/-- Produit scalaire de traces tr(A^T B) pour des matrices reelles. -/
def pairZ (a b : Mat Int) : Int := traceZ (mulZ (transposeZ a) b)
/-- Matrices d'entiers de Gauss. -/
def mulG (a b : Mat GI) : Mat GI :=
  let k := (b.getD 0 []).length
  a.map (fun row => (List.range k).map (fun j =>
    (List.zipWith (fun x i => GI.mul x (get GI.zero b i j)) row (List.range row.length)).foldl GI.add GI.zero))
def addG (a b : Mat GI) : Mat GI := List.zipWith (List.zipWith GI.add) a b
def subG (a b : Mat GI) : Mat GI := List.zipWith (List.zipWith GI.sub) a b
def scaleG (c : GI) (a : Mat GI) : Mat GI := a.map (·.map (GI.mul c ·))
def idG (n : Nat) : Mat GI := tabulate n n (fun i j => if i = j then GI.one else GI.zero)
def kronG (a b : Mat GI) : Mat GI :=
  let p := b.length
  let q := (b.getD 0 []).length
  tabulate (a.length * p) ((a.getD 0 []).length * q)
    (fun i j => GI.mul (get GI.zero a (i / p) (j / q)) (get GI.zero b (i % p) (j % q)))
def applyG (a : Mat GI) (v : List GI) : List GI :=
  a.map (fun row => (List.zipWith GI.mul row v).foldl GI.add GI.zero)
def commG (a b : Mat GI) : Mat GI := subG (mulG a b) (mulG b a)
def isZeroG (a : Mat GI) : Bool := a.all (·.all (· == GI.zero))
end Mat

-- Section 2. Les deux points et les slots
structure TwoPoint where
  center : Nat
  read1  : Nat × Nat
  read2  : Nat × Nat
  state  : Nat × Nat
def tracelessBasis (d : Nat) : List (Mat Int) :=
  let pairs := (List.range d).flatMap (fun i => ((List.range d).filter (fun j => decide (i < j))).map (fun j => (i, j)))
  let sym := pairs.map (fun p => Mat.tabulate d d (fun a b =>
    if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then 1 else 0))
  let anti := pairs.map (fun p => Mat.tabulate d d (fun a b =>
    if a = p.1 ∧ b = p.2 then 1 else if a = p.2 ∧ b = p.1 then -1 else 0))
  let diag := ((List.range d).filter (fun k => decide (1 ≤ k))).map (fun k => Mat.tabulate d d (fun a b =>
    if a = b ∧ a < k then 1 else if a = b ∧ a = k then -(k : Int) else 0))
  sym ++ anti ++ diag

/-- Extremite d'un slot (0 : extremite lue, 1 : extremite eloignee) et sa dimension. -/
def slotEnd (s : Nat) : Nat := s % 2
def slotDim (dA dB s : Nat) : Nat := if slotEnd s = 0 then dA else dB
def slotBasis (dA dB s : Nat) : List (Mat Int) := tracelessBasis (slotDim dA dB s)

-- Section 3. Assignations, produits et enregistrements
/-- Echange des deux lectures, sur les slots. -/
def exch (s : Nat) : Nat := (s + 2) % 4

/-- Affectation de lettres : la lettre de chacun des quatre slots, `none` pour l'identite et
`some i` pour la lettre de base i. -/
abbrev Assign := List (Option Nat)

/-- Enregistrement formel : combinaison entiere d'affectations de lettres. -/
abbrev Formal := List (Int × Assign)

/-- Lettre d'un slot. -/
def letterAt (a : Assign) (s : Nat) : Option Nat := a.getD s none
/-- Slots qui portent une lettre. -/
def letterSlots (a : Assign) : List Nat := (List.range 4).filter (fun s => (letterAt a s).isSome)
/-- Echange des deux lectures sur une affectation : le slot s recoit la lettre du slot exch s. -/
def exchAssign (a : Assign) : Assign := (List.range 4).map (fun s => letterAt a (exch s))
/-- Cle numerique ordonnant les affectations (les indices de lettres restent inferieurs a 99 a chaque extremite utilisee ici). -/
def letterCode : Option Nat → Nat
  | none => 0
  | some i => i + 1
def key (a : Assign) : Nat := (List.range 4).foldl (fun acc s => acc * 100 + letterCode (letterAt a s)) 0

/-- Produits a deux slots : une lettre sur chacun de deux slots distincts. -/
def products (dA dB : Nat) : List Assign :=
  (List.range 4).flatMap (fun s1 => ((List.range 4).filter (fun s2 => decide (s1 < s2))).flatMap (fun s2 =>
    (List.range (slotBasis dA dB s1).length).flatMap (fun i1 =>
      (List.range (slotBasis dA dB s2).length).map (fun i2 =>
        (List.range 4).map (fun t => if t = s1 then some i1 else if t = s2 then some i2 else none)))))

/-- Coefficient d'une affectation dans un enregistrement formel. -/
def coeffOf (f : Formal) (a : Assign) : Int := (f.filter (fun t => t.2 == a)).foldl (fun s t => s + t.1) 0
/-- Parite d'un enregistrement sous l'echange des lectures, lue sur l'enregistrement : +1 si
l'echange le fixe, -1 s'il le change de signe, 0 sinon. -/
def parity (f : Formal) : Int :=
  if f.all (fun t => eqZ (coeffOf f (exchAssign t.2)) t.1) then 1
  else if f.all (fun t => eqZ (coeffOf f (exchAssign t.2)) (-t.1)) then -1 else 0

/-- Signe de commutation de Weyl a une extremite de dimension d. Avec les lettres horloge et
decalage X|j> = |j+1> et Z|j> = w^j |j> (w racine primitive d-ieme, notee z^2 pour z racine
primitive 2d-ieme), XZ = z^(-2) ZX pour tout j. La phase est un signe exactement lorsque
z^(-2) = z^d. -/
def weylPhaseExp (d j : Nat) : Nat := ((2 * j) + (2 * d) - (2 * ((j + 1) % d))) % (2 * d)
def weylIsSign (d : Nat) : Bool := (List.range d).all (fun j => weylPhaseExp d j == d)

/-- Coefficient d'une matrice sans trace sur l'element de base k, lorsque le produit scalaire divise exactement. -/
def coeffOn (basis : List (Mat Int)) (m : Mat Int) (k : Nat) : Int :=
  Mat.pairZ (basis.getD k []) m / Mat.pairZ (basis.getD k []) (basis.getD k [])

/-- Commutateur des lettres i et j de l'extremite eloignee placees au slot s (extremite
eloignee d'une lecture), developpe dans la base de cette extremite. -/
def commAt (dA dB i j s : Nat) : Formal :=
  let b := slotBasis dA dB s
  let c := Mat.subZ (Mat.mulZ (b.getD i []) (b.getD j [])) (Mat.mulZ (b.getD j []) (b.getD i []))
  ((List.range b.length).filter (fun k => neZ (coeffOn b c k))).map (fun k =>
    (coeffOn b c k, (List.range 4).map (fun t => if t = s then some k else none)))

/-- Signe d'ordre d'un enregistrement de commutateur a une extremite de dimension d : -1 lorsque la phase de Weyl est un signe. -/
def orderSign (d : Nat) : Int := if weylIsSign d then -1 else 1

/-- Candidats d'enregistrements de commutateur pour la paire de lettres i < j de l'extremite
eloignee : le commutateur a l'extremite eloignee de chaque lecture est un enregistrement
supplementaire du qudit de cette lecture, et l'echange des lectures porte l'un sur l'autre
(slot 1 vers slot 3). La paire engendre deux combinaisons, leur somme et leur difference. -/
def commutatorCandidates (dA dB i j : Nat) : List Formal :=
  let c1 := commAt dA dB i j 1
  let c3 := commAt dA dB i j 3
  [c1 ++ c3, c1 ++ c3.map (fun t => (-t.1, t.2))]

/-- Indique si les deux lettres d'un enregistrement a deux lettres siegent a la meme extremite :
ce sont alors deux lettres de lectures d'un meme type. -/
def sameEnd (f : Formal) : Bool := match f with
  | (_, a) :: _ => (match letterSlots a with | [s1, s2] => slotEnd s1 == slotEnd s2 | _ => false)
  | [] => false

/-- Enregistrement, avec ce dont les deux echanges ont besoin : sa forme ; son signe propre
(+1 pour un produit, dont les deux lettres siegent a des slots distincts et commutent ; le signe
d'ordre pour un enregistrement de commutateur) ; et, lorsqu'il porte deux lettres d'un meme type,
l'enregistrement obtenu en echangeant ces deux lectures. -/
structure Rec where
  form  : Formal
  sign  : Int
  reads : Option Formal

/-- Enregistrements de commutateur (`commutatorRecs`) : lorsque la phase de Weyl a l'extremite
eloignee est un signe, les combinaisons des deux commutateurs sur lesquelles l'echange des lectures
lit le signe d'ordre. Ce sont les differences, impaires sous l'echange ; les sommes valent +1 et ne
sont pas des enregistrements de commutateur. Chacun porte deux lettres d'un meme type, les deux
lectures de qubit qu'il ordonne ; les echanger donne la meme combinaison construite avec les
lettres dans l'autre ordre. -/
def commutatorRecs (dA dB : Nat) : List Rec :=
  if weylIsSign dB then
    let nb := (slotBasis dA dB 1).length
    (List.range nb).flatMap (fun i => ((List.range nb).filter (fun j => decide (i < j))).flatMap (fun j =>
      ((commutatorCandidates dA dB i j).zip (commutatorCandidates dA dB j i)).filterMap (fun fg =>
        if eqZ (parity fg.1) (orderSign dB) then some ⟨fg.1, orderSign dB, some fg.2⟩ else none)))
  else []
def commutatorRecords (dA dB : Nat) : List Formal := (commutatorRecs dA dB).map Rec.form

/-- KNOWN, « conjointement » : les enregistrements produits engendrent l'espace conjoint des deux
lectures, tous les produits a deux slots. KNOWN, « sous tout echange de ses lectures » : la lecture
est invariante sous l'echange des lectures, donc les enregistrements forment la base propre de
l'echange, les deux valeurs propres conservees (sommes et differences de chaque produit avec son
image, et produits fixes sous l'echange). KNOWN, sa consequence pour deux lectures (un echange fait
deux fois n'est pas un echange, donc la phase qu'il renvoie doit etre un signe) : deux lectures d'un
meme qudit qui ne commutent qu'au signe pres fixent un enregistrement supplementaire, avec leur
ordre pour signe ; ce sont `commutatorRecs`, les enregistrements de commutateur du papier, au
nombre de trois au qubit. Un produit dont les deux lettres siegent a une meme extremite porte deux
lettres de lectures d'un meme type ; echanger ces deux lectures deplace chaque lettre vers le slot
de l'autre lecture a la meme extremite. -/
def recs (dA dB : Nat) : List Rec :=
  let ps := products dA dB
  let mk (f : Formal) : Rec :=
    ⟨f, 1, if sameEnd f then some (f.map (fun u => (u.1, exchAssign u.2))) else none⟩
  let fixedP := (ps.filter (fun p => exchAssign p == p)).map (fun p => mk [(1, p)])
  let reps := ps.filter (fun p => decide (key p < key (exchAssign p)))
  let odd := reps.map (fun p => mk [(1, p), (-1, exchAssign p)])
  let even := reps.map (fun p => mk [(1, p), (1, exchAssign p)])
  odd ++ even ++ fixedP ++ commutatorRecs dA dB
/-- Enregistrements sous forme de combinaisons formelles. -/
def records (dA dB : Nat) : List Formal := (recs dA dB).map Rec.form

-- Section 4. Les deux echanges
/-- Qudit du slot s d'une configuration a deux points : l'extremite lue des deux lectures est le
centre partage (slot d'extremite 0 ; la regle d'extremite fait du centre l'extremite lue) ;
l'extremite eloignee de la lecture r est le qudit eloigne de son lien. -/
def slotQudit (t : TwoPoint) (s : Nat) : Nat :=
  if slotEnd s = 0 then t.center else if s / 2 = 0 then t.read1.2 else t.read2.2

/-- Echange des deux liens de lecture comme application sur les qudits : chaque extremite d'un
lien de lecture va vers la meme extremite de l'autre. Les deux liens de lecture partagent leur
premiere extremite, le centre, qu'elle fixe donc. -/
def linkSwap (t : TwoPoint) (q : Nat) : Nat :=
  if q = t.read1.2 then t.read2.2 else if q = t.read2.2 then t.read1.2
  else if q = t.read1.1 then t.read2.1 else if q = t.read2.1 then t.read1.1 else q

/-- Qudits occupes par une affectation de lettres. -/
def occupies (t : TwoPoint) (a : Assign) : List Nat := (letterSlots a).map (slotQudit t)
def sameSet (xs ys : List Nat) : Bool := xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

/-- Indique si l'echange des liens de lecture deplace un enregistrement : il change les qudits que l'enregistrement occupe. -/
def moved (t : TwoPoint) (f : Formal) : Bool := match f with
  | (_, a) :: _ => !(sameSet ((occupies t a).map (linkSwap t)) (occupies t a))
  | [] => false

/-- Deux enregistrements formels sont egaux comme combinaisons. -/
def sameForm (f g : Formal) : Bool :=
  f.all (fun u => eqZ (coeffOf g u.2) u.1) && g.all (fun u => eqZ (coeffOf f u.2) u.1)

/-- Un enregistrement survit a un echange qui le renvoie multiplie par son signe propre. -/
def survives (r : Rec) (image : Option Formal) : Bool :=
  match image with
  | some g => sameForm g (r.form.map (fun u => (r.sign * u.1, u.2)))
  | none => false

/-- X, l'echange de deux lectures : -1 la ou l'enregistrement y survit. -/
def sigX (r : Rec) : Int := if survives r r.reads then -1 else 1
/-- Y, l'echange des liens de lecture (sur les slots, `exchAssign`), la ou il deplace
l'enregistrement : -1 la ou l'enregistrement y survit. -/
def sigY (t : TwoPoint) (r : Rec) : Int :=
  if survives r (if moved t r.form then some (r.form.map (fun u => (u.1, exchAssign u.2))) else none)
  then -1 else 1

-- Section 5. L'objet qutrit-qubit
def objectTwoPoint : TwoPoint where
  center := 0
  read1 := (0, 1)
  read2 := (0, 2)
  state := (0, 3)

-- Section 6. Comptage et secteurs
theorem basis_sizes : (tracelessBasis 3).length = 8 ∧ (tracelessBasis 2).length = 3 := by decide +kernel
def orthogonalBasis (d : Nat) : Bool :=
  let b := tracelessBasis d
  (List.range b.length).all (fun i => (List.range b.length).all (fun j =>
    if i = j then neZ (Mat.pairZ (b.getD i []) (b.getD j [])) else eqZ (Mat.pairZ (b.getD i []) (b.getD j [])) 0))
theorem bases_orthogonal : orthogonalBasis 3 = true ∧ orthogonalBasis 2 = true := by decide +kernel
theorem weyl_sign : weylIsSign 2 = true ∧ weylIsSign 3 = false := by decide +kernel
def commExact (i j : Nat) : Bool :=
  let b := tracelessBasis 2
  let c := Mat.subZ (Mat.mulZ (b.getD i []) (b.getD j [])) (Mat.mulZ (b.getD j []) (b.getD i []))
  let f := commAt 3 2 i j 1
  f.length == 1 &&
  f.all (fun t => decide (Mat.scaleZ t.1 (b.getD ((letterAt t.2 1).getD 0) []) = c))
theorem commutators_single : (commExact 0 1 && commExact 0 2 && commExact 1 2) = true := by decide +kernel
/-- Les enregistrements de commutateur au lien qutrit-qubit : parmi les six combinaisons des
commutateurs aux deux qubits lus, exactement trois lisent le signe d'ordre sous l'echange des
lectures ; ce sont les differences, impaires sous l'echange, et les trois sommes sont paires. -/
theorem commutator_records :
    (commutatorRecords 3 2).length = 3 ∧
    (commutatorRecords 3 2).all (fun f => eqZ (parity f) (-1)) = true ∧
    (commutatorRecords 3 2).all (fun f => (letterSlots (f.headD (0, [])).2).length == 1) = true ∧
    ([(0, 1), (0, 2), (1, 2)].all (fun p => eqZ (parity ((commutatorCandidates 3 2 p.1 p.2).headD [])) 1)) = true := by
  decide +kernel

/-- Chacun des 172 enregistrements est un vecteur propre de l'echange des lectures. -/
theorem records_exchange_eigenbasis : (records 3 2).all (fun f => neZ (parity f)) = true := by decide +kernel

/-- Les comptes d'enregistrements : 169 produits a deux slots, et 172 enregistrements avec les trois commutateurs. -/
theorem product_count : (products 3 2).length = 169 := by decide +kernel
theorem record_count : (records 3 2).length = 172 := by decide +kernel
/-- Les secteurs selon les deux echanges : (+,+) 79, (+,-) 48, (-,+) 42, (-,-) 3. -/
def sectorCount (t : TwoPoint) (rs : List Rec) (x y : Int) : Nat :=
  (rs.filter (fun r => eqZ (sigX r) x && eqZ (sigY t r) y)).length
theorem sectors :
    sectorCount objectTwoPoint (recs 3 2) 1 1 = 79 ∧ sectorCount objectTwoPoint (recs 3 2) 1 (-1) = 48 ∧
    sectorCount objectTwoPoint (recs 3 2) (-1) 1 = 42 ∧ sectorCount objectTwoPoint (recs 3 2) (-1) (-1) = 3 := by
  decide +kernel

/-- La somme des quatre secteurs vaut le nombre total d'enregistrements. -/
theorem sector_total :
    sectorCount objectTwoPoint (recs 3 2) 1 1 + sectorCount objectTwoPoint (recs 3 2) 1 (-1) +
      sectorCount objectTwoPoint (recs 3 2) (-1) 1 + sectorCount objectTwoPoint (recs 3 2) (-1) (-1) = 172 := by
  decide +kernel

end Chaines
