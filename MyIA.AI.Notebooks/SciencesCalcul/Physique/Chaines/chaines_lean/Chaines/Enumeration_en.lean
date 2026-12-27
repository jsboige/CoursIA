/-
English companion of the pedagogical Chain Theory lake.

Pedagogical port of the upstream `ChainAlpha.lean` file by A. D. Wissner-Gross
(repository physical-superintelligence/chain-theory, revision a28db899). The
repository declares Apache-2.0 and CC-BY-4.0; which licence covers this file
is not established by the archive, so both are named and attribution is kept.
Upstream pins Lean v4.35.0; this port is checked under the repository
toolchain, v4.33.0. The upstream file is kept in the bibliography store and is
not imported here. The numbers 169 and 172 are not read from a notebook
output: the kernel recomputes them from the slot, basis and product
definitions.

This module draws on Parts 0, 1 and 3 of the upstream file (exact arithmetic,
definitions, records and their sectors) without reproducing them in full.
Parts 2 (the algebra of the link), 4 (the value), 5 (selection), 6 (further
facts) and 7 (the main theorem and the axiom report) are not reproduced, nor
is section 1.9 of Part 1 (definitions used only to select the link). The value
and the main theorem await a later grain: looking for them here would be in
vain. The section numbering below is this module's own and does not follow the
upstream's. The only addition to the upstream content is `sector_total`,
computed by the kernel.
-/
set_option autoImplicit false

namespace Chaines_en

-- Section 1. Exact tools
def neZ (x : Int) : Bool := decide (x ≠ 0)
def eqZ (x y : Int) : Bool := decide (x = y)
/-- Every element satisfies `q`, and every pair of distinct positions satisfies `p`. -/
def allPairs {α : Type} (q : α → Bool) (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => q x && xs.all (p x) && allPairs q p xs
/-- Gaussian integers. -/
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
/-- The fourth root of unity i^k. -/
def ipow (k : Nat) : GI := match k % 4 with | 0 => one | 1 => I | 2 => ⟨-1, 0⟩ | _ => ⟨0, -1⟩
end GI
/-- Matrices as lists of rows. -/
abbrev Mat (α : Type) := List (List α)

namespace Mat
def get {α : Type} (z : α) (m : Mat α) (i j : Nat) : α := (m.getD i []).getD j z
def tabulate {α : Type} (n k : Nat) (f : Nat → Nat → α) : Mat α :=
  (List.range n).map (fun i => (List.range k).map (fun j => f i j))
/-- Integer matrices. -/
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
/-- The trace pairing tr(A^T B) of real matrices. -/
def pairZ (a b : Mat Int) : Int := traceZ (mulZ (transposeZ a) b)
/-- Gaussian-integer matrices. -/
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

-- Section 2. The two points and the slots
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

/-- The end of a slot (0 read end, 1 far end) and the dimension there. -/
def slotEnd (s : Nat) : Nat := s % 2
def slotDim (dA dB s : Nat) : Nat := if slotEnd s = 0 then dA else dB
def slotBasis (dA dB s : Nat) : List (Mat Int) := tracelessBasis (slotDim dA dB s)

-- Section 3. Assignments, products and records
/-- The exchange of the two reads, on slots. -/
def exch (s : Nat) : Nat := (s + 2) % 4

/-- A letter assignment: the letter at each of the four slots, `none` for the identity and `some i`
for basis letter i. -/
abbrev Assign := List (Option Nat)

/-- A formal record: an integer combination of letter assignments. -/
abbrev Formal := List (Int × Assign)

/-- The letter at a slot. -/
def letterAt (a : Assign) (s : Nat) : Option Nat := a.getD s none
/-- The slots that carry a letter. -/
def letterSlots (a : Assign) : List Nat := (List.range 4).filter (fun s => (letterAt a s).isSome)
/-- The exchange of the two reads on an assignment: slot s receives the letter of slot exch s. -/
def exchAssign (a : Assign) : Assign := (List.range 4).map (fun s => letterAt a (exch s))
/-- A numeric key ordering assignments (letter indices are below 99 at every end used here). -/
def letterCode : Option Nat → Nat
  | none => 0
  | some i => i + 1
def key (a : Assign) : Nat := (List.range 4).foldl (fun acc s => acc * 100 + letterCode (letterAt a s)) 0

/-- The two-slot products: one letter at each of two distinct slots. -/
def products (dA dB : Nat) : List Assign :=
  (List.range 4).flatMap (fun s1 => ((List.range 4).filter (fun s2 => decide (s1 < s2))).flatMap (fun s2 =>
    (List.range (slotBasis dA dB s1).length).flatMap (fun i1 =>
      (List.range (slotBasis dA dB s2).length).map (fun i2 =>
        (List.range 4).map (fun t => if t = s1 then some i1 else if t = s2 then some i2 else none)))))

/-- The coefficient of an assignment in a formal record. -/
def coeffOf (f : Formal) (a : Assign) : Int := (f.filter (fun t => t.2 == a)).foldl (fun s t => s + t.1) 0
/-- The parity of a record under the exchange of the reads, read from the record: +1 if the exchange
fixes it, -1 if it negates it, 0 otherwise. -/
def parity (f : Formal) : Int :=
  if f.all (fun t => eqZ (coeffOf f (exchAssign t.2)) t.1) then 1
  else if f.all (fun t => eqZ (coeffOf f (exchAssign t.2)) (-t.1)) then -1 else 0

/-- The Weyl commutation sign at an end of dimension d. With clock and shift letters
X|j> = |j+1> and Z|j> = w^j |j> (w a primitive d-th root, written z^2 for z a primitive
2d-th root), XZ = z^(-2) ZX at every j. The phase is a sign exactly when z^(-2) = z^d. -/
def weylPhaseExp (d j : Nat) : Nat := ((2 * j) + (2 * d) - (2 * ((j + 1) % d))) % (2 * d)
def weylIsSign (d : Nat) : Bool := (List.range d).all (fun j => weylPhaseExp d j == d)

/-- The coefficient of a traceless matrix on basis element k, if the pairing divides exactly. -/
def coeffOn (basis : List (Mat Int)) (m : Mat Int) (k : Nat) : Int :=
  Mat.pairZ (basis.getD k []) m / Mat.pairZ (basis.getD k []) (basis.getD k [])

/-- The commutator of far-end letters i and j placed at slot s (the far end of one read), expanded in
the far-end basis. -/
def commAt (dA dB i j s : Nat) : Formal :=
  let b := slotBasis dA dB s
  let c := Mat.subZ (Mat.mulZ (b.getD i []) (b.getD j [])) (Mat.mulZ (b.getD j []) (b.getD i []))
  ((List.range b.length).filter (fun k => neZ (coeffOn b c k))).map (fun k =>
    (coeffOn b c k, (List.range 4).map (fun t => if t = s then some k else none)))

/-- The order sign of a commutator record at an end of dimension d: -1 where the Weyl phase is a sign. -/
def orderSign (d : Nat) : Int := if weylIsSign d then -1 else 1

/-- The candidates for commutator records for the pair of far-end letters i < j: the commutator at the far
end of each read is a further record of that read's qudit, and the exchange of the reads carries one
to the other (slot 1 to slot 3). The pair spans two combinations, their sum and their difference. -/
def commutatorCandidates (dA dB i j : Nat) : List Formal :=
  let c1 := commAt dA dB i j 1
  let c3 := commAt dA dB i j 3
  [c1 ++ c3, c1 ++ c3.map (fun t => (-t.1, t.2))]

/-- Whether both letters of a two-letter record sit at one end: then they are two reads' letters of
one type. -/
def sameEnd (f : Formal) : Bool := match f with
  | (_, a) :: _ => (match letterSlots a with | [s1, s2] => slotEnd s1 == slotEnd s2 | _ => false)
  | [] => false

/-- A record, with what the two exchanges need: its form; its own sign (+1 for a product, whose two
letters sit at distinct slots and commute; the order sign for a commutator record); and, when
it carries two letters of one type, the record with those two reads exchanged. -/
structure Rec where
  form  : Formal
  sign  : Int
  reads : Option Formal

/-- The commutator records (`commutatorRecs`): where the Weyl phase at the far end is a sign, the combinations of
the two commutators on which the exchange of the reads reads the order sign. These are the
differences, odd under the exchange; the sums read +1 and are not commutator records. Each carries
two letters of one type, the two qubit reads it orders; exchanging them gives the same combination
built from the letters in the other order. -/
def commutatorRecs (dA dB : Nat) : List Rec :=
  if weylIsSign dB then
    let nb := (slotBasis dA dB 1).length
    (List.range nb).flatMap (fun i => ((List.range nb).filter (fun j => decide (i < j))).flatMap (fun j =>
      ((commutatorCandidates dA dB i j).zip (commutatorCandidates dA dB j i)).filterMap (fun fg =>
        if eqZ (parity fg.1) (orderSign dB) then some ⟨fg.1, orderSign dB, some fg.2⟩ else none)))
  else []
def commutatorRecords (dA dB : Nat) : List Formal := (commutatorRecs dA dB).map Rec.form

/-- KNOWN, "jointly": the product records span the joint record space of the two reads, all
two-slot products. KNOWN, "under every exchange of its reads": the readout is invariant under the exchange of the
reads, so the records are the exchange eigenbasis, both eigenvalues kept (sums and differences of
each product with its image, and the exchange-fixed products). KNOWN, its consequence for two reads
(an exchange done twice is no exchange, so the phase it returns must be a sign): two reads of one qudit
that commute only up to a sign fix a further record, with their order as its sign; these are
`commutatorRecs`, the paper's commutator records, three at the qubit. A product
whose two letters sit at one end carries two reads' letters of one type; exchanging those two reads
moves each letter to the other read's slot at the same end. -/
def recs (dA dB : Nat) : List Rec :=
  let ps := products dA dB
  let mk (f : Formal) : Rec :=
    ⟨f, 1, if sameEnd f then some (f.map (fun u => (u.1, exchAssign u.2))) else none⟩
  let fixedP := (ps.filter (fun p => exchAssign p == p)).map (fun p => mk [(1, p)])
  let reps := ps.filter (fun p => decide (key p < key (exchAssign p)))
  let odd := reps.map (fun p => mk [(1, p), (-1, exchAssign p)])
  let even := reps.map (fun p => mk [(1, p), (1, exchAssign p)])
  odd ++ even ++ fixedP ++ commutatorRecs dA dB
/-- The records as formal combinations. -/
def records (dA dB : Nat) : List Formal := (recs dA dB).map Rec.form

-- Section 4. The two exchanges
/-- The qudit at slot s of a two-point configuration: the read end of both reads is the shared center
(slot end 0; the end rule makes the center the read end); the far end of read r is the far qudit of
its link. -/
def slotQudit (t : TwoPoint) (s : Nat) : Nat :=
  if slotEnd s = 0 then t.center else if s / 2 = 0 then t.read1.2 else t.read2.2

/-- The exchange of the two read links as a map on qudits: each end of one read link goes to the same
end of the other. The two read links share their first end, the center, which it therefore fixes. -/
def linkSwap (t : TwoPoint) (q : Nat) : Nat :=
  if q = t.read1.2 then t.read2.2 else if q = t.read2.2 then t.read1.2
  else if q = t.read1.1 then t.read2.1 else if q = t.read2.1 then t.read1.1 else q

/-- The qudits a letter assignment occupies. -/
def occupies (t : TwoPoint) (a : Assign) : List Nat := (letterSlots a).map (slotQudit t)
def sameSet (xs ys : List Nat) : Bool := xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

/-- Whether the exchange of the read links moves a record: it changes the qudits the record occupies. -/
def moved (t : TwoPoint) (f : Formal) : Bool := match f with
  | (_, a) :: _ => !(sameSet ((occupies t a).map (linkSwap t)) (occupies t a))
  | [] => false

/-- Two formal records are equal as combinations. -/
def sameForm (f g : Formal) : Bool :=
  f.all (fun u => eqZ (coeffOf g u.2) u.1) && g.all (fun u => eqZ (coeffOf f u.2) u.1)

/-- A record survives an exchange that returns it times its own sign. -/
def survives (r : Rec) (image : Option Formal) : Bool :=
  match image with
  | some g => sameForm g (r.form.map (fun u => (r.sign * u.1, u.2)))
  | none => false

/-- X, the exchange of two reads: -1 where the record survives it. -/
def sigX (r : Rec) : Int := if survives r r.reads then -1 else 1
/-- Y, the exchange of the read links (on slots, `exchAssign`), where it moves the record: -1 where
the record survives it. -/
def sigY (t : TwoPoint) (r : Rec) : Int :=
  if survives r (if moved t r.form then some (r.form.map (fun u => (u.1, exchAssign u.2))) else none)
  then -1 else 1

-- Section 5. The qutrit-qubit object
def objectTwoPoint : TwoPoint where
  center := 0
  read1 := (0, 1)
  read2 := (0, 2)
  state := (0, 3)

-- Section 6. Counting and sectors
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
/-- The commutator records at the qutrit--qubit link: of the six combinations of the
commutators at the two read qubits, exactly three read the order sign under the exchange of the
reads; they are the differences, odd under the exchange, and the three sums are even. -/
theorem commutator_records :
    (commutatorRecords 3 2).length = 3 ∧
    (commutatorRecords 3 2).all (fun f => eqZ (parity f) (-1)) = true ∧
    (commutatorRecords 3 2).all (fun f => (letterSlots (f.headD (0, [])).2).length == 1) = true ∧
    ([(0, 1), (0, 2), (1, 2)].all (fun p => eqZ (parity ((commutatorCandidates 3 2 p.1 p.2).headD [])) 1)) = true := by
  decide +kernel

/-- Every one of the 172 records is an eigenvector of the exchange of the reads. -/
theorem records_exchange_eigenbasis : (records 3 2).all (fun f => neZ (parity f)) = true := by decide +kernel

/-- The record counts: 169 two-slot products, and 172 records with the three commutators. -/
theorem product_count : (products 3 2).length = 169 := by decide +kernel
theorem record_count : (records 3 2).length = 172 := by decide +kernel
/-- The sectors by the two exchanges: (+,+) 79, (+,-) 48, (-,+) 42, (-,-) 3. -/
def sectorCount (t : TwoPoint) (rs : List Rec) (x y : Int) : Nat :=
  (rs.filter (fun r => eqZ (sigX r) x && eqZ (sigY t r) y)).length
theorem sectors :
    sectorCount objectTwoPoint (recs 3 2) 1 1 = 79 ∧ sectorCount objectTwoPoint (recs 3 2) 1 (-1) = 48 ∧
    sectorCount objectTwoPoint (recs 3 2) (-1) 1 = 42 ∧ sectorCount objectTwoPoint (recs 3 2) (-1) (-1) = 3 := by
  decide +kernel

/-- The four sectors sum to the total number of records. -/
theorem sector_total :
    sectorCount objectTwoPoint (recs 3 2) 1 1 + sectorCount objectTwoPoint (recs 3 2) 1 (-1) +
      sectorCount objectTwoPoint (recs 3 2) (-1) 1 + sectorCount objectTwoPoint (recs 3 2) (-1) (-1) = 172 := by
  decide +kernel

end Chaines_en
