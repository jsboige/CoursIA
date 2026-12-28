import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en

/-!
# Sudoku.Chains — the inference chains

T5f and one part of T5g (`xy_chain`) of #31021 (part 4 of EPIC #26242),
sub-issue of #29197.

This module treats the "chain" family rules of `inference_trace.py`:
`xy_chain`, `x_chain`, `skyscraper`, `two_string_kite`, `remote_pairs` and `simple_coloring`.

## The strong link

A **strong link** on a value `v` between two cells `a`, `b` of a scope `s`:
`a ≠ b`, no cell of `s` is fixed to `v`, only `a` and `b` are candidates for
`v` in `s`, and `v` figures in `s` for every compatible solution. This is exactly the
"two positions" configuration of a scope: in any solution, one and only one
of the two cells carries `v` (`strongLink_exactly_one`).

## The chains

`ChainS` encodes a chain alternating strong link / pair (weak link): it starts at
`c`, its first link is a strong link `c — d`, then a pair `d — e`, then a
sub-chain from `e`. The endpoint lemma `chainS_endpoint` (induction on the
derivation) says: if the start cell does not carry `v`, the arrival cell carries it. The
`skyscraper` and the `two_string_kite` are three-link chains; they are proved
directly by dichotomy on the base, without induction.

`remote_pairs` and `simple_coloring` require a separate induction (bivalue chain /
connected bipartite coloring) and are treated below.

## Witnesses and counterexamples

Each rule is delivered with a concrete **witness**: a small board (scopes, clues,
solution) where the rule applies — the elimination is `Justified` — and at least one
**counterexample**: a board where the structural hypotheses of the rule break, and
a compatible solution carries the value at the target (that value remains a candidate there).
The boards are small (`Fin 3` to `Fin 7` cells, `Fin 3` values); the finite
checks are discharged by computation (`decide`).
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- **Strong link** on the value `v` between the cells `a` and `b`: they share a
    scope `s` where `v` is fixed nowhere, where they are the only candidates, and where
    `v` must appear. In any compatible solution, `a` and `b` carry `v` one after the
    other, never together (cf `strongLink_exactly_one`). This is the translation of the
    solver Python's "exactly two positions" configuration. -/
def StrongLink (scopes : Scopes ι) (st : State ι V) (v : V) (a b : ι) : Prop :=
  ∃ s ∈ scopes, a ∈ s ∧ b ∈ s ∧ a ≠ b ∧
    (∀ c ∈ s, st c ≠ some v) ∧
    (∀ c ∈ s, State.Candidate scopes st c v → c = a ∨ c = b) ∧
    (∀ σ, State.Compatible scopes st σ → PresentIn σ s v)

/-- In a strong link, a compatible solution carries `v` at `a` iff it does not carry it
    at `b`. -/
theorem strongLink_exactly_one {scopes : Scopes ι} {st : State ι V} {v : V} {a b : ι}
    (h : StrongLink scopes st v a b) (σ : Solution ι V) (hσ : State.Compatible scopes st σ) :
    σ a = v ↔ σ b ≠ v := by
  obtain ⟨s, hs, ha, hb, hab, hnoV, hconf, hpres⟩ := h
  constructor
  · -- direct: σ a = v and σ b = v would give a = b (injectivity on s)
    intro hav hbv
    exact hab (hσ.1 s hs ha hb (hav.trans hbv.symm))
  · -- converse: σ b ≠ v forces σ a = v
    intro hbv
    obtain ⟨p, hp, hpv⟩ := hpres σ hσ
    -- p is free: otherwise st p = some w with w = σ p = v, excluded by hnoV
    have hpfree : st p = none := by
      by_contra hne
      cases h : st p with
      | none => exact hne h
      | some w =>
        have : w = v := (hσ.2 p w h).symm.trans hpv
        exact (hnoV p hp) (this ▸ h)
    -- p is a candidate for v: free, and no peer carries v (else σ peer = σ p = v)
    have hcand : State.Candidate scopes st p v := by
      refine ⟨hpfree, ?_⟩
      intro q hq hqs
      obtain ⟨hqne, t, ht, hqm, hqm'⟩ := hq
      have hqp : σ q = v := hσ.2 q v hqs
      exact hqne (hσ.1 t ht hqm hqm' (hpv.trans hqp.symm))
    -- confinement: p = a or p = b; p = b contradicts σ b ≠ v
    rcases hconf p hp hcand with rfl | rfl
    · exact hpv
    · exact absurd hpv hbv

/-- The result of `getLast` does not depend on the non-emptiness proof (proof irrelevance
    for a `Prop`). -/
theorem getLast_proof_irrel {α : Type*} {l : List α} (h₁ h₂ : l ≠ []) :
    l.getLast h₁ = l.getLast h₂ := rfl

/-- **Alternating chain** strong link / pair. `ChainS scopes st v c cs`: the chain starts
    at `c`, its first link is the strong link `c — d` (head of `cs`), followed by the pair
    `d — e` then the sub-chain `ChainS e gs`. The list `cs` is always non-empty and ends
    with a strong link: no constructor produces `ChainS e []`. -/
inductive ChainS (scopes : Scopes ι) (st : State ι V) (v : V) : ι → List ι → Prop where
  | single {c d : ι} (h : StrongLink scopes st v c d) : ChainS scopes st v c [d]
  | step {c d e : ι} {gs : List ι} (hs : StrongLink scopes st v c d)
      (hw : IsPeer scopes d e) (hrest : ChainS scopes st v e gs) :
      ChainS scopes st v c (d :: e :: gs)

/-- The last element of an alternating chain: if the start cell does not carry `v`, the
    end cell (last element) carries it. Proof by induction on the derivation. -/
theorem chainS_endpoint {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (h : ChainS scopes st v c cs) :
    ∀ (hne : cs ≠ []), ∀ (σ : Solution ι V), State.Compatible scopes st σ →
      σ c ≠ v → σ (cs.getLast hne) = v := by
  induction h with
  | @single c d hs =>
      intro hne σ hσ hcv
      have hd : σ d = v := by
        by_contra h
        exact hcv ((strongLink_exactly_one hs σ hσ).mpr h)
      -- cs = [d] : getLast [d] hne = d
      simpa using hd
  | @step c d e gs hs hw hrest ih =>
      intro hne σ hσ hcv
      -- σ c ≠ v → σ d = v (strong link c—d)
      have hd : σ d = v := by
        by_contra h
        exact hcv ((strongLink_exactly_one hs σ hσ).mpr h)
      -- d, e peers → σ e ≠ v
      have he : σ e ≠ v := by
        intro hve
        obtain ⟨hne', s, hs', hd_mem, he_mem⟩ := hw
        exact hne' (hσ.1 s hs' hd_mem he_mem (hd.trans hve.symm))
      -- gs ≠ []: otherwise ChainS e [] is impossible
      have hgs : gs ≠ [] := by
        intro hgs0; subst hgs0; cases hrest
      -- IH applied to the sub-chain from e
      have hlast : σ (gs.getLast hgs) = v := ih hgs σ hσ he
      -- getLast (d :: e :: gs) hne = getLast gs hgs
      have hcong : (d :: e :: gs).getLast hne = gs.getLast hgs := by
        calc (d :: e :: gs).getLast hne
          _ = (d :: e :: gs).getLast (List.cons_ne_nil d (e :: gs)) :=
            getLast_proof_irrel _ _
          _ = (e :: gs).getLast (List.cons_ne_nil e gs) :=
            List.getLast_cons (List.cons_ne_nil e gs)
          _ = gs.getLast hgs := List.getLast_cons hgs
      rw [hcong]; exact hlast

/-- **x_chain**: in an alternating chain, any cell that sees both ends cannot carry `v`.
    If it did, neither end would carry `v` (they see the target), so the arrival would
    carry `v` (chain endpoint), contradicting the fact that it sees the target. The Python
    solver restricts targets to cells outside the chain; soundness does not need it: the
    argument holds for any cell that is a peer of both ends. -/
theorem xchain_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {start : ι} {cs : List ι} {t : ι} (hchain : ChainS scopes st v start cs) (hne : cs ≠ [])
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ ht
  -- σ start ≠ v: otherwise t and start would both carry v (t sees them)
  have h0 : σ start ≠ v := by
    intro hcv
    obtain ⟨hne', s, hs, htm, hsm⟩ := ht0
    exact hne' (hσ.1 s hs htm hsm (ht.trans hcv.symm))
  -- the arrival carries v
  have hlast : σ (cs.getLast hne) = v := chainS_endpoint hchain hne σ hσ h0
  -- but t sees the arrival → σ (arrival) ≠ v
  have h1 : σ (cs.getLast hne) ≠ v := by
    intro hcv
    obtain ⟨hne', s, hs, htm, hlm⟩ := ht1
    exact hne' (hσ.1 s hs htm hlm (ht.trans hcv.symm))
  exact h1 hlast

/-- x_chain justified: the elimination of `v` at `t` is grounded on the candidate board. -/
theorem xchain_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {start : ι} {cs : List ι} {t : ι} (hchain : ChainS scopes st v start cs) (hne : cs ≠ [])
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t v) :=
  Justified.elim (fun σ hb =>
    xchain_elim hchain hne ht0 ht1 σ (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- **skyscraper**: two rows, each with two candidate positions for `v`, sharing a column
    (the bases `base1`, `base2` see each other). The tops are `top1`, `top2`. At least one
    top carries `v` (dichotomy on `base1`); a cell seeing both tops therefore cannot carry
    `v`. -/
theorem skyscraper_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {top1 base1 base2 top2 t : ι}
    (hrow1 : StrongLink scopes st v top1 base1)
    (hpeer : IsPeer scopes base1 base2)
    (hrow2 : StrongLink scopes st v base2 top2)
    (ht0 : IsPeer scopes t top1) (ht1 : IsPeer scopes t top2) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ
  -- dichotomy: σ top1 = v or σ top2 = v
  have hdich : σ top1 = v ∨ σ top2 = v := by
    by_cases hb1 : σ base1 = v
    · right
      -- base1 = v → base2 ≠ v (peers) → top2 = v
      have hb2 : σ base2 ≠ v := by
        intro hve
        obtain ⟨hne', s, hs, hb1m, hb2m⟩ := hpeer
        exact hne' (hσ.1 s hs hb1m hb2m (hb1.trans hve.symm))
      by_contra h
      exact hb2 ((strongLink_exactly_one hrow2 σ hσ).mpr h)
    · left
      exact (strongLink_exactly_one hrow1 σ hσ).mpr hb1
  intro ht
  rcases hdich with htop1 | htop2
  · obtain ⟨hne', s, hs, htm, htop1m⟩ := ht0
    exact hne' (hσ.1 s hs htm htop1m (ht.trans htop1.symm))
  · obtain ⟨hne', s, hs, htm, htop2m⟩ := ht1
    exact hne' (hσ.1 s hs htm htop2m (ht.trans htop2.symm))

/-- skyscraper justified. -/
theorem skyscraper_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {top1 base1 base2 top2 t : ι}
    (hrow1 : StrongLink scopes st v top1 base1)
    (hpeer : IsPeer scopes base1 base2)
    (hrow2 : StrongLink scopes st v base2 top2)
    (ht0 : IsPeer scopes t top1) (ht1 : IsPeer scopes t top2) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t v) :=
  Justified.elim (fun σ hb =>
    skyscraper_elim hrow1 hpeer hrow2 ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- **two_string_kite**: a row strong link `{free_a, a}` and a column strong link
    `{b, free_b}`, with `a`, `b` in the same block (they see each other, `a ≠ b` — the
    hinge is excluded). The pincers are `free_a`, `free_b`. At least one pincer carries
    `v` (dichotomy on `a`); a cell seeing both pincers cannot carry `v`. -/
theorem twostringkite_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {free_a a b free_b t : ι}
    (hrow : StrongLink scopes st v free_a a)
    (hblock : IsPeer scopes a b)
    (hcol : StrongLink scopes st v b free_b)
    (ht0 : IsPeer scopes t free_a) (ht1 : IsPeer scopes t free_b) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ
  -- dichotomy: σ free_a = v or σ free_b = v
  have hdich : σ free_a = v ∨ σ free_b = v := by
    by_cases ha : σ a = v
    · right
      -- a = v → b ≠ v (same block) → free_b = v
      have hb : σ b ≠ v := by
        intro hve
        obtain ⟨hne', s, hs, ham, hbm⟩ := hblock
        exact hne' (hσ.1 s hs ham hbm (ha.trans hve.symm))
      by_contra h
      exact hb ((strongLink_exactly_one hcol σ hσ).mpr h)
    · left
      exact (strongLink_exactly_one hrow σ hσ).mpr ha
  intro ht
  rcases hdich with hfa | hfb
  · obtain ⟨hne', s, hs, htm, hfam⟩ := ht0
    exact hne' (hσ.1 s hs htm hfam (ht.trans hfa.symm))
  · obtain ⟨hne', s, hs, htm, hfbm⟩ := ht1
    exact hne' (hσ.1 s hs htm hfbm (ht.trans hfb.symm))

/-- two_string_kite justified. -/
theorem twostringkite_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {free_a a b free_b t : ι}
    (hrow : StrongLink scopes st v free_a a)
    (hblock : IsPeer scopes a b)
    (hcol : StrongLink scopes st v b free_b)
    (ht0 : IsPeer scopes t free_a) (ht1 : IsPeer scopes t free_b) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t v) :=
  Justified.elim (fun σ hb =>
    twostringkite_elim hrow hblock hcol ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- **Bivalue**: the cell `c` is free and its candidates are exactly `a` and `b`
    (with `a ≠ b`, as in the Python solver where the cell has exactly two candidates).
    Any compatible solution carries one of the two at `c`. -/
def Bivalue (scopes : Scopes ι) (st : State ι V) (c : ι) (a b : V) : Prop :=
  st c = none ∧ a ≠ b ∧ State.Candidate scopes st c a ∧ State.Candidate scopes st c b ∧
    ∀ w, State.Candidate scopes st c w → w = a ∨ w = b

/-- A compatible solution carries one of the two values of a bivalue cell. -/
theorem bivalue_solution_cases {scopes : Scopes ι} {st : State ι V} {c : ι} {a b : V}
    (h : Bivalue scopes st c a b) (σ : Solution ι V)
    (hσ : State.Compatible scopes st σ) : σ c = a ∨ σ c = b := by
  obtain ⟨hfree, _, _, _, hconf⟩ := h
  have hcand : State.Candidate scopes st c (σ c) :=
    State.candidate_of_compatible hσ hfree
  exact hconf (σ c) hcand

/-! ## XY-chain paths

A bivalue cell carries the two endpoints of one link. Consecutive cells share the link
value and are peers. The path starts with `a` and ends with `b`: if the first cell does
not carry `a`, each link forces the opposite value up to the final cell, which carries `b`.
The Python solver keeps only simple paths of at least three cells; this Lean abstraction
imposes neither filter, since neither is needed for the soundness proof.
-/
inductive XYChainPath (scopes : Scopes ι) (st : State ι V) : ι → V → V → ι → Prop where
  | single {c : ι} {a b : V} (hc : Bivalue scopes st c a b) :
      XYChainPath scopes st c a b c
  | extend {start last next : ι} {a mid new : V}
      (p : XYChainPath scopes st start a mid last)
      (hpeer : IsPeer scopes last next)
      (hn : Bivalue scopes st next mid new) :
      XYChainPath scopes st start a new next

/-- In an XY-chain path, excluding the first value forces the last one. -/
theorem xyChainPath_endpoint {scopes : Scopes ι} {st : State ι V}
    {start finish : ι} {a b : V} (p : XYChainPath scopes st start a b finish) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ start ≠ a → σ finish = b := by
  induction p with
  | single hc =>
      intro σ hσ hstart
      rcases bivalue_solution_cases hc σ hσ with hleft | hright
      · exact False.elim (hstart hleft)
      · exact hright
  | @extend start last a mid new p hpeer hn ih =>
      intro σ hσ hstart
      have hlast : σ last = mid := ih σ hσ hstart
      have hnext_ne : σ finish ≠ mid := by
        intro hnext
        obtain ⟨hne, s, hs, hlast_mem, hnext_mem⟩ := hpeer
        exact hne (hσ.1 s hs hlast_mem hnext_mem (hlast.trans hnext.symm))
      rcases bivalue_solution_cases hn σ hσ with hmid | hnew
      · exact False.elim (hnext_ne hmid)
      · exact hnew

/-- **XY-chain**: if a cell sees both endpoints of a bivalue path whose ends each carry
    `z` among their two values, it cannot carry `z`. -/
theorem xychain_elim {scopes : Scopes ι} {st : State ι V} {z : V}
    {start finish t : ι} (hchain : XYChainPath scopes st start z z finish)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t finish)
    (σ : Solution ι V) (hσ : State.Compatible scopes st σ) : σ t ≠ z := by
  intro ht
  have hstart : σ start ≠ z := by
    intro hvalue
    obtain ⟨hne, s, hs, htm, hstart_mem⟩ := ht0
    exact hne (hσ.1 s hs htm hstart_mem (ht.trans hvalue.symm))
  have hfinish : σ finish = z := xyChainPath_endpoint hchain σ hσ hstart
  obtain ⟨hne, s, hs, htm, hfinish_mem⟩ := ht1
  exact hne (hσ.1 s hs htm hfinish_mem (ht.trans hfinish.symm))

/-- A justified xy_chain elimination on the candidate board. -/
theorem xychain_elim_justified {scopes : Scopes ι} {st : State ι V} {z : V}
    {start finish t : ι} (hchain : XYChainPath scopes st start z z finish)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t finish) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) :=
  Justified.elim (fun σ hb =>
    xychain_elim hchain ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- **Bivalue chain** (`remote_pairs`): a list of cells all bivalue for `{a, b}`, two by
    two consecutive ones being peers. The index `c` is the head of the list; the number of
    links is the length minus one. The Python solver requires at least three links and
    targets outside the chain; soundness requires only one and does not exclude targets on
    the chain (the parity argument always holds). -/
inductive RemoteChain (scopes : Scopes ι) (st : State ι V) (a b : V) : ι → List ι → Prop where
  | single {c : ι} (hc : Bivalue scopes st c a b) : RemoteChain scopes st a b c [c]
  | cons {d e : ι} {es' : List ι} (hd : Bivalue scopes st d a b)
      (hpeer : IsPeer scopes d e) (he : Bivalue scopes st e a b)
      (hrest : RemoteChain scopes st a b e (e :: es')) :
      RemoteChain scopes st a b d (d :: e :: es')

/-- The head of a bivalue chain is bivalue. -/
theorem remoteChain_head_bivalue {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} (h : RemoteChain scopes st a b c es) :
    Bivalue scopes st c a b := by
  cases h with
  | single hc => exact hc
  | cons hd => exact hd

/-- **Peer flip**: two bivalue cells that see each other carry opposite values of `{a, b}`
    in any compatible solution. The value of the second is a candidate (free cell), hence
    `a` or `b`; it is not the same as the first one's (they see each other, hence never the
    same value), so it is the other one. -/
theorem bivalue_peer_flip {scopes : Scopes ι} {st : State ι V} {a b : V} {d e : ι}
    (_hd : Bivalue scopes st d a b) (he : Bivalue scopes st e a b)
    (hpeer : IsPeer scopes d e) (σ : Solution ι V) (hσ : State.Compatible scopes st σ) :
    (σ d = a → σ e = b) ∧ (σ d = b → σ e = a) := by
  obtain ⟨hde, s, hs, hd_mem, he_mem⟩ := hpeer
  obtain ⟨hefree, _, _, _, hconfe⟩ := he
  have hcand : State.Candidate scopes st e (σ e) := State.candidate_of_compatible hσ hefree
  constructor
  · intro hda
    rcases hconfe (σ e) hcand with h | h
    · exact (hde (hσ.1 s hs hd_mem he_mem (hda.trans h.symm))).elim
    · exact h
  · intro hdb
    rcases hconfe (σ e) hcand with h | h
    · exact h
    · exact (hde (hσ.1 s hs hd_mem he_mem (hdb.trans h.symm))).elim

/-- **Ends of a bivalue chain**: the number of links is the length minus one. Odd length
    (even number of links): both ends carry the same value of `{a, b}`. Even length (odd
    number of links): the ends carry opposite values. `remote_pairs` lives on the second
    case. -/
theorem remoteChain_end {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} (h : RemoteChain scopes st a b c es) :
    ∀ (hne : es ≠ []), ∀ (σ : Solution ι V), State.Compatible scopes st σ →
      (es.length % 2 = 1 → (σ c = a → σ (es.getLast hne) = a) ∧
       (σ c = b → σ (es.getLast hne) = b)) ∧
      (es.length % 2 = 0 → (σ c = a → σ (es.getLast hne) = b) ∧
       (σ c = b → σ (es.getLast hne) = a)) := by
  induction h with
  | @single c _hc =>
      intro hne σ hσ
      constructor
      · intro _
        constructor <;> intro h <;> simpa using h
      · intro hpar
        exfalso
        have hlen : List.length [c] = 1 := by simp
        omega
  | @cons d e es' hd hpeer he _hrest ih =>
      intro hne σ hσ
      have hlen : (d :: e :: es').length = (e :: es').length + 1 := by
        rw [List.length_cons]
      -- getLast (d :: e :: es') hne = getLast (e :: es') (cons_ne_nil e es')
      have hcong : List.getLast (d :: e :: es') hne =
          List.getLast (e :: es') (List.cons_ne_nil e es') := by
        calc List.getLast (d :: e :: es') hne
          _ = List.getLast (d :: e :: es') (List.cons_ne_nil d (e :: es')) :=
            getLast_proof_irrel _ _
          _ = List.getLast (e :: es') (List.cons_ne_nil e es') :=
            List.getLast_cons (List.cons_ne_nil e es')
      -- IH applied to the sub-chain from e, and flip by head/tail pair
      have hih := ih (List.cons_ne_nil e es') σ hσ
      have hflip := bivalue_peer_flip hd he hpeer σ hσ
      constructor
      · intro hpar
        have hpar' : (e :: es').length % 2 = 0 := by omega
        obtain ⟨ih_a, ih_b⟩ := (hih.2 hpar')
        -- ih_a : σ e = a → σ L' = b ; ih_b : σ e = b → σ L' = a
        constructor
        · intro hda
          have hgeb : σ e = b := hflip.1 hda
          have hla : σ (List.getLast (e :: es') (List.cons_ne_nil e es')) = a := ih_b hgeb
          rw [hcong]; exact hla
        · intro hdb
          have hgea : σ e = a := hflip.2 hdb
          have hlb : σ (List.getLast (e :: es') (List.cons_ne_nil e es')) = b := ih_a hgea
          rw [hcong]; exact hlb
      · intro hpar
        have hpar' : (e :: es').length % 2 = 1 := by omega
        obtain ⟨ih_a, ih_b⟩ := (hih.1 hpar')
        -- ih_a : σ e = a → σ L' = a ; ih_b : σ e = b → σ L' = b
        constructor
        · intro hda
          have hgeb : σ e = b := hflip.1 hda
          have hlb : σ (List.getLast (e :: es') (List.cons_ne_nil e es')) = b := ih_b hgeb
          rw [hcong]; exact hlb
        · intro hdb
          have hgea : σ e = a := hflip.2 hdb
          have hla : σ (List.getLast (e :: es') (List.cons_ne_nil e es')) = a := ih_a hgea
          rw [hcong]; exact hla

/-- **remote_pairs**: a bivalue chain of even length (odd number of links) has ends with
    opposite values. A cell that sees both ends can therefore carry neither `a` nor `b`:
    if it carried `a`, the head (bivalue) would carry `b`, and the arrival too `b` — but
    the target sees the arrival, contradiction; likewise for `b`. The Python solver
    requires at least three links and targets outside the chain; soundness requires only
    one link. -/
theorem remotePairs_elim {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} {t : ι} (hchain : RemoteChain scopes st a b c es)
    (hne : es ≠ []) (hparity : es.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (es.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ a ∧ σ t ≠ b := by
  intro σ hσ
  obtain ⟨htn, s, hs, htm, hcm⟩ := ht0
  obtain ⟨htn', s', hs', htm', hlm⟩ := ht1
  -- bivalue head: σ c is a candidate, hence in {a, b}
  obtain ⟨hfree, _, _, _, hconf⟩ := remoteChain_head_bivalue hchain
  have hcand : State.Candidate scopes st c (σ c) := State.candidate_of_compatible hσ hfree
  -- chain end (even length: opposite values)
  have hend := (remoteChain_end hchain hne σ hσ).2 hparity
  constructor
  · intro ht
    -- σ c ≠ a: otherwise the target would equalize them (peer cells)
    have hca : σ c ≠ a := fun hcv => htn (hσ.1 s hs htm hcm (ht.trans hcv.symm))
    -- hence σ c = b (candidates exactly a, b)
    have hcb : σ c = b := by
      rcases hconf (σ c) hcand with h | h
      · exact absurd h hca
      · exact h
    -- hence the arrival carries a
    have hla : σ (es.getLast hne) = a := hend.2 hcb
    -- but the target sees the arrival: σ (arrival) ≠ a
    exact (fun hcv => htn' (hσ.1 s' hs' htm' hlm (ht.trans hcv.symm))) hla
  · intro ht
    have hcb : σ c ≠ b := fun hcv => htn (hσ.1 s hs htm hcm (ht.trans hcv.symm))
    have hca : σ c = a := by
      rcases hconf (σ c) hcand with h | h
      · exact h
      · exact absurd h hcb
    have hlb : σ (es.getLast hne) = b := hend.1 hca
    exact (fun hcv => htn' (hσ.1 s' hs' htm' hlm (ht.trans hcv.symm))) hlb

/-- remote_pairs justified: the elimination of `a` at `t` is grounded on the candidate
    board. -/
theorem remotePairs_elim_a_justified {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} {t : ι} (hchain : RemoteChain scopes st a b c es)
    (hne : es ≠ []) (hparity : es.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (es.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t a) :=
  Justified.elim (fun σ hb =>
    (remotePairs_elim hchain hne hparity ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).1)

/-- remote_pairs justified: the elimination of `b` at `t` is grounded on the candidate
    board. -/
theorem remotePairs_elim_b_justified {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} {t : ι} (hchain : RemoteChain scopes st a b c es)
    (hne : es ≠ []) (hparity : es.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (es.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t b) :=
  Justified.elim (fun σ hb =>
    (remotePairs_elim hchain hne hparity ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).2)

/-- **Strong-link path** (`simple_coloring`): a list of cells linked by successive strong
    links for the value `v` — the strong graph that the solver colors. The index `c` is the
    head; the number of links is the length minus one. -/
inductive StrongLinkPath (scopes : Scopes ι) (st : State ι V) (v : V) : ι → List ι → Prop where
  | single {c : ι} : StrongLinkPath scopes st v c [c]
  | cons {a b : ι} {rest : List ι} (h : StrongLink scopes st v a b)
      (p : StrongLinkPath scopes st v b (b :: rest)) :
      StrongLinkPath scopes st v a (a :: b :: rest)

/-- **Alternation along a strong-link path**: each link flips the status of `v`. Odd
    length (even number of links): both ends have the same status with respect to `v`.
    Even length (odd number of links): opposite statuses — exactly one of the two ends
    carries `v`. -/
theorem strongLinkPath_alternates {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (p : StrongLinkPath scopes st v c cs) :
    ∀ (hne : cs ≠ []), ∀ (σ : Solution ι V), State.Compatible scopes st σ →
      (cs.length % 2 = 1 → (σ c = v ↔ σ (cs.getLast hne) = v)) ∧
      (cs.length % 2 = 0 → (σ c = v ↔ σ (cs.getLast hne) ≠ v)) := by
  induction p with
  | @single c =>
      intro hne σ hσ
      constructor
      · intro _
        have hgl : List.getLast [c] hne = c := by simp
        rw [hgl]
      · intro hpar
        exfalso
        have hlen : List.length [c] = 1 := by simp
        omega
  | @cons a b rest h _p ih =>
      intro hne σ hσ
      have hlen : (a :: b :: rest).length = (b :: rest).length + 1 := by
        rw [List.length_cons]
      -- getLast (a :: b :: rest) hne = getLast (b :: rest) (cons_ne_nil b rest)
      have hcong : List.getLast (a :: b :: rest) hne =
          List.getLast (b :: rest) (List.cons_ne_nil b rest) := by
        calc List.getLast (a :: b :: rest) hne
          _ = List.getLast (a :: b :: rest) (List.cons_ne_nil a (b :: rest)) :=
            getLast_proof_irrel _ _
          _ = List.getLast (b :: rest) (List.cons_ne_nil b rest) :=
            List.getLast_cons (List.cons_ne_nil b rest)
      -- the link a—b flips the status; the IH on the sub-chain from b gives the rest
      have hlink : σ a = v ↔ σ b ≠ v := strongLink_exactly_one h σ hσ
      have hih := ih (List.cons_ne_nil b rest) σ hσ
      constructor
      · intro hpar
        -- odd length: the sub-chain (b :: rest) has even length
        have hpar' : (b :: rest).length % 2 = 0 := by omega
        have hop := hih.2 hpar'  -- σ b = v ↔ σ L' ≠ v
        rw [hcong]
        simp only [ne_eq] at hop hlink ⊢
        tauto
      · intro hpar
        -- even length: the sub-chain (b :: rest) has odd length
        have hpar' : (b :: rest).length % 2 = 1 := by omega
        have hsame := hih.1 hpar'  -- σ b = v ↔ σ L' = v
        rw [hcong]
        simp only [ne_eq] at hsame hlink ⊢
        tauto

/-- **Double visibility** (`simple_coloring`): a cell `t` that sees both ends of a
    strong-link path of even length (odd number of links) cannot carry `v`: exactly one
    end carries it (alternation), and `t` sees it. The solver's version speaks of the two
    colors of a connected component; the path version carries the same argument (a cell
    outside the component that sees a cell of each color is linked to them by a path whose
    ends have opposite colors). -/
theorem coloring_double_visibility {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} {t : ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ ht
  -- exactly one of the two ends carries v (even length: opposite statuses)
  have hdich : σ c = v ∨ σ (cs.getLast hne) = v := by
    by_cases hc : σ c = v
    · exact Or.inl hc
    · right
      have haltern := (strongLinkPath_alternates p hne σ hσ).2 hparity
      -- haltern: σ c = v ↔ σ (arrival) ≠ v
      by_contra h
      exact hc (haltern.mpr h)
      -- h: σ (arrival) ≠ v forces σ c = v, contradicts hc
  obtain ⟨htn, s, hs, htm, hcm⟩ := ht0
  obtain ⟨htn', s', hs', htm', hlm⟩ := ht1
  have htc : σ c ≠ v := fun hcv => htn (hσ.1 s hs htm hcm (ht.trans hcv.symm))
  have htl : σ (cs.getLast hne) ≠ v :=
    fun hlv => htn' (hσ.1 s' hs' htm' hlm (ht.trans hlv.symm))
  rcases hdich with hcv | hlv
  · exact htc hcv
  · exact htl hlv

/-- **Color conflict** (`simple_coloring`): two ends of a strong-link path of odd length
    (even number of links) that see each other cannot carry `v`: alternation gives them the
    same status, and peer cells never share the same value. The solver eliminates `v` from
    the whole color group; the path version eliminates it at both ends of the conflicting
    path (extension to the whole group would require the connectivity of the component,
    not formalized here). -/
theorem coloring_conflict_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 1)
    (hpeers : IsPeer scopes c (cs.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ →
      σ c ≠ v ∧ σ (cs.getLast hne) ≠ v := by
  intro σ hσ
  have haltern := (strongLinkPath_alternates p hne σ hσ).1 hparity
  -- haltern: σ c = v ↔ σ (arrival) = v (odd length: same status)
  obtain ⟨hpn, s, hs, hc_mem, hl_mem⟩ := hpeers
  constructor
  · intro hcv
    have hlv : σ (cs.getLast hne) = v := haltern.mp hcv
    exact hpn (hσ.1 s hs hc_mem hl_mem (hcv.trans hlv.symm))
  · intro hlv
    have hcv : σ c = v := haltern.mpr hlv
    exact hpn (hσ.1 s hs hc_mem hl_mem (hcv.trans hlv.symm))

/-- simple_coloring, double visibility: the elimination of `v` at `t` is grounded on the
    candidate board. -/
theorem coloring_double_visibility_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} {t : ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t v) :=
  Justified.elim (fun σ hb =>
    coloring_double_visibility p hne hparity ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- simple_coloring, conflict: the elimination of `v` at the path head is grounded on the
    candidate board. -/
theorem coloring_conflict_elim_head_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 1)
    (hpeers : IsPeer scopes c (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c v) :=
  Justified.elim (fun σ hb =>
    (coloring_conflict_elim p hne hparity hpeers σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).1)

/-- simple_coloring, conflict: the elimination of `v` at the path tail is grounded on the
    candidate board. -/
theorem coloring_conflict_elim_last_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 1)
    (hpeers : IsPeer scopes c (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim (cs.getLast hne) v) :=
  Justified.elim (fun σ hb =>
    (coloring_conflict_elim p hne hparity hpeers σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).2)

/-!
## Witnesses and counterexamples
-/

/-- A compatible solution that carries the value at the target refutes the elimination. -/
private theorem chains_not_justified_of_solution {scopes : Scopes ι} {st : State ι V}
    {σ : Solution ι V} {c : ι} {v : V} (hσ : State.Compatible scopes st σ)
    (hval : σ c = v) :
    ¬ Justified scopes (candidateBoard scopes st) (Effect.elim c v) := by
  intro h
  have hcompat := (compatible_candidateBoard_iff scopes st σ).mpr hσ
  cases h with
  | elim hf => exact hf σ hcompat hval

/-- x_chain witness — the three scopes: the full house `{0, 1, 2}` and two pairs. -/
def xChainWScopes : Scopes (Fin 4) := {({0, 1, 2} : Finset (Fin 4)), {0, 3}, {1, 3}}

/-- x_chain witness — the clues: the cell `2` carries the value `1`. -/
def xChainWState : State (Fin 4) (Fin 3) := fun c => if c = 2 then some 1 else none

/-- x_chain witness — the solution: `0, 2, 1, 1`. -/
def xChainWSolution : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 2 else 1

/-- The x_chain witness solution respects the scopes and the clues. -/
theorem xChainW_compatible :
    State.Compatible xChainWScopes xChainWState xChainWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- The strong link `0 — 1` on the value `0` (full house `{0, 1, 2}`). -/
theorem xChainW_link : StrongLink xChainWScopes xChainWState 0 0 1 := by
  refine ⟨{0, 1, 2}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({0, 1, 2} : Finset (Fin 4)) 0 (by decide)
      (hσ.1 ({0, 1, 2} : Finset (Fin 4)) (by decide))

/-- The chain `0 → 1` of the x_chain witness. -/
theorem xChainWChain : ChainS xChainWScopes xChainWState 0 0 [1] := ChainS.single xChainW_link

/-- The x_chain witness applies: the cell `3` sees both ends of the chain, so the value
    `0` is eliminated — and it remains a candidate there before the step. -/
theorem witness_x_chain_fires :
    (candidateBoard xChainWScopes xChainWState).cands 3 0 ∧
      Justified xChainWScopes (candidateBoard xChainWScopes xChainWState) (Effect.elim 3 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact xchain_elim_justified xChainWChain (by decide)
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-- skyscraper witness — the five scopes: two full houses sharing a column
    (`{0, 1, 5}` and `{2, 3, 6}`), the hinge pair `{1, 2}`, and the two visibility pairs
    `{0, 4}`, `{3, 4}`. -/
def skyWScopes : Scopes (Fin 7) :=
  {({0, 1, 5} : Finset (Fin 7)), {2, 3, 6}, {1, 2}, {0, 4}, {3, 4}}

/-- skyscraper witness — the clues: the cells `5` and `6` carry the value `1`. -/
def skyWState : State (Fin 7) (Fin 3) := fun c => if c = 5 ∨ c = 6 then some 1 else none

/-- skyscraper witness — the solution: `0, 2, 0, 2, 1, 1, 1`. -/
def skyWSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 ∨ c = 2 then 0 else if c = 1 ∨ c = 3 then 2 else 1

set_option maxRecDepth 2000 in
/-- The skyscraper witness solution respects the scopes and the clues. -/
theorem skyW_compatible : State.Compatible skyWScopes skyWState skyWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- The strong link `0 — 1` on the value `0` (full house `{0, 1, 5}`). -/
theorem skyW_link1 : StrongLink skyWScopes skyWState 0 0 1 := by
  refine ⟨{0, 1, 5}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({0, 1, 5} : Finset (Fin 7)) 0 (by decide)
      (hσ.1 ({0, 1, 5} : Finset (Fin 7)) (by decide))

/-- The strong link `2 — 3` on the value `0` (full house `{2, 3, 6}`). -/
theorem skyW_link2 : StrongLink skyWScopes skyWState 0 2 3 := by
  refine ⟨{2, 3, 6}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({2, 3, 6} : Finset (Fin 7)) 0 (by decide)
      (hσ.1 ({2, 3, 6} : Finset (Fin 7)) (by decide))

/-- The hinge: the cells `1` and `2` see each other (pair `{1, 2}`). -/
theorem skyW_hinge : IsPeer skyWScopes 1 2 := by simp only [IsPeer]; decide

/-- The strong link `1 — 2` on the value `0` (hinge pair). Presence is not given by a full
    house: it follows from the clues — the cells `5` and `6` both carry `1`, so `0` figures
    in `{0, 1, 5}`, hence in `{1, 2}`. -/
theorem skyW_hinge_link : StrongLink skyWScopes skyWState 0 1 2 := by
  refine ⟨{1, 2}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    have h5 : σ 5 = 1 := hσ.2 5 1 (by decide)
    have h6 : σ 6 = 1 := hσ.2 6 1 (by decide)
    have hAD1 := hσ.1 ({0, 1, 5} : Finset (Fin 7)) (by decide)
    have hAD2 := hσ.1 ({2, 3, 6} : Finset (Fin 7)) (by decide)
    have hpair := hσ.1 ({1, 2} : Finset (Fin 7)) (by decide)
    by_cases h10 : σ 1 = 0
    · exact ⟨1, by decide, h10⟩
    · have h1ne1 : σ 1 ≠ 1 :=
        fun h => absurd (hAD1 (c := 1) (c' := 5) (by decide) (by decide) (h.trans h5.symm))
          (by decide)
      have h1' : σ 1 = 2 := by omega
      have h2ne2 : σ 2 ≠ 2 :=
        fun h => absurd (hpair (c := 1) (c' := 2) (by decide) (by decide) (h1'.trans h.symm))
          (by decide)
      have h2ne1 : σ 2 ≠ 1 :=
        fun h => absurd (hAD2 (c := 2) (c' := 6) (by decide) (by decide) (h.trans h6.symm))
          (by decide)
      have h2 : σ 2 = 0 := by omega
      exact ⟨2, by decide, h2⟩

/-- The skyscraper witness applies: the cell `4` sees both tops (`0` and `3`), so the value
    `0` is eliminated — and it remains a candidate there before the step. -/
theorem witness_skyscraper_fires :
    (candidateBoard skyWScopes skyWState).cands 4 0 ∧
      Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 4 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact skyscraper_elim_justified skyW_link1 skyW_hinge skyW_link2
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-- The two_string_kite witness applies on the same board: same shape of hypotheses
    (row link, block pair, column link, target seeing both pincers) — the isomorphism of
    the two rules is visible in the statements. -/
theorem witness_two_string_kite_fires :
    (candidateBoard skyWScopes skyWState).cands 4 0 ∧
      Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 4 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    twostringkite_elim_justified skyW_link1 skyW_hinge skyW_link2
      (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)⟩

/-- remote_pairs witness — the five scopes: the triangle `{0, 1}`, `{0, 3}`, `{1, 3}` of
    the bivalue cells, and the two pairs `{0, 2}`, `{1, 2}` seen from the target. -/
def xRemoteWScopes : Scopes (Fin 4) :=
  {({0, 1} : Finset (Fin 4)), {0, 3}, {1, 3}, {0, 2}, {1, 2}}

/-- remote_pairs witness — the clue: the cell `3` carries the value `2`. -/
def xRemoteWState : State (Fin 4) (Fin 3) := fun c => if c = 3 then some 2 else none

/-- remote_pairs witness — the solution: `0, 1, 2, 2`. -/
def xRemoteWSolution : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 1 else 2

/-- The remote_pairs witness solution respects the scopes and the clue. -/
theorem xRemoteW_compatible :
    State.Compatible xRemoteWScopes xRemoteWState xRemoteWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- The cell `0` is bivalue `{0, 1}`: the clue `2` at the cell `3` (which sees it) excludes
    the third candidate. -/
theorem xRemoteW_biv0 : Bivalue xRemoteWScopes xRemoteWState 0 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- The cell `1` is bivalue `{0, 1}`, by symmetry. -/
theorem xRemoteW_biv1 : Bivalue xRemoteWScopes xRemoteWState 1 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- The even chain `0 → 1` of the remote_pairs witness. -/
theorem xRemoteWChain : RemoteChain xRemoteWScopes xRemoteWState 0 1 0 [0, 1] :=
  RemoteChain.cons xRemoteW_biv0 (by simp only [IsPeer]; decide) xRemoteW_biv1
    (RemoteChain.single xRemoteW_biv1)

/-- The remote_pairs witness applies: the cell `2` sees both ends, so the values `0` and
    `1` are eliminated — and they remain candidates there before the step. -/
theorem witness_remote_pairs_fires :
    (candidateBoard xRemoteWScopes xRemoteWState).cands 2 0 ∧
      (candidateBoard xRemoteWScopes xRemoteWState).cands 2 1 ∧
      Justified xRemoteWScopes (candidateBoard xRemoteWScopes xRemoteWState) (Effect.elim 2 0) ∧
      Justified xRemoteWScopes (candidateBoard xRemoteWScopes xRemoteWState) (Effect.elim 2 1) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_, ?_⟩
  · exact remotePairs_elim_a_justified xRemoteWChain (by decide) (by decide)
      (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)
  · exact remotePairs_elim_b_justified xRemoteWChain (by decide) (by decide)
      (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-- x_chain counterexample — the scopes: a single pair `{0, 1}`, not a full house. -/
def xChainCScopes : Scopes (Fin 3) := {({0, 1} : Finset (Fin 3))}

/-- x_chain counterexample — the clues: none. -/
def xChainCState : State (Fin 3) (Fin 3) := fun _ => none

/-- x_chain counterexample — the solution: `1, 2, 0`. The value `0` sits at the cell `2`,
    which remains a candidate: without a full house, no strong link exists, hence no
    chain, and the elimination is not justified. -/
def xChainCSolution : Solution (Fin 3) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 then 2 else 0

/-- The x_chain counterexample solution respects the scope. -/
theorem xChainC_compatible :
    State.Compatible xChainCScopes xChainCState xChainCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- x_chain counterexample: `0` remains a candidate at the cell `2`, but its elimination
    is not justified. -/
theorem witness_x_chain_not_justified :
    (candidateBoard xChainCScopes xChainCState).cands 2 0 ∧
      ¬ Justified xChainCScopes (candidateBoard xChainCScopes xChainCState) (Effect.elim 2 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution xChainC_compatible (by decide)⟩

/-- skyscraper counterexample — the scopes: the witness board minus the hinge pair
    `{1, 2}`. The two full houses remain; the bases `1` and `2` no longer see each other. -/
def skyCScopes : Scopes (Fin 7) :=
  {({0, 1, 5} : Finset (Fin 7)), {2, 3, 6}, {0, 4}, {3, 4}}

/-- skyscraper counterexample — the clues: as in the witness. -/
def skyCState : State (Fin 7) (Fin 3) := fun c => if c = 5 ∨ c = 6 then some 1 else none

/-- skyscraper counterexample — the solution: `2, 0, 0, 2, 0, 1, 1`. The value `0` sits at
    the cell `4`, which remains a candidate: the two strong links exist, the target sees
    both tops, but the bases are not peers — the dichotomy falls. -/
def skyCSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 1 ∨ c = 2 ∨ c = 4 then 0 else if c = 0 ∨ c = 3 then 2 else 1

set_option maxRecDepth 2000 in
/-- The skyscraper counterexample solution respects the scopes and the clues. -/
theorem skyC_compatible : State.Compatible skyCScopes skyCState skyCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- skyscraper counterexample: `0` remains a candidate at the cell `4`, but its
    elimination is not justified. -/
theorem witness_skyscraper_not_justified :
    (candidateBoard skyCScopes skyCState).cands 4 0 ∧
      ¬ Justified skyCScopes (candidateBoard skyCScopes skyCState) (Effect.elim 4 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution skyC_compatible (by decide)⟩

/-- two_string_kite counterexample — the scopes: the witness board minus the scope
    `{2, 3, 6}`. No scope contains `2` and `3`: the column link is missing. -/
def skyKScopes : Scopes (Fin 6) :=
  {({0, 1, 5} : Finset (Fin 6)), {1, 2}, {0, 4}, {3, 4}}

/-- two_string_kite counterexample — the clue: the cell `5` carries the value `1`. -/
def skyKState : State (Fin 6) (Fin 3) := fun c => if c = 5 then some 1 else none

/-- two_string_kite counterexample — the solution: `2, 0, 1, 1, 0, 1`. The value `0` sits
    at the cell `4`, which remains a candidate: the row link and the hinge exist, the
    target sees both pincers, but the column link is missing. -/
def skyKSolution : Solution (Fin 6) (Fin 3) := fun c =>
  if c = 0 then 2 else if c = 1 ∨ c = 4 then 0 else 1

/-- The two_string_kite counterexample solution respects the scopes and the clue. -/
theorem skyK_compatible : State.Compatible skyKScopes skyKState skyKSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- two_string_kite counterexample: `0` remains a candidate at the cell `4`, but its
    elimination is not justified. -/
theorem witness_two_string_kite_not_justified :
    (candidateBoard skyKScopes skyKState).cands 4 0 ∧
      ¬ Justified skyKScopes (candidateBoard skyKScopes skyKState) (Effect.elim 4 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution skyK_compatible (by decide)⟩

/-- remote_pairs counterexample — the scopes: the pair `{0, 1}` (bivalue cell) and the
    pair `{0, 2}` (seen from the target). -/
def xRemoteCScopes : Scopes (Fin 3) := {({0, 1} : Finset (Fin 3)), {0, 2}}

/-- remote_pairs counterexample — the clue: the cell `1` carries the value `2`. -/
def xRemoteCState : State (Fin 3) (Fin 3) := fun c => if c = 1 then some 2 else none

/-- remote_pairs counterexample — the solution: `0, 2, 1`. The value `1` sits at the cell
    `2`, which remains a candidate. -/
def xRemoteCSolution : Solution (Fin 3) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 2 else 1

/-- The remote_pairs counterexample solution respects the scopes and the clue. -/
theorem xRemoteC_compatible :
    State.Compatible xRemoteCScopes xRemoteCState xRemoteCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- The cell `0` is bivalue `{0, 1}` for the remote_pairs counterexample. -/
theorem xRemoteC_biv0 : Bivalue xRemoteCScopes xRemoteCState 0 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- remote_pairs counterexample: a single bivalue cell gives a chain of odd length (`[0]`,
    one cell); the parity hypothesis fails. The chain exists, the target sees its only
    end, the value `1` remains a candidate at the cell `2` — and a compatible solution
    carries it: the elimination is not justified. -/
theorem witness_remote_pairs_not_justified :
    RemoteChain xRemoteCScopes xRemoteCState 0 1 0 [0] ∧
      (candidateBoard xRemoteCScopes xRemoteCState).cands 2 1 ∧
      ¬ Justified xRemoteCScopes (candidateBoard xRemoteCScopes xRemoteCState) (Effect.elim 2 1) :=
  ⟨RemoteChain.single xRemoteC_biv0,
    Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution xRemoteC_compatible (by decide)⟩

/-- The strong-link path `0 → 1 → 2` of the witness board: the links are the full house
    `{0, 1, 5}` and the hinge `{1, 2}`. Odd length, and its ends `0` and `2` are not peers
    (no scope contains both of them). -/
theorem skyWPath : StrongLinkPath skyWScopes skyWState 0 0 [0, 1, 2] :=
  StrongLinkPath.cons skyW_link1
    (StrongLinkPath.cons skyW_hinge_link (StrongLinkPath.single))

/-- simple_coloring counterexample: the path `0 → 1 → 2` exists on the witness board, and
    `0` remains a candidate at each of its ends — but the ends are not peers, the conflict
    hypothesis fails, and a compatible solution (the witness one) carries `0` at both:
    neither of the two eliminations is justified. -/
theorem witness_coloring_not_justified :
    (candidateBoard skyWScopes skyWState).cands 0 0 ∧
      (candidateBoard skyWScopes skyWState).cands 2 0 ∧
      ¬ Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 0 0) ∧
      ¬ Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 2 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution skyW_compatible (by decide),
    chains_not_justified_of_solution skyW_compatible (by decide)⟩

/-- simple_coloring witness — the scopes: the full house `{0, 1, 2}` carries the strong
    link on the value `0`, and the pairs `{0, 3}`, `{1, 3}` make the cell `3` a target that
    sees both ends of the path. -/
def colWScopes : Scopes (Fin 4) := {({0, 1, 2} : Finset (Fin 4)), {0, 3}, {1, 3}}

/-- simple_coloring witness — the clues: the cell `2` carries the value `2`, the only fixed
    cell; it is not a candidate for `0`, so only `0` and `1` are candidates in the house. -/
def colWState : State (Fin 4) (Fin 3) := fun c => if c = 2 then some 2 else none

/-- simple_coloring witness — the solution: `0, 1, 2, 2`. -/
def colWSolution : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 1 else 2

/-- The simple_coloring witness solution respects the scopes and the clues. -/
theorem colW_compatible :
    State.Compatible colWScopes colWState colWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- The strong link `0 — 1` on the value `0` (full house `{0, 1, 2}`). -/
theorem colW_link : StrongLink colWScopes colWState 0 0 1 := by
  refine ⟨{0, 1, 2}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({0, 1, 2} : Finset (Fin 4)) 0 (by decide)
      (hσ.1 ({0, 1, 2} : Finset (Fin 4)) (by decide))

/-- The strong-link path `0 → 1` of the simple_coloring witness: a single link, hence an
    even length — the two colours of a connected component. -/
theorem colWPath : StrongLinkPath colWScopes colWState 0 0 [0, 1] :=
  StrongLinkPath.cons colW_link (StrongLinkPath.single)

/-- The simple_coloring witness applies: the cell `3` sees both ends of the path `0 → 1`
    (even length, opposite statuses), so the value `0` is eliminated at `3` — and it remains
    a candidate there before the step. -/
theorem witness_coloring_fires :
    (candidateBoard colWScopes colWState).cands 3 0 ∧
      Justified colWScopes (candidateBoard colWScopes colWState) (Effect.elim 3 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact coloring_double_visibility_justified colWPath (by decide) (by decide)
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-! ## XY-chain witness -/

/-- Witness scopes: three bivalue cells in a chain, both endpoints visible from target
    `3`, plus one clue per cell to exclude its third candidate. -/
def xyChainWScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 4}, {1, 5}, {2, 6}, {0, 3}, {2, 3}}

/-- Cells `4`, `5`, and `6` are fixed to `2`, `0`, and `1`, respectively. -/
def xyChainWState : State (Fin 7) (Fin 3) := fun c =>
  if c = 4 then some 2 else if c = 5 then some 0 else if c = 6 then some 1 else none

/-- A compatible solution for the XY-chain witness. -/
def xyChainWSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 1 else if c = 2 then 2 else
    if c = 3 then 1 else if c = 4 then 2 else if c = 5 then 0 else 1

set_option maxRecDepth 2000 in
/-- The XY-chain witness solution respects the scopes and clues. -/
theorem xyChainW_compatible :
    State.Compatible xyChainWScopes xyChainWState xyChainWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- The witness cells carry the pairs `{0, 1}`, `{1, 2}`, and `{2, 0}`. -/
theorem xyChainW_biv0 : Bivalue xyChainWScopes xyChainWState 0 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

theorem xyChainW_biv1 : Bivalue xyChainWScopes xyChainWState 1 1 2 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

theorem xyChainW_biv2 : Bivalue xyChainWScopes xyChainWState 2 2 0 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- The XY-chain path `0 → 1 → 2`, with `0` at both endpoints. -/
theorem xyChainWPath : XYChainPath xyChainWScopes xyChainWState 0 0 0 2 :=
  XYChainPath.extend
    (XYChainPath.extend (XYChainPath.single xyChainW_biv0)
      (by simp only [IsPeer]; decide) xyChainW_biv1)
    (by simp only [IsPeer]; decide) xyChainW_biv2

/-- The XY-chain witness eliminates `0` at `3`, where it is still a candidate. -/
theorem witness_xy_chain_fires :
    (candidateBoard xyChainWScopes xyChainWState).cands 3 0 ∧
      Justified xyChainWScopes (candidateBoard xyChainWScopes xyChainWState)
        (Effect.elim 3 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact xychain_elim_justified xyChainWPath
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-- Without target visibility from the second endpoint, the elimination fails. -/
def xyChainCScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 4}, {1, 5}, {2, 6}, {0, 3}}

def xyChainCState : State (Fin 7) (Fin 3) := xyChainWState

/-- The solution carries `0` at target `3` when it does not see the second endpoint `2`. -/
def xyChainCSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 then 2 else if c = 2 then 0 else
    if c = 3 then 0 else if c = 4 then 2 else if c = 5 then 0 else 1

set_option maxRecDepth 2000 in
theorem xyChainC_compatible :
    State.Compatible xyChainCScopes xyChainCState xyChainCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- The target remains a candidate but the elimination is unjustified without visibility
    of both endpoints. -/
theorem witness_xy_chain_not_justified :
    (candidateBoard xyChainCScopes xyChainCState).cands 3 0 ∧
      ¬ Justified xyChainCScopes (candidateBoard xyChainCScopes xyChainCState)
        (Effect.elim 3 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution xyChainC_compatible (by decide)⟩

end Sudoku_en