import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles

/-!
# Sudoku.Chains — les chaînes d'inférence

T5f et une partie de T5g (`xy_chain`) de #31021 (volet 4 de l'EPIC #26242),
sous-issue de #29197.

Ce module traite les règles de la famille « chaîne » de `inference_trace.py` :
`xy_chain`, `x_chain`, `skyscraper`, `two_string_kite`, `remote_pairs` et `simple_coloring`.

## Le lien fort

Une **liaison forte** sur une valeur `v` entre deux cases `a`, `b` d'une portée `s` :
`a ≠ b`, aucune case de `s` n'est fixée à `v`, seules `a` et `b` sont candidates pour
`v` dans `s`, et `v` figure dans `s` pour toute solution compatible. C'est exactement la
configuration « deux positions » d'une portée : dans toute solution, l'une et l'une seule
des deux cases porte `v` (`strongLink_exactly_one`).

## Les chaînes

`ChainS` encode une chaîne alternant lien fort / paire (lien faible) : elle commence en
`c`, son premier maillon est un lien fort `c — d`, puis une paire `d — e`, puis une
sous-chaîne depuis `e`. Le lemme d'extrémité `chainS_endpoint` (induction sur la
dérivation) dit : si la case de départ ne porte pas `v`, la case d'arrivée la porte. Le
`skyscraper` et le `two_string_kite` sont des chaînes à trois maillons ; on les prouve
directement par dichotomie sur la base, sans induction.

`remote_pairs` et `simple_coloring` demandent une induction séparée (chaîne bi-valeur /
coloration bipartite connexe) et sont traités plus bas.

## Témoins et contre-exemples

Chaque règle est livrée avec un **témoin** concret : un petit plateau (portées, indice,
solution) où la règle s'applique — l'élimination est `Justified` — et au moins un
**contre-exemple** : un plateau où les hypothèses structurelles de la règle cassent, et
une solution compatible porte la valeur en la cible (cette valeur y reste candidate).
Les plateaux sont petits (`Fin 3` à `Fin 7` cases, `Fin 3` valeurs) ; les vérifications
finies sont déchargées par le calcul (`decide`).
-/

namespace Sudoku

variable {ι V : Type*}

/-- **Liaison forte** sur la valeur `v` entre les cases `a` et `b` : elles partagent une
    portée `s` où `v` n'est fixé nulle part, où elles sont les seules candidates, et où `v`
    doit apparaître. Dans toute solution compatible, `a` et `b` portent `v` l'une après
    l'autre, jamais ensemble (cf `strongLink_exactly_one`). C'est la traduction de la
    configuration « exactement deux positions » du solveur Python. -/
def StrongLink (scopes : Scopes ι) (st : State ι V) (v : V) (a b : ι) : Prop :=
  ∃ s ∈ scopes, a ∈ s ∧ b ∈ s ∧ a ≠ b ∧
    (∀ c ∈ s, st c ≠ some v) ∧
    (∀ c ∈ s, State.Candidate scopes st c v → c = a ∨ c = b) ∧
    (∀ σ, State.Compatible scopes st σ → PresentIn σ s v)

/-- Dans une liaison forte, une solution compatible porte `v` en `a` ssi elle ne la porte
    pas en `b`. -/
theorem strongLink_exactly_one {scopes : Scopes ι} {st : State ι V} {v : V} {a b : ι}
    (h : StrongLink scopes st v a b) (σ : Solution ι V) (hσ : State.Compatible scopes st σ) :
    σ a = v ↔ σ b ≠ v := by
  obtain ⟨s, hs, ha, hb, hab, hnoV, hconf, hpres⟩ := h
  constructor
  · -- direct : σ a = v et σ b = v donneraient a = b (injectivité sur s)
    intro hav hbv
    exact hab (hσ.1 s hs ha hb (hav.trans hbv.symm))
  · -- réciproque : σ b ≠ v force σ a = v
    intro hbv
    obtain ⟨p, hp, hpv⟩ := hpres σ hσ
    -- p est libre : sinon st p = some w avec w = σ p = v, exclu par hnoV
    have hpfree : st p = none := by
      by_contra hne
      cases h : st p with
      | none => exact hne h
      | some w =>
        have : w = v := (hσ.2 p w h).symm.trans hpv
        exact (hnoV p hp) (this ▸ h)
    -- p est candidat pour v : libre, et aucun pair ne porte v (sinon σ pair = σ p = v)
    have hcand : State.Candidate scopes st p v := by
      refine ⟨hpfree, ?_⟩
      intro q hq hqs
      obtain ⟨hqne, t, ht, hqm, hqm'⟩ := hq
      have hqp : σ q = v := hσ.2 q v hqs
      exact hqne (hσ.1 t ht hqm hqm' (hpv.trans hqp.symm))
    -- confinement : p = a ou p = b ; p = b contredit σ b ≠ v
    rcases hconf p hp hcand with rfl | rfl
    · exact hpv
    · exact absurd hpv hbv

/-- Le résultat de `getLast` ne dépend pas de la preuve de non-vacuité (irrélevance de
    la preuve pour un `Prop`). -/
theorem getLast_proof_irrel {α : Type*} {l : List α} (h₁ h₂ : l ≠ []) :
    l.getLast h₁ = l.getLast h₂ := rfl

/-- **Chaîne alternée** lien fort / paire. `ChainS scopes st v c cs` : la chaîne part de
    `c`, son premier maillon est le lien fort `c — d` (tête de `cs`), suivi de la paire
    `d — e` puis de la sous-chaîne `ChainS e gs`. La liste `cs` est toujours non vide et se
    termine par un lien fort : aucun constructeur ne produit `ChainS e []`. -/
inductive ChainS (scopes : Scopes ι) (st : State ι V) (v : V) : ι → List ι → Prop where
  | single {c d : ι} (h : StrongLink scopes st v c d) : ChainS scopes st v c [d]
  | step {c d e : ι} {gs : List ι} (hs : StrongLink scopes st v c d)
      (hw : IsPeer scopes d e) (hrest : ChainS scopes st v e gs) :
      ChainS scopes st v c (d :: e :: gs)

/-- Le dernier élément d'une chaîne alternée : si la case de départ ne porte pas `v`, la
    case d'arrivée (dernier élément) la porte. Preuve par induction sur la dérivation. -/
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
      -- σ c ≠ v → σ d = v (lien fort c—d)
      have hd : σ d = v := by
        by_contra h
        exact hcv ((strongLink_exactly_one hs σ hσ).mpr h)
      -- d, e pairs → σ e ≠ v
      have he : σ e ≠ v := by
        intro hve
        obtain ⟨hne', s, hs', hd_mem, he_mem⟩ := hw
        exact hne' (hσ.1 s hs' hd_mem he_mem (hd.trans hve.symm))
      -- gs ≠ [] : sinon ChainS e [] est impossible
      have hgs : gs ≠ [] := by
        intro hgs0; subst hgs0; cases hrest
      -- IH appliquée à la sous-chaîne depuis e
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

/-- **x_chain** : dans une chaîne alternée, toute case qui voit les deux extrémités ne peut
    pas porter `v`. Si elle le portait, aucune extrémité ne porterait `v` (elles voient la
    cible), donc l'arrivée porterait `v` (extrémité de chaîne), contre le fait qu'elle voit
    la cible. Le solveur Python restreint les cibles aux cases hors de la chaîne ; la
    soundness n'en a pas besoin : l'argument vaut pour toute case paire des deux
    extrémités. -/
theorem xchain_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {start : ι} {cs : List ι} {t : ι} (hchain : ChainS scopes st v start cs) (hne : cs ≠ [])
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ ht
  -- σ start ≠ v : sinon t et start porteraient v tous deux (t les voit)
  have h0 : σ start ≠ v := by
    intro hcv
    obtain ⟨hne', s, hs, htm, hsm⟩ := ht0
    exact hne' (hσ.1 s hs htm hsm (ht.trans hcv.symm))
  -- l'arrivée porte v
  have hlast : σ (cs.getLast hne) = v := chainS_endpoint hchain hne σ hσ h0
  -- mais t voit l'arrivée → σ (arrivée) ≠ v
  have h1 : σ (cs.getLast hne) ≠ v := by
    intro hcv
    obtain ⟨hne', s, hs, htm, hlm⟩ := ht1
    exact hne' (hσ.1 s hs htm hlm (ht.trans hcv.symm))
  exact h1 hlast

/-- x_chain justifié : l'élimination de `v` en `t` est fondée sur le plateau de candidats. -/
theorem xchain_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {start : ι} {cs : List ι} {t : ι} (hchain : ChainS scopes st v start cs) (hne : cs ≠ [])
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t v) :=
  Justified.elim (fun σ hb =>
    xchain_elim hchain hne ht0 ht1 σ (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- **skyscraper** : deux lignes, chacune avec deux positions candidates pour `v`, partageant
    une colonne (les bases `base1`, `base2` se voient). Les toits sont `top1`, `top2`. Au
    moins un toit porte `v` (dichotomie sur `base1`) ; une case voyant les deux toits ne peut
    donc pas porter `v`. -/
theorem skyscraper_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {top1 base1 base2 top2 t : ι}
    (hrow1 : StrongLink scopes st v top1 base1)
    (hpeer : IsPeer scopes base1 base2)
    (hrow2 : StrongLink scopes st v base2 top2)
    (ht0 : IsPeer scopes t top1) (ht1 : IsPeer scopes t top2) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ
  -- dichotomie : σ top1 = v ou σ top2 = v
  have hdich : σ top1 = v ∨ σ top2 = v := by
    by_cases hb1 : σ base1 = v
    · right
      -- base1 = v → base2 ≠ v (paires) → top2 = v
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

/-- skyscraper justifié. -/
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

/-- **two_string_kite** : un lien fort de ligne `{free_a, a}` et un lien fort de colonne
    `{b, free_b}`, avec `a`, `b` dans un même bloc (ils se voient, `a ≠ b` — la charnière
    est exclue). Les pincers sont `free_a`, `free_b`. Au moins un pincer porte `v`
    (dichotomie sur `a`) ; une case voyant les deux pincers ne peut pas porter `v`. -/
theorem twostringkite_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {free_a a b free_b t : ι}
    (hrow : StrongLink scopes st v free_a a)
    (hblock : IsPeer scopes a b)
    (hcol : StrongLink scopes st v b free_b)
    (ht0 : IsPeer scopes t free_a) (ht1 : IsPeer scopes t free_b) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ
  -- dichotomie : σ free_a = v ou σ free_b = v
  have hdich : σ free_a = v ∨ σ free_b = v := by
    by_cases ha : σ a = v
    · right
      -- a = v → b ≠ v (même bloc) → free_b = v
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

/-- two_string_kite justifié. -/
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

/-- **Bi-valeur** : la cellule `c` est libre et ses candidates sont exactement `a` et `b`
    (avec `a ≠ b`, comme dans le solveur Python où la cellule a exactement deux
    candidats). Toute solution compatible porte en `c` l'une des deux. -/
def Bivalue (scopes : Scopes ι) (st : State ι V) (c : ι) (a b : V) : Prop :=
  st c = none ∧ a ≠ b ∧ State.Candidate scopes st c a ∧ State.Candidate scopes st c b ∧
    ∀ w, State.Candidate scopes st c w → w = a ∨ w = b

/-- Une solution compatible porte l'une des deux valeurs d'une cellule bi-valeur. -/
theorem bivalue_solution_cases {scopes : Scopes ι} {st : State ι V} {c : ι} {a b : V}
    (h : Bivalue scopes st c a b) (σ : Solution ι V)
    (hσ : State.Compatible scopes st σ) : σ c = a ∨ σ c = b := by
  obtain ⟨hfree, _, _, _, hconf⟩ := h
  have hcand : State.Candidate scopes st c (σ c) :=
    State.candidate_of_compatible hσ hfree
  exact hconf (σ c) hcand

/-! ## Chemins XY-chain

Une case bi-valeur porte les deux extrémités d'un maillon. Deux cases successives
partagent la valeur de liaison et sont paires. Le chemin part avec `a` et finit avec `b` :
si la première case ne porte pas `a`, chaque maillon force la valeur opposée jusqu'à la
case finale, qui porte `b`. Le solveur Python ne retient que des chemins simples d'au moins
trois cases ; cette abstraction Lean n'impose pas ces deux filtres, inutiles à la preuve de
soundness. -/
inductive XYChainPath (scopes : Scopes ι) (st : State ι V) : ι → V → V → ι → Prop where
  | single {c : ι} {a b : V} (hc : Bivalue scopes st c a b) :
      XYChainPath scopes st c a b c
  | extend {start last next : ι} {a mid new : V}
      (p : XYChainPath scopes st start a mid last)
      (hpeer : IsPeer scopes last next)
      (hn : Bivalue scopes st next mid new) :
      XYChainPath scopes st start a new next

/-- Dans un chemin XY-chain, l'exclusion de la première valeur force la dernière. -/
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

/-- **Chaîne XY** : si une case voit les deux extrémités d'un chemin bi-valeur dont
    chacune porte `z` parmi ses deux valeurs, elle ne peut pas porter `z`. -/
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

/-- xy_chain justifié : l'élimination est fondée sur le plateau de candidats. -/
theorem xychain_elim_justified {scopes : Scopes ι} {st : State ι V} {z : V}
    {start finish t : ι} (hchain : XYChainPath scopes st start z z finish)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t finish) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) :=
  Justified.elim (fun σ hb =>
    xychain_elim hchain ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- **Chaîne bi-valeur** (`remote_pairs`) : une liste de cellules toutes bi-valeur pour
    `{a, b}`, deux à deux consécutives paires. L'index `c` est la tête de la liste ; le
    nombre de maillons vaut la longueur moins un. Le solveur Python exige au moins trois
    maillons et des cibles hors de la chaîne ; la soundness n'en exige qu'un seul et
    n'exclut pas les cibles sur la chaîne (l'argument de parité vaut toujours). -/
inductive RemoteChain (scopes : Scopes ι) (st : State ι V) (a b : V) : ι → List ι → Prop where
  | single {c : ι} (hc : Bivalue scopes st c a b) : RemoteChain scopes st a b c [c]
  | cons {d e : ι} {es' : List ι} (hd : Bivalue scopes st d a b)
      (hpeer : IsPeer scopes d e) (he : Bivalue scopes st e a b)
      (hrest : RemoteChain scopes st a b e (e :: es')) :
      RemoteChain scopes st a b d (d :: e :: es')

/-- La tête d'une chaîne bi-valeur est bi-valeur. -/
theorem remoteChain_head_bivalue {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} (h : RemoteChain scopes st a b c es) :
    Bivalue scopes st c a b := by
  cases h with
  | single hc => exact hc
  | cons hd => exact hd

/-- **Basculement par paire** : deux cases bi-valeur qui se voient portent des valeurs
    opposées de `{a, b}` dans toute solution compatible. La valeur de la seconde est
    candidate (cellule libre), donc `a` ou `b` ; ce n'est pas la même que la première
    (elles se voient, donc jamais la même valeur), donc c'est l'autre. -/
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

/-- **Extrémité d'une chaîne bi-valeur** : le nombre de maillons vaut la longueur moins
    un. Longueur impaire (maillons pairs) : les deux extrémités portent la même valeur de
    `{a, b}`. Longueur paire (maillons impairs) : les extrémités portent des valeurs
    opposées. `remote_pairs` vit sur le second cas. -/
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
      -- IH appliquée à la sous-chaîne depuis e, et bascule par paire tete/pied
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

/-- **remote_pairs** : une chaîne bi-valeur de longueur paire (nombre impair de maillons)
    a des extrémités de valeurs opposées. Une case qui voit les deux extrémités ne peut
    donc porter ni `a` ni `b` : si elle portait `a`, la tête (bi-valeur) porterait `b`,
    l'arrivée aussi `b` — mais la cible voit l'arrivée, contradiction ; idem pour `b`.
    Le solveur Python exige au moins trois maillons et des cibles hors de la chaîne ; la
    soundness n'en exige qu'un seul maillon. -/
theorem remotePairs_elim {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} {t : ι} (hchain : RemoteChain scopes st a b c es)
    (hne : es ≠ []) (hparity : es.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (es.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ a ∧ σ t ≠ b := by
  intro σ hσ
  obtain ⟨htn, s, hs, htm, hcm⟩ := ht0
  obtain ⟨htn', s', hs', htm', hlm⟩ := ht1
  -- tête bi-valeur : σ c est candidate, donc dans {a, b}
  obtain ⟨hfree, _, _, _, hconf⟩ := remoteChain_head_bivalue hchain
  have hcand : State.Candidate scopes st c (σ c) := State.candidate_of_compatible hσ hfree
  -- extrémité de chaîne (longueur paire : valeurs opposées)
  have hend := (remoteChain_end hchain hne σ hσ).2 hparity
  constructor
  · intro ht
    -- σ c ≠ a : sinon la cible les égalerait (cases paires)
    have hca : σ c ≠ a := fun hcv => htn (hσ.1 s hs htm hcm (ht.trans hcv.symm))
    -- donc σ c = b (candidates exactement a, b)
    have hcb : σ c = b := by
      rcases hconf (σ c) hcand with h | h
      · exact absurd h hca
      · exact h
    -- donc l'arrivée porte a
    have hla : σ (es.getLast hne) = a := hend.2 hcb
    -- mais la cible voit l'arrivée : σ (arrivée) ≠ a
    exact (fun hcv => htn' (hσ.1 s' hs' htm' hlm (ht.trans hcv.symm))) hla
  · intro ht
    have hcb : σ c ≠ b := fun hcv => htn (hσ.1 s hs htm hcm (ht.trans hcv.symm))
    have hca : σ c = a := by
      rcases hconf (σ c) hcand with h | h
      · exact h
      · exact absurd h hcb
    have hlb : σ (es.getLast hne) = b := hend.1 hca
    exact (fun hcv => htn' (hσ.1 s' hs' htm' hlm (ht.trans hcv.symm))) hlb

/-- remote_pairs justifié : l'élimination de `a` en `t` est fondée sur le plateau de
    candidats. -/
theorem remotePairs_elim_a_justified {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} {t : ι} (hchain : RemoteChain scopes st a b c es)
    (hne : es ≠ []) (hparity : es.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (es.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t a) :=
  Justified.elim (fun σ hb =>
    (remotePairs_elim hchain hne hparity ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).1)

/-- remote_pairs justifié : l'élimination de `b` en `t` est fondée sur le plateau de
    candidats. -/
theorem remotePairs_elim_b_justified {scopes : Scopes ι} {st : State ι V} {a b : V}
    {c : ι} {es : List ι} {t : ι} (hchain : RemoteChain scopes st a b c es)
    (hne : es ≠ []) (hparity : es.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (es.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t b) :=
  Justified.elim (fun σ hb =>
    (remotePairs_elim hchain hne hparity ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).2)

/-- **Chemin de liens forts** (`simple_coloring`) : une liste de cases reliées par des
    liens forts successifs pour la valeur `v` — le graphe fort que le solveur colore.
    L'index `c` est la tête ; le nombre de maillons vaut la longueur moins un. -/
inductive StrongLinkPath (scopes : Scopes ι) (st : State ι V) (v : V) : ι → List ι → Prop where
  | single {c : ι} : StrongLinkPath scopes st v c [c]
  | cons {a b : ι} {rest : List ι} (h : StrongLink scopes st v a b)
      (p : StrongLinkPath scopes st v b (b :: rest)) :
      StrongLinkPath scopes st v a (a :: b :: rest)

/-- **Alternance le long d'un chemin de liens forts** : chaque maillon inverse le statut
    de `v`. Longueur impaire (maillons pairs) : les deux extrémités ont le même statut
    vis-à-vis de `v`. Longueur paire (maillons impairs) : statuts opposés — exactement une
    des deux extrémités porte `v`. -/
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
      -- le lien a—b inverse le statut ; l'IH sur la sous-chaîne depuis b donne la suite
      have hlink : σ a = v ↔ σ b ≠ v := strongLink_exactly_one h σ hσ
      have hih := ih (List.cons_ne_nil b rest) σ hσ
      constructor
      · intro hpar
        -- longueur impaire : la sous-chaîne (b :: rest) est de longueur paire
        have hpar' : (b :: rest).length % 2 = 0 := by omega
        have hop := hih.2 hpar'  -- σ b = v ↔ σ L' ≠ v
        rw [hcong]
        simp only [ne_eq] at hop hlink ⊢
        tauto
      · intro hpar
        -- longueur paire : la sous-chaîne (b :: rest) est de longueur impaire
        have hpar' : (b :: rest).length % 2 = 1 := by omega
        have hsame := hih.1 hpar'  -- σ b = v ↔ σ L' = v
        rw [hcong]
        simp only [ne_eq] at hsame hlink ⊢
        tauto

/-- **Double visibilité** (`simple_coloring`) : une case `t` qui voit les deux extrémités
    d'un chemin de liens forts de longueur paire (maillons impairs) ne peut pas porter
    `v` : exactement une extrémité le porte (alternance), et `t` la voit. La version du
    solveur parle des deux couleurs d'une composante connexe ; la version chemin porte le
    même argument (une case hors composante qui voit une case de chaque couleur est reliée
    à elles par un chemin dont les extrémités sont de couleurs opposées). -/
theorem coloring_double_visibility {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} {t : ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ v := by
  intro σ hσ ht
  -- exactement une des deux extrémités porte v (longueur paire : statuts opposés)
  have hdich : σ c = v ∨ σ (cs.getLast hne) = v := by
    by_cases hc : σ c = v
    · exact Or.inl hc
    · right
      have haltern := (strongLinkPath_alternates p hne σ hσ).2 hparity
      -- haltern : σ c = v ↔ σ (arrivée) ≠ v
      by_contra h
      exact hc (haltern.mpr h)
      -- h : σ (arrivée) ≠ v force σ c = v, contredit hc
  obtain ⟨htn, s, hs, htm, hcm⟩ := ht0
  obtain ⟨htn', s', hs', htm', hlm⟩ := ht1
  have htc : σ c ≠ v := fun hcv => htn (hσ.1 s hs htm hcm (ht.trans hcv.symm))
  have htl : σ (cs.getLast hne) ≠ v :=
    fun hlv => htn' (hσ.1 s' hs' htm' hlm (ht.trans hlv.symm))
  rcases hdich with hcv | hlv
  · exact htc hcv
  · exact htl hlv

/-- **Conflit de couleur** (`simple_coloring`) : deux extrémités d'un chemin de liens
    forts de longueur impaire (maillons pairs) qui se voient ne peuvent pas porter `v` :
    l'alternance leur donne le même statut, et des cases paires ne partagent jamais la
    même valeur. Le solveur élimine `v` de tout le groupe de couleur ; la version chemin
    l'élimine aux deux extrémités du chemin en conflit (l'extension au groupe entier
    demanderait la connexité de la composante, non formalisée ici). -/
theorem coloring_conflict_elim {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 1)
    (hpeers : IsPeer scopes c (cs.getLast hne)) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ →
      σ c ≠ v ∧ σ (cs.getLast hne) ≠ v := by
  intro σ hσ
  have haltern := (strongLinkPath_alternates p hne σ hσ).1 hparity
  -- haltern : σ c = v ↔ σ (arrivée) = v (longueur impaire : même statut)
  obtain ⟨hpn, s, hs, hc_mem, hl_mem⟩ := hpeers
  constructor
  · intro hcv
    have hlv : σ (cs.getLast hne) = v := haltern.mp hcv
    exact hpn (hσ.1 s hs hc_mem hl_mem (hcv.trans hlv.symm))
  · intro hlv
    have hcv : σ c = v := haltern.mpr hlv
    exact hpn (hσ.1 s hs hc_mem hl_mem (hcv.trans hlv.symm))

/-- simple_coloring, double visibilité : l'élimination de `v` en `t` est fondée sur le
    plateau de candidats. -/
theorem coloring_double_visibility_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} {t : ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 0)
    (ht0 : IsPeer scopes t c) (ht1 : IsPeer scopes t (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t v) :=
  Justified.elim (fun σ hb =>
    coloring_double_visibility p hne hparity ht0 ht1 σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- simple_coloring, conflit : l'élimination de `v` en tête de chemin est fondée sur le
    plateau de candidats. -/
theorem coloring_conflict_elim_head_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 1)
    (hpeers : IsPeer scopes c (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c v) :=
  Justified.elim (fun σ hb =>
    (coloring_conflict_elim p hne hparity hpeers σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).1)

/-- simple_coloring, conflit : l'élimination de `v` en queue de chemin est fondée sur le
    plateau de candidats. -/
theorem coloring_conflict_elim_last_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    {c : ι} {cs : List ι} (p : StrongLinkPath scopes st v c cs) (hne : cs ≠ [])
    (hparity : cs.length % 2 = 1)
    (hpeers : IsPeer scopes c (cs.getLast hne)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim (cs.getLast hne) v) :=
  Justified.elim (fun σ hb =>
    (coloring_conflict_elim p hne hparity hpeers σ
      (compatible_candidateBoard_iff scopes st σ |>.mp hb)).2)

/-!
## Témoins et contre-exemples
-/

/-- Une solution compatible qui porte la valeur en la cible réfute l'élimination. -/
private theorem chains_not_justified_of_solution {scopes : Scopes ι} {st : State ι V}
    {σ : Solution ι V} {c : ι} {v : V} (hσ : State.Compatible scopes st σ)
    (hval : σ c = v) :
    ¬ Justified scopes (candidateBoard scopes st) (Effect.elim c v) := by
  intro h
  have hcompat := (compatible_candidateBoard_iff scopes st σ).mpr hσ
  cases h with
  | elim hf => exact hf σ hcompat hval

/-- Témoin x_chain — les trois portées : la maison pleine `{0, 1, 2}` et deux paires. -/
def xChainWScopes : Scopes (Fin 4) := {({0, 1, 2} : Finset (Fin 4)), {0, 3}, {1, 3}}

/-- Témoin x_chain — l'indice : la case `2` porte la valeur `1`. -/
def xChainWState : State (Fin 4) (Fin 3) := fun c => if c = 2 then some 1 else none

/-- Témoin x_chain — la solution : `0, 2, 1, 1`. -/
def xChainWSolution : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 2 else 1

/-- La solution du témoin x_chain respecte les portées et l'indice. -/
theorem xChainW_compatible :
    State.Compatible xChainWScopes xChainWState xChainWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- Le lien fort `0 — 1` sur la valeur `0` (maison pleine `{0, 1, 2}`). -/
theorem xChainW_link : StrongLink xChainWScopes xChainWState 0 0 1 := by
  refine ⟨{0, 1, 2}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({0, 1, 2} : Finset (Fin 4)) 0 (by decide)
      (hσ.1 ({0, 1, 2} : Finset (Fin 4)) (by decide))

/-- La chaîne `0 → 1` du témoin x_chain. -/
theorem xChainWChain : ChainS xChainWScopes xChainWState 0 0 [1] := ChainS.single xChainW_link

/-- Le témoin x_chain s'applique : la case `3` voit les deux extrémités de la chaîne, donc
    la valeur `0` est éliminée — et elle y reste candidate avant le pas. -/
theorem witness_x_chain_fires :
    (candidateBoard xChainWScopes xChainWState).cands 3 0 ∧
      Justified xChainWScopes (candidateBoard xChainWScopes xChainWState) (Effect.elim 3 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact xchain_elim_justified xChainWChain (by decide)
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-- Témoin skyscraper — les cinq portées : deux maisons pleine partageant une colonne
    (`{0, 1, 5}` et `{2, 3, 6}`), la paire de charnière `{1, 2}`, et les deux paires de
    visibilité `{0, 4}`, `{3, 4}`. -/
def skyWScopes : Scopes (Fin 7) :=
  {({0, 1, 5} : Finset (Fin 7)), {2, 3, 6}, {1, 2}, {0, 4}, {3, 4}}

/-- Témoin skyscraper — les indices : les cases `5` et `6` portent la valeur `1`. -/
def skyWState : State (Fin 7) (Fin 3) := fun c => if c = 5 ∨ c = 6 then some 1 else none

/-- Témoin skyscraper — la solution : `0, 2, 0, 2, 1, 1, 1`. -/
def skyWSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 ∨ c = 2 then 0 else if c = 1 ∨ c = 3 then 2 else 1

set_option maxRecDepth 2000 in
/-- La solution du témoin skyscraper respecte les portées et les indices. -/
theorem skyW_compatible : State.Compatible skyWScopes skyWState skyWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- Le lien fort `0 — 1` sur la valeur `0` (maison pleine `{0, 1, 5}`). -/
theorem skyW_link1 : StrongLink skyWScopes skyWState 0 0 1 := by
  refine ⟨{0, 1, 5}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({0, 1, 5} : Finset (Fin 7)) 0 (by decide)
      (hσ.1 ({0, 1, 5} : Finset (Fin 7)) (by decide))

/-- Le lien fort `2 — 3` sur la valeur `0` (maison pleine `{2, 3, 6}`). -/
theorem skyW_link2 : StrongLink skyWScopes skyWState 0 2 3 := by
  refine ⟨{2, 3, 6}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({2, 3, 6} : Finset (Fin 7)) 0 (by decide)
      (hσ.1 ({2, 3, 6} : Finset (Fin 7)) (by decide))

/-- La charnière : les cases `1` et `2` se voient (paire `{1, 2}`). -/
theorem skyW_hinge : IsPeer skyWScopes 1 2 := by simp only [IsPeer]; decide

/-- Le lien fort `1 — 2` sur la valeur `0` (paire de charnière). La présence n'est pas
    donnée par une maison pleine : elle suit des indices — les cases `5` et `6` portent
    toutes deux `1`, donc `0` figure dans `{0, 1, 5}`, donc dans `{1, 2}`. -/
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

/-- Le témoin skyscraper s'applique : la case `4` voit les deux toits (`0` et `3`), donc
    la valeur `0` est éliminée — et elle y reste candidate avant le pas. -/
theorem witness_skyscraper_fires :
    (candidateBoard skyWScopes skyWState).cands 4 0 ∧
      Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 4 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact skyscraper_elim_justified skyW_link1 skyW_hinge skyW_link2
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-- Le témoin two_string_kite s'applique sur le même plateau : même forme d'hypothèses
    (lien de ligne, paire de bloc, lien de colonne, cible voyant les deux pincers) —
    l'isomorphisme des deux règles est visible dans les énoncés. -/
theorem witness_two_string_kite_fires :
    (candidateBoard skyWScopes skyWState).cands 4 0 ∧
      Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 4 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    twostringkite_elim_justified skyW_link1 skyW_hinge skyW_link2
      (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)⟩

/-- Témoin remote_pairs — les cinq portées : le triangle `{0, 1}`, `{0, 3}`, `{1, 3}` des
    cases bi-valeur, et les deux paires `{0, 2}`, `{1, 2}` vues depuis la cible. -/
def xRemoteWScopes : Scopes (Fin 4) :=
  {({0, 1} : Finset (Fin 4)), {0, 3}, {1, 3}, {0, 2}, {1, 2}}

/-- Témoin remote_pairs — l'indice : la case `3` porte la valeur `2`. -/
def xRemoteWState : State (Fin 4) (Fin 3) := fun c => if c = 3 then some 2 else none

/-- Témoin remote_pairs — la solution : `0, 1, 2, 2`. -/
def xRemoteWSolution : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 1 else 2

/-- La solution du témoin remote_pairs respecte les portées et l'indice. -/
theorem xRemoteW_compatible :
    State.Compatible xRemoteWScopes xRemoteWState xRemoteWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- La case `0` est bi-valeur `{0, 1}` : l'indice `2` en la case `3` (qui la voit) exclut
    le troisième candidat. -/
theorem xRemoteW_biv0 : Bivalue xRemoteWScopes xRemoteWState 0 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- La case `1` est bi-valeur `{0, 1}`, par symétrie. -/
theorem xRemoteW_biv1 : Bivalue xRemoteWScopes xRemoteWState 1 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- La chaîne paire `0 → 1` du témoin remote_pairs. -/
theorem xRemoteWChain : RemoteChain xRemoteWScopes xRemoteWState 0 1 0 [0, 1] :=
  RemoteChain.cons xRemoteW_biv0 (by simp only [IsPeer]; decide) xRemoteW_biv1
    (RemoteChain.single xRemoteW_biv1)

/-- Le témoin remote_pairs s'applique : la case `2` voit les deux extrémités, donc les
    valeurs `0` et `1` sont éliminées — et elles y restent candidates avant le pas. -/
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

/-- Contre-exemple x_chain — les portées : une seule paire `{0, 1}`, pas une maison
    pleine. -/
def xChainCScopes : Scopes (Fin 3) := {({0, 1} : Finset (Fin 3))}

/-- Contre-exemple x_chain — les indices : aucun. -/
def xChainCState : State (Fin 3) (Fin 3) := fun _ => none

/-- Contre-exemple x_chain — la solution : `1, 2, 0`. La valeur `0` siège en la case `2`,
    qui reste candidate : sans maison pleine, aucun lien fort n'existe, donc aucune
    chaîne, et l'élimination n'est pas justifiée. -/
def xChainCSolution : Solution (Fin 3) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 then 2 else 0

/-- La solution du contre-exemple x_chain respecte la portée. -/
theorem xChainC_compatible :
    State.Compatible xChainCScopes xChainCState xChainCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- Contre-exemple x_chain : `0` reste candidate en la case `2`, mais son élimination
    n'est pas justifiée. -/
theorem witness_x_chain_not_justified :
    (candidateBoard xChainCScopes xChainCState).cands 2 0 ∧
      ¬ Justified xChainCScopes (candidateBoard xChainCScopes xChainCState) (Effect.elim 2 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution xChainC_compatible (by decide)⟩

/-- Contre-exemple skyscraper — les portées : le plateau témoin moins la paire de
    charnière `{1, 2}`. Les deux maisons pleines restent ; les bases `1` et `2` ne se
    voient plus. -/
def skyCScopes : Scopes (Fin 7) :=
  {({0, 1, 5} : Finset (Fin 7)), {2, 3, 6}, {0, 4}, {3, 4}}

/-- Contre-exemple skyscraper — les indices : comme le témoin. -/
def skyCState : State (Fin 7) (Fin 3) := fun c => if c = 5 ∨ c = 6 then some 1 else none

/-- Contre-exemple skyscraper — la solution : `2, 0, 0, 2, 0, 1, 1`. La valeur `0` siège
    en la case `4`, qui reste candidate : les deux liens forts existent, la cible voit les
    deux toits, mais les bases ne sont pas paires — la dichotomie tombe. -/
def skyCSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 1 ∨ c = 2 ∨ c = 4 then 0 else if c = 0 ∨ c = 3 then 2 else 1

set_option maxRecDepth 2000 in
/-- La solution du contre-exemple skyscraper respecte les portées et les indices. -/
theorem skyC_compatible : State.Compatible skyCScopes skyCState skyCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- Contre-exemple skyscraper : `0` reste candidate en la case `4`, mais son élimination
    n'est pas justifiée. -/
theorem witness_skyscraper_not_justified :
    (candidateBoard skyCScopes skyCState).cands 4 0 ∧
      ¬ Justified skyCScopes (candidateBoard skyCScopes skyCState) (Effect.elim 4 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution skyC_compatible (by decide)⟩

/-- Contre-exemple two_string_kite — les portées : le plateau témoin moins la portée
    `{2, 3, 6}`. Aucune portée ne contient `2` et `3` : le lien de colonne manque. -/
def skyKScopes : Scopes (Fin 6) :=
  {({0, 1, 5} : Finset (Fin 6)), {1, 2}, {0, 4}, {3, 4}}

/-- Contre-exemple two_string_kite — l'indice : la case `5` porte la valeur `1`. -/
def skyKState : State (Fin 6) (Fin 3) := fun c => if c = 5 then some 1 else none

/-- Contre-exemple two_string_kite — la solution : `2, 0, 1, 1, 0, 1`. La valeur `0`
    siège en la case `4`, qui reste candidate : le lien de ligne et la charnière existent,
    la cible voit les deux pincers, mais le lien de colonne manque. -/
def skyKSolution : Solution (Fin 6) (Fin 3) := fun c =>
  if c = 0 then 2 else if c = 1 ∨ c = 4 then 0 else 1

/-- La solution du contre-exemple two_string_kite respecte les portées et l'indice. -/
theorem skyK_compatible : State.Compatible skyKScopes skyKState skyKSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- Contre-exemple two_string_kite : `0` reste candidate en la case `4`, mais son
    élimination n'est pas justifiée. -/
theorem witness_two_string_kite_not_justified :
    (candidateBoard skyKScopes skyKState).cands 4 0 ∧
      ¬ Justified skyKScopes (candidateBoard skyKScopes skyKState) (Effect.elim 4 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution skyK_compatible (by decide)⟩

/-- Contre-exemple remote_pairs — les portées : la paire `{0, 1}` (case bi-valeur) et la
    paire `{0, 2}` (vue depuis la cible). -/
def xRemoteCScopes : Scopes (Fin 3) := {({0, 1} : Finset (Fin 3)), {0, 2}}

/-- Contre-exemple remote_pairs — l'indice : la case `1` porte la valeur `2`. -/
def xRemoteCState : State (Fin 3) (Fin 3) := fun c => if c = 1 then some 2 else none

/-- Contre-exemple remote_pairs — la solution : `0, 2, 1`. La valeur `1` siège en la case
    `2`, qui reste candidate. -/
def xRemoteCSolution : Solution (Fin 3) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 2 else 1

/-- La solution du contre-exemple remote_pairs respecte les portées et l'indice. -/
theorem xRemoteC_compatible :
    State.Compatible xRemoteCScopes xRemoteCState xRemoteCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- La case `0` est bi-valeur `{0, 1}` pour le contre-exemple remote_pairs. -/
theorem xRemoteC_biv0 : Bivalue xRemoteCScopes xRemoteCState 0 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- Contre-exemple remote_pairs : une seule case bi-valeur donne une chaîne de longueur
    impaire (`[0]`, une case) ; l'hypothèse de parité échoue. La chaîne existe, la cible
    voit son seul extrémité, la valeur `1` reste candidate en la case `2` — et une
    solution compatible la porte : l'élimination n'est pas justifiée. -/
theorem witness_remote_pairs_not_justified :
    RemoteChain xRemoteCScopes xRemoteCState 0 1 0 [0] ∧
      (candidateBoard xRemoteCScopes xRemoteCState).cands 2 1 ∧
      ¬ Justified xRemoteCScopes (candidateBoard xRemoteCScopes xRemoteCState) (Effect.elim 2 1) :=
  ⟨RemoteChain.single xRemoteC_biv0,
    Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution xRemoteC_compatible (by decide)⟩

/-- Le chemin de liens forts `0 → 1 → 2` du plateau témoin : les liens sont la maison
    pleine `{0, 1, 5}` et la charnière `{1, 2}`. Longueur impaire, et ses extrémités `0`
    et `2` ne sont pas paires (aucune portée ne les contient toutes les deux). -/
theorem skyWPath : StrongLinkPath skyWScopes skyWState 0 0 [0, 1, 2] :=
  StrongLinkPath.cons skyW_link1
    (StrongLinkPath.cons skyW_hinge_link (StrongLinkPath.single))

/-- Contre-exemple simple_coloring : le chemin `0 → 1 → 2` existe sur le plateau témoin,
    et `0` reste candidate en chacune de ses extrémités — mais les extrémités ne sont pas
    paires, l'hypothèse de conflit échoue, et une solution compatible (celle du témoin)
    porte `0` aux deux : aucune des deux éliminations n'est justifiée. -/
theorem witness_coloring_not_justified :
    (candidateBoard skyWScopes skyWState).cands 0 0 ∧
      (candidateBoard skyWScopes skyWState).cands 2 0 ∧
      ¬ Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 0 0) ∧
      ¬ Justified skyWScopes (candidateBoard skyWScopes skyWState) (Effect.elim 2 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution skyW_compatible (by decide),
    chains_not_justified_of_solution skyW_compatible (by decide)⟩

/-- Témoin simple_coloring — les portées : la maison pleine `{0, 1, 2}` porte le lien fort
    sur la valeur `0`, et les paires `{0, 3}`, `{1, 3}` font de la case `3` une cible qui
    voit les deux extrémités du chemin. -/
def colWScopes : Scopes (Fin 4) := {({0, 1, 2} : Finset (Fin 4)), {0, 3}, {1, 3}}

/-- Témoin simple_coloring — l'indice : la case `2` porte la valeur `2`, seule case fixée ;
    elle n'est pas candidate pour `0`, donc seules `0` et `1` le sont dans la maison. -/
def colWState : State (Fin 4) (Fin 3) := fun c => if c = 2 then some 2 else none

/-- Témoin simple_coloring — la solution : `0, 1, 2, 2`. -/
def colWSolution : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 1 else 2

/-- La solution du témoin simple_coloring respecte les portées et l'indice. -/
theorem colW_compatible :
    State.Compatible colWScopes colWState colWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- Le lien fort `0 — 1` sur la valeur `0` (maison pleine `{0, 1, 2}`). -/
theorem colW_link : StrongLink colWScopes colWState 0 0 1 := by
  refine ⟨{0, 1, 2}, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [State.Candidate, IsPeer]; decide
  · intro σ hσ
    exact full_house_present σ ({0, 1, 2} : Finset (Fin 4)) 0 (by decide)
      (hσ.1 ({0, 1, 2} : Finset (Fin 4)) (by decide))

/-- Le chemin de liens forts `0 → 1` du témoin simple_coloring : un seul maillon, donc une
    longueur paire — les deux couleurs d'une composante connexe. -/
theorem colWPath : StrongLinkPath colWScopes colWState 0 0 [0, 1] :=
  StrongLinkPath.cons colW_link (StrongLinkPath.single)

/-- Le témoin simple_coloring s'applique : la case `3` voit les deux extrémités du chemin
    `0 → 1` (longueur paire, statuts opposés), donc la valeur `0` est éliminée en `3` — et
    elle y reste candidate avant le pas. -/
theorem witness_coloring_fires :
    (candidateBoard colWScopes colWState).cands 3 0 ∧
      Justified colWScopes (candidateBoard colWScopes colWState) (Effect.elim 3 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact coloring_double_visibility_justified colWPath (by decide) (by decide)
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-! ## Témoin XY-chain -/

/-- Portées du témoin : trois cellules bi-valeur en chaîne, les deux extrémités
    visibles depuis la cible `3`, plus un indice par cellule pour exclure le troisième
    candidat. -/
def xyChainWScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 4}, {1, 5}, {2, 6}, {0, 3}, {2, 3}}

/-- Les cellules `4`, `5`, `6` fixent respectivement `2`, `0`, `1`. -/
def xyChainWState : State (Fin 7) (Fin 3) := fun c =>
  if c = 4 then some 2 else if c = 5 then some 0 else if c = 6 then some 1 else none

/-- Une solution compatible du témoin XY-chain. -/
def xyChainWSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 then 1 else if c = 2 then 2 else
    if c = 3 then 1 else if c = 4 then 2 else if c = 5 then 0 else 1

set_option maxRecDepth 2000 in
/-- La solution du témoin XY-chain respecte les portées et les indices. -/
theorem xyChainW_compatible :
    State.Compatible xyChainWScopes xyChainWState xyChainWSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- Les cellules du témoin portent les paires `{0, 1}`, `{1, 2}`, `{2, 0}`. -/
theorem xyChainW_biv0 : Bivalue xyChainWScopes xyChainWState 0 0 1 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

theorem xyChainW_biv1 : Bivalue xyChainWScopes xyChainWState 1 1 2 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

theorem xyChainW_biv2 : Bivalue xyChainWScopes xyChainWState 2 2 0 := by
  simp only [Bivalue, State.Candidate, IsPeer]; decide

/-- Le chemin XY-chain `0 → 1 → 2`, avec `0` aux deux extrémités. -/
theorem xyChainWPath : XYChainPath xyChainWScopes xyChainWState 0 0 0 2 :=
  XYChainPath.extend
    (XYChainPath.extend (XYChainPath.single xyChainW_biv0)
      (by simp only [IsPeer]; decide) xyChainW_biv1)
    (by simp only [IsPeer]; decide) xyChainW_biv2

/-- Le témoin XY-chain élimine `0` en `3`, où cette valeur reste candidate. -/
theorem witness_xy_chain_fires :
    (candidateBoard xyChainWScopes xyChainWState).cands 3 0 ∧
      Justified xyChainWScopes (candidateBoard xyChainWScopes xyChainWState)
        (Effect.elim 3 0) := by
  refine ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide), ?_⟩
  exact xychain_elim_justified xyChainWPath
    (by simp only [IsPeer]; decide) (by simp only [IsPeer]; decide)

/-- Sans visibilité de la cible depuis la seconde extrémité, l'élimination échoue. -/
def xyChainCScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 4}, {1, 5}, {2, 6}, {0, 3}}

def xyChainCState : State (Fin 7) (Fin 3) := xyChainWState

/-- La solution porte `0` en la cible `3` lorsque celle-ci ne voit pas la seconde
    extrémité `2`. -/
def xyChainCSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 then 2 else if c = 2 then 0 else
    if c = 3 then 0 else if c = 4 then 2 else if c = 5 then 0 else 1

set_option maxRecDepth 2000 in
theorem xyChainC_compatible :
    State.Compatible xyChainCScopes xyChainCState xyChainCSolution := by
  simp only [State.Compatible, IsSolution, AgreesWith, AllDistinctOn]; decide

/-- La cible reste candidate mais l'élimination n'est pas justifiée sans voir les deux
    extrémités. -/
theorem witness_xy_chain_not_justified :
    (candidateBoard xyChainCScopes xyChainCState).cands 3 0 ∧
      ¬ Justified xyChainCScopes (candidateBoard xyChainCScopes xyChainCState)
        (Effect.elim 3 0) :=
  ⟨Or.inr (by simp only [State.Candidate, IsPeer]; decide),
    chains_not_justified_of_solution xyChainC_compatible (by decide)⟩

end Sudoku