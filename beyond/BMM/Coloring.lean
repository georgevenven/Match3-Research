import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Greedy 3-Coloring of Functional Digraphs with a Precolored Target

Given a finite vertex set `V`, a partial functional digraph `next : α → Option α`
with no self-loops on `V`, and a designated optional target `u : Option α`, we
precolor `u` with color `1`, and every sink (`next x = none`) and predecessor of `u`
(`next x = u`) other than `u` with color `0`.

Every nonempty uncolored subset `S ⊆ V \ P` of size `r` has degree sum at most
`2 r + 1` in `S ∪ P` (and at most `2` when `r = 1` by looplessness), so `S` always
contains a vertex of degree at most `2`. Removing it and inducting yields a proper
3-coloring of `V` extending the precoloring.
-/

namespace Simultaneous
open Finset
open scoped BigOperators

section FuncColor

variable {α : Type*} [DecidableEq α]

/-- The precolored color-1 vertices: at most the single vertex `u`. -/
def preColor1 (V : Finset α) (u : Option α) : Finset α :=
  V.filter (fun x => some x = u)

/-- The precolored color-0 vertices: sinks and predecessors of `u`, excluding `u`. -/
def preColor0 (V : Finset α) (next : α → Option α) (u : Option α) : Finset α :=
  V.filter (fun x => some x ≠ u ∧ (next x = none ∨ next x = u))

/-- All precolored vertices in `V`. -/
def preColored (V : Finset α) (next : α → Option α) (u : Option α) : Finset α :=
  preColor0 V next u ∪ preColor1 V u

/-- The base precoloring: `1` at `u`, `0` elsewhere. -/
def baseColor (u : Option α) (x : α) : Fin 3 :=
  if some x = u then 1 else 0

/-- Underlying undirected neighbors of `x` inside `A`. -/
def funcNbrs (next : α → Option α) (A : Finset α) (x : α) : Finset α :=
  A.filter (fun y => next x = some y ∨ next y = some x)

lemma mem_preColored_iff {V : Finset α} {next : α → Option α} {u : Option α} {x : α} :
    x ∈ preColored V next u ↔ x ∈ V ∧ (some x = u ∨ next x = none ∨ next x = u) := by
  simp only [preColored, preColor0, preColor1, mem_union, mem_filter]
  by_cases hx : some x = u <;> tauto

lemma preColored_subset (V : Finset α) (next : α → Option α) (u : Option α) :
    preColored V next u ⊆ V := by
  intro x hx
  exact (mem_preColored_iff.mp hx).1

lemma card_preColor1_le_one (V : Finset α) (u : Option α) :
    (preColor1 V u).card ≤ 1 := by
  cases u with
  | none =>
    simp [preColor1]
  | some u₀ =>
    have hsub : preColor1 V (some u₀) ⊆ {u₀} := by
      intro x hx
      simp only [preColor1, mem_filter, Option.some.injEq] at hx
      simp [hx.2]
    exact (card_le_card hsub).trans (by simp)

lemma card_filter_eq_some_le_one (A : Finset α) (o : Option α) :
    (A.filter (fun y => o = some y)).card ≤ 1 := by
  cases o with
  | none =>
    simp
  | some v =>
    have hsub : A.filter (fun y => some v = some y) ⊆ {v} := by
      intro y hy
      simp only [mem_filter, Option.some.injEq] at hy
      simp [hy.2]
    exact (card_le_card hsub).trans (by simp)

/-- The base precoloring is proper on `preColored V next u`. -/
lemma baseColor_proper {V : Finset α} {next : α → Option α} {u : Option α}
    (hloopless : ∀ x ∈ V, next x ≠ some x)
    {x y : α} (hx : x ∈ preColored V next u) (hy : y ∈ preColored V next u)
    (hxy : next x = some y) :
    baseColor u x ≠ baseColor u y := by
  by_cases hxu : some x = u
  · have hyu : some y ≠ u := by
      intro heq
      have hxy_eq : x = y := Option.some.inj (hxu.trans heq.symm)
      subst hxy_eq
      exact hloopless x (preColored_subset V next u hx) hxy
    simp [baseColor, hxu, hyu]
  · have hx' := (mem_preColored_iff.mp hx).2
    rcases hx' with h | h | h
    · exact absurd h hxu
    · rw [h] at hxy
      cases hxy
    · have hyu : some y = u := hxy.symm.trans h
      simp [baseColor, hxu, hyu]

/-- Decompose the neighbor count of `x` in `S ∪ P` into outgoing, in-from-`S`, and in-from-`P`. -/
lemma card_funcNbrs_union_le (next : α → Option α) (S P : Finset α) (x : α) :
    (funcNbrs next (S ∪ P) x).card ≤
      ((S ∪ P).filter (fun y => next x = some y)).card +
      (S.filter (fun y => next y = some x)).card +
      (P.filter (fun y => next y = some x)).card := by
  have hsub :
      funcNbrs next (S ∪ P) x ⊆
        ((S ∪ P).filter (fun y => next x = some y)) ∪
        ((S.filter (fun y => next y = some x)) ∪
         (P.filter (fun y => next y = some x))) := by
    intro y hy
    simp only [funcNbrs, mem_filter, mem_union] at hy ⊢
    rcases hy with ⟨hySP, hout | hin⟩
    · exact Or.inl ⟨hySP, hout⟩
    · rcases hySP with hyS | hyP
      · exact Or.inr (Or.inl ⟨hyS, hin⟩)
      · exact Or.inr (Or.inr ⟨hyP, hin⟩)
  calc (funcNbrs next (S ∪ P) x).card
      ≤ (((S ∪ P).filter (fun y => next x = some y)) ∪
          ((S.filter (fun y => next y = some x)) ∪
           (P.filter (fun y => next y = some x)))).card := card_le_card hsub
    _ ≤ ((S ∪ P).filter (fun y => next x = some y)).card +
          ((S.filter (fun y => next y = some x)) ∪
           (P.filter (fun y => next y = some x))).card := card_union_le _ _
    _ ≤ ((S ∪ P).filter (fun y => next x = some y)).card +
          ((S.filter (fun y => next y = some x)).card +
           (P.filter (fun y => next y = some x)).card) :=
        Nat.add_le_add_left (card_union_le _ _) _
    _ = _ := by omega

/-- Double counting: total internal in-degree in `S` is at most `|S|`. -/
lemma sum_in_deg_self_le (next : α → Option α) (S : Finset α) :
    ∑ x ∈ S, (S.filter (fun y => next y = some x)).card ≤ S.card := by
  have hrew :
      (∑ x ∈ S, (S.filter (fun y => next y = some x)).card) =
        ∑ y ∈ S, (S.filter (fun x => next y = some x)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [hrew]
  calc ∑ y ∈ S, (S.filter (fun x => next y = some x)).card
      ≤ ∑ _y ∈ S, 1 := sum_le_sum (fun y _ => card_filter_eq_some_le_one S (next y))
    _ = S.card := by simp

/-- Total incoming edges from `preColored V next u` into any uncolored `S ⊆ V \ P` is at most `1`. -/
lemma sum_in_deg_preColored_le {V : Finset α} {next : α → Option α} {u : Option α}
    {S : Finset α} (hS : S ⊆ V \ preColored V next u) :
    ∑ x ∈ S, ((preColored V next u).filter (fun p => next p = some x)).card ≤ 1 := by
  have hrew :
      (∑ x ∈ S, ((preColored V next u).filter (fun p => next p = some x)).card) =
        ∑ p ∈ preColored V next u, (S.filter (fun x => next p = some x)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [hrew]
  have hterm : ∀ p ∈ preColored V next u,
      (S.filter (fun x => next p = some x)).card ≤ if p ∈ preColor1 V u then 1 else 0 := by
    intro p hp
    by_cases hp1 : p ∈ preColor1 V u
    · rw [if_pos hp1]
      exact card_filter_eq_some_le_one S (next p)
    · rw [if_neg hp1]
      have hpu : some p ≠ u := by
        intro h
        exact hp1 (mem_filter.mpr ⟨preColored_subset V next u hp, h⟩)
      have hp_next : next p = none ∨ next p = u := by
        rcases (mem_preColored_iff.mp hp).2 with h | h | h
        · exact absurd h hpu
        · exact Or.inl h
        · exact Or.inr h
      have hempty : S.filter (fun x => next p = some x) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hxS hpx
        have hxV : x ∈ V := (mem_sdiff.mp (hS hxS)).1
        have hxnotP : x ∉ preColored V next u := (mem_sdiff.mp (hS hxS)).2
        rcases hp_next with hnone | hu
        · rw [hnone] at hpx; cases hpx
        · have hxu : some x = u := hpx.symm.trans hu
          exact hxnotP (mem_preColored_iff.mpr ⟨hxV, Or.inl hxu⟩)
      simp [hempty]
  calc ∑ p ∈ preColored V next u, (S.filter (fun x => next p = some x)).card
      ≤ ∑ p ∈ preColored V next u, (if p ∈ preColor1 V u then 1 else 0) :=
        sum_le_sum hterm
    _ = ((preColored V next u).filter (fun p => p ∈ preColor1 V u)).card := by
        rw [card_filter]
    _ ≤ (preColor1 V u).card :=
        card_le_card (fun p hp => (mem_filter.mp hp).2)
    _ ≤ 1 := card_preColor1_le_one V u

/-- Every nonempty uncolored subset `S ⊆ V \ P` contains a vertex of degree `≤ 2` in `S ∪ P`. -/
lemma exists_low_degree {V : Finset α} {next : α → Option α} {u : Option α}
    (hloopless : ∀ x ∈ V, next x ≠ some x)
    {S : Finset α} (hS : S ⊆ V \ preColored V next u) (hne : S.Nonempty) :
    ∃ x ∈ S, (funcNbrs next (S ∪ preColored V next u) x).card ≤ 2 := by
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
    refine ⟨x, mem_singleton_self x, ?_⟩
    have hxV : x ∈ V := (mem_sdiff.mp (hS (mem_singleton_self x))).1
    have hsplit := card_funcNbrs_union_le next {x} (preColored V next u) x
    have hout : (({x} ∪ preColored V next u).filter (fun y => next x = some y)).card ≤ 1 :=
      card_filter_eq_some_le_one _ _
    have hself : (({x} : Finset α).filter (fun y => next y = some x)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y hy
      rw [mem_singleton.mp hy]
      exact hloopless x hxV
    have hpre : ((preColored V next u).filter (fun p => next p = some x)).card ≤ 1 := by
      simpa using sum_in_deg_preColored_le hS
    omega
  · have hge2 : 2 ≤ S.card := by
      have hpos : 0 < S.card := hne.card_pos
      omega
    have hsum :
        ∑ x ∈ S, (funcNbrs next (S ∪ preColored V next u) x).card ≤ 2 * S.card + 1 := by
      have h1' :
          ∑ x ∈ S, (funcNbrs next (S ∪ preColored V next u) x).card ≤
            (∑ x ∈ S, ((S ∪ preColored V next u).filter (fun y => next x = some y)).card) +
            (∑ x ∈ S, (S.filter (fun y => next y = some x)).card) +
            (∑ x ∈ S, ((preColored V next u).filter (fun y => next y = some x)).card) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_le_sum (fun x _ => card_funcNbrs_union_le next S (preColored V next u) x)
      have hout :
          ∑ x ∈ S, ((S ∪ preColored V next u).filter (fun y => next x = some y)).card ≤ S.card := by
        calc ∑ x ∈ S, ((S ∪ preColored V next u).filter (fun y => next x = some y)).card
            ≤ ∑ _x ∈ S, 1 := sum_le_sum (fun x _ => card_filter_eq_some_le_one _ _)
          _ = S.card := by simp
      have hin := sum_in_deg_self_le next S
      have hpre := sum_in_deg_preColored_le hS
      omega
    by_contra! hgt
    have hlow : 3 * S.card ≤ ∑ x ∈ S, (funcNbrs next (S ∪ preColored V next u) x).card := by
      calc 3 * S.card
          = ∑ _x ∈ S, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ S, (funcNbrs next (S ∪ preColored V next u) x).card :=
          sum_le_sum (fun x hx => hgt x hx)
    omega

/-- Greedy inductive extension of `baseColor` from `preColored V next u` to `S ∪ preColored V next u`. -/
lemma extend_func_coloring {V : Finset α} {next : α → Option α} {u : Option α}
    (hloopless : ∀ x ∈ V, next x ≠ some x) :
    ∀ n (S : Finset α), S.card = n → S ⊆ V \ preColored V next u →
      ∃ χ : α → Fin 3,
        (∀ x ∈ preColored V next u, χ x = baseColor u x) ∧
        (∀ x ∈ S ∪ preColored V next u, ∀ y ∈ S ∪ preColored V next u,
          next x = some y → χ x ≠ χ y) := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := card_eq_zero.mp hcard
    subst hS
    refine ⟨baseColor u, fun _ _ => rfl, ?_⟩
    intro x hx y hy hxy
    simp only [empty_union] at hx hy
    exact baseColor_proper hloopless hx hy hxy
  | succ n ih =>
    intro S hcard hS
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hxS, hdeg⟩ := exists_low_degree hloopless hS hne
    have hS'sub : S.erase x ⊆ V \ preColored V next u := (erase_subset x S).trans hS
    have hS'card : (S.erase x).card = n := by
      rw [card_erase_of_mem hxS, hcard]; omega
    obtain ⟨χ', hχ'base, hχ'prop⟩ := ih (S.erase x) hS'card hS'sub
    have hlt : ((funcNbrs next (S ∪ preColored V next u) x).image χ').card <
        (univ : Finset (Fin 3)).card := by
      have himg : ((funcNbrs next (S ∪ preColored V next u) x).image χ').card ≤ 2 :=
        card_image_le.trans hdeg
      have huniv : (univ : Finset (Fin 3)).card = 3 := by decide
      omega
    obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
    let χ : α → Fin 3 := fun z => if z = x then k else χ' z
    have hxnotP : x ∉ preColored V next u := (mem_sdiff.mp (hS hxS)).2
    have hxV : x ∈ V := (mem_sdiff.mp (hS hxS)).1
    refine ⟨χ, ?_, ?_⟩
    · intro p hp
      have hpx : p ≠ x := fun h => hxnotP (h ▸ hp)
      simp only [χ, if_neg hpx]
      exact hχ'base p hp
    · intro a ha b hb hab
      have hne_ab : a ≠ b := by
        rintro rfl
        have haV : a ∈ V := by
          rcases mem_union.mp ha with haS | haP
          · exact (mem_sdiff.mp (hS haS)).1
          · exact preColored_subset V next u haP
        exact hloopless a haV hab
      by_cases hax : a = x
      · subst hax
        have hbx : b ≠ a := hne_ab.symm
        simp only [χ, if_pos rfl, if_neg hbx]
        intro hkeq
        apply hk
        refine mem_image.mpr ⟨b, ?_, hkeq.symm⟩
        exact mem_filter.mpr ⟨hb, Or.inl hab⟩
      · by_cases hbx : b = x
        · subst hbx
          simp only [χ, if_neg hax, if_pos rfl]
          intro hkeq
          apply hk
          refine mem_image.mpr ⟨a, ?_, hkeq⟩
          exact mem_filter.mpr ⟨ha, Or.inr hab⟩
        · simp only [χ, if_neg hax, if_neg hbx]
          have ha' : a ∈ S.erase x ∪ preColored V next u := by
            rcases mem_union.mp ha with haS | haP
            · exact mem_union_left _ (mem_erase.mpr ⟨hax, haS⟩)
            · exact mem_union_right _ haP
          have hb' : b ∈ S.erase x ∪ preColored V next u := by
            rcases mem_union.mp hb with hbS | hbP
            · exact mem_union_left _ (mem_erase.mpr ⟨hbx, hbS⟩)
            · exact mem_union_right _ hbP
          exact hχ'prop a ha' b hb' hab

/-- Main 3-coloring theorem for a loopless partial functional digraph on `V` with target `u`. -/
theorem exists_func_three_coloring (V : Finset α) (next : α → Option α) (u : Option α)
    (hloopless : ∀ x ∈ V, next x ≠ some x) :
    ∃ χ : α → Fin 3,
      (∀ x ∈ V, some x = u → χ x = 1) ∧
      (∀ x ∈ V, some x ≠ u → (next x = none ∨ next x = u) → χ x = 0) ∧
      (∀ x ∈ V, ∀ y ∈ V, next x = some y → χ x ≠ χ y) := by
  let S := V \ preColored V next u
  obtain ⟨χ, hbase, hprop⟩ := extend_func_coloring hloopless S.card S rfl Subset.rfl
  have hunion : S ∪ preColored V next u = V := sdiff_union_of_subset (preColored_subset V next u)
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro x hxV hxu
    have hxP : x ∈ preColored V next u := mem_preColored_iff.mpr ⟨hxV, Or.inl hxu⟩
    rw [hbase x hxP]
    simp [baseColor, hxu]
  · intro x hxV hxu hnext
    have hxP : x ∈ preColored V next u := mem_preColored_iff.mpr ⟨hxV, Or.inr hnext⟩
    rw [hbase x hxP]
    simp [baseColor, hxu]
  · intro x hxV y hyV hxy
    rw [← hunion] at hxV hyV
    exact hprop x hxV y hyV hxy

/-- Convenient corollary extracting the exact three properties used in the sharp `3 d` bound. -/
theorem exists_sharp_coloring (V : Finset α) (next : α → Option α) (u : Option α)
    (hloopless : ∀ x ∈ V, next x ≠ some x) :
    ∃ χ : α → Fin 3,
      (∀ x ∈ V, ∀ y ∈ V, next x = some y → χ x ≠ χ y) ∧
      (∀ x ∈ V, some x = u → χ x ≠ 2) ∧
      (∀ x ∈ V, χ x = 2 → next x ≠ none ∧ next x ≠ u) := by
  obtain ⟨χ, h1, h0, hprop⟩ := exists_func_three_coloring V next u hloopless
  refine ⟨χ, hprop, ?_, ?_⟩
  · intro x hxV hxu
    rw [h1 x hxV hxu]
    decide
  · intro x hxV hx2
    constructor
    · intro hnone
      by_cases hxu : some x = u
      · rw [h1 x hxV hxu] at hx2; exact absurd hx2 (by decide)
      · rw [h0 x hxV hxu (Or.inl hnone)] at hx2; exact absurd hx2 (by decide)
    · intro hnextu
      by_cases hxu : some x = u
      · rw [h1 x hxV hxu] at hx2; exact absurd hx2 (by decide)
      · rw [h0 x hxV hxu (Or.inr hnextu)] at hx2; exact absurd hx2 (by decide)

end FuncColor

#print axioms exists_func_three_coloring
#print axioms exists_sharp_coloring

end Simultaneous
