import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Distinct labels near the density threshold

For an orbit identifier `f` attached to each eligible position, a duplicate
identifier is a witness. A candidate set of occupied orbits has size equal
to the number of positions. Hash all occurrences additively into any finite
abelian group. This file counts false negative tapes without field assumptions.
-/

namespace Orbit

open Finset

section Match

variable {I A : Type*} [AddCommGroup A] [DecidableEq A]

/-- Names of the orbits of the complement involution. -/
def orbit (z x : A) : Finset A := {x, z - x}

theorem orbit_eq_iff (z x y : A) : orbit z x = orbit z y ↔ x = y ∨ x + y = z := by
  constructor
  · intro h
    have hx : x ∈ orbit z x := by simp [orbit]
    rw [h] at hx
    simpa [orbit, eq_sub_iff_add_eq] using hx
  · rintro (rfl | h)
    · rfl
    · rw [← h]
      ext a
      simp [orbit, add_comm x y, or_comm]

theorem distinct_iff_no_match (z : A) (x : I → A) (hx : Function.Injective x) :
    Function.Injective (fun i => orbit z (x i)) ↔
      ¬ ∃ i j, i ≠ j ∧ x i + x j = z := by
  constructor
  · rintro h ⟨i, j, hne, heq⟩
    exact hne (h ((orbit_eq_iff z (x i) (x j)).mpr (.inr heq)))
  · intro h i j heq
    rcases (orbit_eq_iff z (x i) (x j)).mp heq with hij | hij
    · exact hx hij
    · by_contra hne
      exact h ⟨i, j, hne, hij⟩

variable [Fintype A]

/-- The finite alphabet of orbit names. -/
def names (z : A) : Finset (Finset A) := univ.image (orbit z)

def idOf (z x : A) : ↥(names z) := ⟨orbit z x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩

theorem idOf_injective_iff (z : A) (x : I → A) (hx : Function.Injective x) :
    Function.Injective (fun i => idOf z (x i)) ↔
      ¬ ∃ i j, i ≠ j ∧ x i + x j = z := by
  rw [← distinct_iff_no_match z x hx]
  exact ⟨fun h _ _ h' => h (Subtype.ext h'), fun h _ _ h' => h (congrArg Subtype.val h')⟩

theorem fiber (z x : A) :
    univ.filter (fun y => orbit z y = orbit z x) = orbit z x := by
  ext y
  rw [mem_filter, orbit_eq_iff]
  simp [orbit, eq_sub_iff_add_eq]

theorem orbit_count (z : A) :
    2 * (names z).card = Fintype.card A + (univ.filter (fun x : A => x + x = z)).card := by
  let wt (x : A) := 1 + (if x + x = z then 1 else 0 : ℕ)
  have two : ∀ o ∈ names z, (∑ x ∈ univ.filter (fun y => orbit z y = o), wt x) = 2 := by
    intro o ho
    obtain ⟨x, _, rfl⟩ := mem_image.mp ho
    rw [fiber]
    by_cases hx : x + x = z
    · have hc : z - x = x := (eq_sub_iff_add_eq.mpr hx).symm
      simp [orbit, hc, wt, hx]
    · have hc : x ≠ z - x := fun h => hx (eq_sub_iff_add_eq.mp h)
      have hy : z - x + (z - x) ≠ z := by
        intro he
        have he' : (z-x) + x = z := sub_add_cancel z x
        exact hc (add_left_cancel (he'.trans he.symm))
      have hn : x ∉ ({z-x} : Finset A) := by simpa using hc
      unfold orbit
      rw [sum_insert hn, sum_singleton]
      simp [wt, hx, hy]
  have hall : ∀ x ∈ (univ : Finset A), orbit z x ∈ names z :=
    fun x hx => mem_image.mpr ⟨x, hx, rfl⟩
  calc
    2 * (names z).card = ∑ _o ∈ names z, (2 : ℕ) := by simp [Nat.mul_comm]
    _ = ∑ o ∈ names z, ∑ x ∈ univ.filter (fun y => orbit z y = o), wt x :=
      sum_congr rfl (fun o ho => (two o ho).symm)
    _ = ∑ x, wt x := sum_fiberwise_of_maps_to hall wt
    _ = _ := by simp [wt, sum_add_distrib]

end Match

section Sketch

variable {I O G : Type*} [Fintype I] [Fintype O] [DecidableEq O]
  [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Tapes giving the same fingerprint as one proposed occupied subset. -/
def sameSum (f : I → O) (s : Finset O) : Finset (O → G) :=
  univ.filter (fun h => (∑ i, h (f i)) = ∑ o ∈ s, h o)

/-- Tapes on which the protocol reports that all orbit identifiers differ. -/
def reportDistinct (f : I → O) : Finset (O → G) :=
  (univ.powersetCard (Fintype.card I)).biUnion (sameSum (G := G) f)

theorem honest (f : I → O) (hf : Function.Injective f) (h : O → G) :
    h ∈ reportDistinct f := by
  apply mem_biUnion.mpr
  refine ⟨univ.image f, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ]
  · exact mem_filter.mpr ⟨mem_univ _, (sum_image hf.injOn).symm⟩

omit [Fintype O] in
theorem missing (f : I → O) (hf : ¬ Function.Injective f)
    {s : Finset O} (hs : s.card = Fintype.card I) :
    ∃ c ∈ s, ∀ i, f i ≠ c := by
  classical
  by_contra! h
  have sub : s ⊆ univ.image f := by
    intro x hx
    obtain ⟨i, hi⟩ := h x hx
    exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  have he : (univ.image f).card = univ.card :=
    le_antisymm card_image_le (by rw [card_univ, ← hs]; exact card_le_card sub)
  exact hf (fun _ _ hij => (card_image_iff.mp he) (mem_univ _) (mem_univ _) hij)

/-- Once all coefficients except an absent orbit are fixed there is at most
one choice of its coefficient passing the equality test. -/
theorem unique_coefficient (f : I → O) {s : Finset O} {c : O}
    (hc : c ∈ s) (hm : ∀ i, f i ≠ c)
    {h g : O → G} (hh : h ∈ sameSum f s) (hg : g ∈ sameSum f s)
    (hother : ∀ o, o ≠ c → h o = g o) : h = g := by
  have equal : (∑ o ∈ s, h o) = ∑ o ∈ s, g o := by
    rw [← (mem_filter.mp hh).2, ← (mem_filter.mp hg).2]
    exact sum_congr rfl (fun i _ => hother _ (hm i))
  have rest : (∑ o ∈ s.erase c, h o) = ∑ o ∈ s.erase c, g o :=
    sum_congr rfl (fun o ho => hother _ (mem_erase.mp ho).1)
  rw [← sum_erase_add _ _ hc, ← sum_erase_add s g hc, rest] at equal
  funext o
  by_cases ho : o = c
  · subst o
    exact add_left_cancel equal
  · exact hother o ho

theorem candidate_bound (f : I → O) (hf : ¬ Function.Injective f)
    {s : Finset O} (hs : s.card = Fintype.card I) :
    (sameSum (G := G) f s).card * Fintype.card G ≤ Fintype.card (O → G) := by
  obtain ⟨c, hc, hm⟩ := missing f hf hs
  let insertCoin : ↥(sameSum (G := G) f s) × G → O → G :=
    fun p => Function.update p.1.val c p.2
  have hi : Function.Injective insertCoin := by
    intro p q heq
    change Function.update p.1.val c p.2 = Function.update q.1.val c q.2 at heq
    apply Prod.ext
    · apply Subtype.ext
      refine unique_coefficient f hc hm p.1.property q.1.property ?_
      intro o ho
      simpa [ho] using congrFun heq o
    · simpa using congrFun heq c
  simpa using Fintype.card_le_of_injective _ hi

/-- Finite union bound for a false "all distinct" report. -/
theorem false_negative (f : I → O) (hf : ¬ Function.Injective f) :
    (reportDistinct (G := G) f).card * Fintype.card G ≤
      (Fintype.card O).choose (Fintype.card I) * Fintype.card (O → G) := by
  let sets := (univ : Finset O).powersetCard (Fintype.card I)
  calc
    _ ≤ (∑ s ∈ sets, (sameSum (G := G) f s).card) * Fintype.card G :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ s ∈ sets, (sameSum (G := G) f s).card * Fintype.card G := sum_mul ..
    _ ≤ ∑ _s ∈ sets, Fintype.card (O → G) :=
      sum_le_sum (fun _ hs => candidate_bound f hf (mem_powersetCard.mp hs).2)
    _ = _ := by simp [sets, card_powersetCard]

end Sketch

section Combined

variable {I A G : Type*} [Fintype I] [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem no_match (z : A) (x : I → A) (hx : Function.Injective x)
    (hno : ¬ ∃ i j, i ≠ j ∧ x i + x j = z) (h : ↥(names z) → G) :
    h ∈ reportDistinct (fun i => idOf z (x i)) :=
  honest _ ((idOf_injective_iff z x hx).mpr hno) h

theorem match_error (z : A) (x : I → A) (hx : Function.Injective x)
    (hyes : ∃ i j, i ≠ j ∧ x i + x j = z)
    (hg : 3 * (names z).card.choose (Fintype.card I) ≤ Fintype.card G) :
    3 * (reportDistinct (G := G) (fun i => idOf z (x i))).card ≤
      Fintype.card (↥(names z) → G) := by
  let f : I → ↥(names z) := fun i => idOf z (x i)
  have hf : ¬Function.Injective f := fun h => (idOf_injective_iff z x hx).mp h hyes
  have hh := false_negative (G := G) f hf
  rw [Fintype.card_coe] at hh
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = 3 * ((reportDistinct (G := G) f).card * Fintype.card G) := Nat.mul_assoc ..
    _ ≤ 3 * ((names z).card.choose (Fintype.card I) * Fintype.card (↥(names z) → G)) :=
      Nat.mul_le_mul_left _ hh
    _ ≤ _ := by
      rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card (↥(names z) → G))]
      exact Nat.mul_le_mul_right _ hg

end Combined

section Density

variable {M : ℕ} [NeZero M]

/-- A fixed residue can have at most two preimages under doubling. -/
theorem fixed_count (z : ZMod M) :
    (univ.filter (fun x : ZMod M => x + x = z)).card ≤ 2 := by
  let twice (x : ZMod M) := x.val + x.val
  have hinj : Function.Injective twice := by
    intro x y heq
    apply ZMod.val_injective M
    unfold twice at heq
    omega
  rw [← card_image_of_injective _ hinj]
  have hsub : (univ.filter (fun x : ZMod M => x + x = z)).image twice ⊆
      ({z.val, z.val + M} : Finset ℕ) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [← (mem_filter.mp hx).2, mem_insert, mem_singleton]
    rcases lt_or_ge (x.val + x.val) M with h | h
    · exact Or.inl (ZMod.val_add_of_lt h).symm
    · exact Or.inr (ZMod.val_add_val_of_le h)
  exact (card_le_card hsub).trans (by
    rw [card_pair (by have := NeZero.ne M; omega)])

theorem dense {I : Type*} [Fintype I] (z : ZMod M) (x : I → ZMod M)
    (hx : Function.Injective x) (hn : M + 2 < 2 * Fintype.card I) :
    ∃ i j, i ≠ j ∧ x i + x j = z := by
  by_contra h
  have hcard := Fintype.card_le_of_injective _ ((idOf_injective_iff z x hx).mpr h)
  rw [Fintype.card_coe] at hcard
  have count := orbit_count z
  rw [ZMod.card] at count
  have fixed := fixed_count z
  omega

end Density

#print axioms fixed_count
#print axioms dense
#print axioms idOf_injective_iff
#print axioms fiber
#print axioms orbit_count
#print axioms no_match
#print axioms match_error
#print axioms orbit_eq_iff
#print axioms distinct_iff_no_match
#print axioms honest
#print axioms missing
#print axioms unique_coefficient
#print axioms candidate_bound
#print axioms false_negative

end Orbit
