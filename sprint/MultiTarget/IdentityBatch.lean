import AddressSpace
/-!
On a fixed left list representing the identity matrix every right-hand
label is tested simultaneously. Count how many of these queries can have
a small exact response alphabet. Correctness on any other left list is free
to fail.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool} {H K V C : Type}
variable [Fintype K] [Fintype V]

def diagonal (n L : ℕ) : ListOf n L :=
  fun i => if h : i.val < n then some (⟨i.val,h⟩,⟨i.val,h⟩) else none

theorem diagonal_test (hl : n ≤ L+1) (y t : Edge n) :
    owns (diagonal n L) t y.swap ↔ t = y := by
  constructor
  · rintro ⟨ht,⟨i,e⟩⟩
    unfold diagonal at e
    split at e
    · have a := congrArg Prod.fst (Option.some.inj e)
      have b := congrArg Prod.snd (Option.some.inj e)
      exact Prod.ext (b.symm.trans a) ht
    · contradiction
  · rintro rfl
    refine ⟨rfl,⟨t.1.val,by omega⟩,?_⟩
    simp [diagonal,t.1.isLt]

theorem diagonal_decision (hn : 3 ≤ n) (hl : n ≤ L+1) (Y : ListOf n L) (y : Edge n) :
    decision d strict (diagonal n L) Y y.swap ↔ ∃ i, Y i = some y := by
  rw [by_item hn]
  simp only [diagonal_test hl]
  simp

namespace Memory
variable (M : Memory n L H K V C)

def answers (X : ListOf n L) (z : Edge n) := univ.image (fun Y => M.word X Y z)

def Cheap (y : Edge n) :=
  50 * (M.answers (diagonal n L) y.swap).card < (L/2+1)^2


def OnIdentity (d : ℕ) (strict : Bool) :=
  ∃ decode : Edge n → (C → ℝ) → Prop,
    ∀ Y z, decode z (M.word (diagonal n L) Y z) ↔ decision d strict (diagonal n L) Y z

theorem Correct.onIdentity {M : Memory n L H K V C} (h : M.Correct d strict) :
    M.OnIdentity d strict := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f (diagonal n L), hf (diagonal n L)⟩

theorem isolated_at (hn : 3 ≤ n) (hl : n ≤ L+1)
    (h : M.OnIdentity d strict) {y : Edge n} (hs : M.Cheap y) :
    ∃ U : (H × (K ⊕ V) → ℝ) →ₗ[ℝ] ℝ,
      U (M.feature y) ≠ 0 ∧ ∀ t, t ≠ y → U (M.feature t) = 0 := by
  obtain ⟨f,hf⟩ := h
  have hd : Decoder.reads M.bank d strict (diagonal n L) y.swap := by
    intro Y Y' e
    rw [M.readout,M.readout] at e
    rw [← hf,← hf,e]
  have ht : Decoder.limited M.bank (diagonal n L) y.swap := by
    refine ⟨_,hs,?_⟩
    intro Y
    rw [M.readout]
    exact mem_image.mpr ⟨Y,mem_univ _,rfl⟩
  exact M.extract_test hn hd ht (diagonal_test hl y)

variable [Fintype H]

theorem cheap_bound (hn : 3 ≤ n) (hl : n ≤ L+1)
    (h : M.OnIdentity d strict) :
    (univ.filter M.Cheap).card ≤ Fintype.card H * (Fintype.card K + Fintype.card V) := by
  let S := univ.filter M.Cheap
  have hi : LinearIndependent ℝ (fun y : S => M.feature y.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha y
    obtain ⟨U,hu,h₀⟩ := M.isolated_at hn hl h (mem_filter.mp y.property).2
    have hh := congrArg U ha
    rw [map_zero,map_sum] at hh
    simp only [map_smul,smul_eq_mul] at hh
    rw [sum_eq_single y (fun t _ ht => by
      rw [h₀ t.val (fun e => ht (Subtype.ext e)),mul_zero]) (by simp)] at hh
    exact (mul_eq_zero.mp hh).resolve_right hu
  simpa only [S,Fintype.card_coe,Module.finrank_pi,Fintype.card_prod,Fintype.card_sum]
    using hi.fintype_card_le_finrank

/-- At least n² - H·(k+v) targets have a quadratic-size response alphabet. -/
theorem many_targets (hn : 3 ≤ n) (hl : n ≤ L+1)
    (h : M.OnIdentity d strict) :
    n^2 ≤ Fintype.card H * (Fintype.card K + Fintype.card V) +
      (univ.filter fun y : Edge n =>
        (L/2+1)^2 ≤ 50 * (M.answers (diagonal n L) y.swap).card).card := by
  have h₁ := card_filter_add_card_filter_not (s := univ) M.Cheap
  have h₂ := M.cheap_bound hn hl h
  simp only [Cheap,not_lt,card_univ,Edge,Fintype.card_prod,Fintype.card_fin,← sq] at h₁
  unfold Cheap at h₂
  exact h₁ ▸ Nat.add_le_add_right h₂ _

end Memory
end MultiTarget.Signed
#print axioms MultiTarget.Signed.diagonal_decision
#print axioms MultiTarget.Signed.Memory.cheap_bound
#print axioms MultiTarget.Signed.Memory.many_targets
