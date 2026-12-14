import Decoder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
A bank of ordinary softmax reads of shared right-side keys and values.
The left side is completely unrestricted. The query, linear value projection
and both contributions from the rest of the memory may use that whole side.
On the right, each occurrence of the same label has the same key and value.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
open scoped Classical
variable {n L : ℕ} {H K V C : Type} [Fintype K] [Fintype V]

structure Memory (n L : ℕ) (H K V C : Type) where
  head : C → H
  key : H → Option (Edge n) → K → ℝ
  value : H → Option (Edge n) → V → ℝ
  query : C → ListOf n L → Edge n → K → ℝ
  read : C → ListOf n L → Edge n → V → ℝ
  outside : C → ListOf n L → Edge n → ℝ
  extra : C → ListOf n L → Edge n → ℝ
  nonneg : ∀ c X z, 0 ≤ extra c X z

namespace Memory
variable (M : Memory n L H K V C)

def logit (c : C) (X : ListOf n L) (z : Edge n) (y : Option (Edge n)) :=
  ∑ j, M.query c X z j * M.key (M.head c) y j

def valAt (c : C) (X : ListOf n L) (z : Edge n) (y : Option (Edge n)) :=
  ∑ j, M.read c X z j * M.value (M.head c) y j

def amount (c : C) (X : ListOf n L) (z : Edge n) (y : Option (Edge n)) :=
  Real.exp (M.logit c X z y)

def weighted (c : C) (X : ListOf n L) (z : Edge n) (y : Option (Edge n)) :=
  M.amount c X z y * M.valAt c X z y

def word (X Y : ListOf n L) (z : Edge n) (c : C) :=
  (M.outside c X z + ∑ i, M.weighted c X z (Y i)) /
    (M.extra c X z + ∑ i, Real.exp (M.logit c X z (Y i)))

def bank : Decoder.Bank n L C := fun c => {
  offset := fun X z => M.outside c X z + ((L:ℝ)+1) * M.weighted c X z none
  base := fun X z => M.extra c X z + ((L:ℝ)+1) * M.amount c X z none
  paid := fun X y z => M.weighted c X z (some y) - M.weighted c X z none
  mass := fun X y z => M.amount c X z (some y) - M.amount c X z none
}

lemma baseline (g : Option (Edge n) → ℝ) (Y : ListOf n L) (b : ℝ) :
    b + ((L:ℝ)+1)*g none + readSum (fun y => g (some y) - g none) Y =
      b + ∑ i, g (Y i) := by
  have he : readSum (fun y => g (some y) - g none) Y =
      ∑ i, (g (Y i) - g none) := by
    apply sum_congr rfl
    intro i _
    cases Y i <;> simp
  rw [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem den (X Y : ListOf n L) (z : Edge n) (c : C) :
    (M.bank c).den X Y z = M.extra c X z + ∑ i, M.amount c X z (Y i) :=
  baseline (M.amount c X z) Y (M.extra c X z)

theorem num (X Y : ListOf n L) (z : Edge n) (c : C) :
    (M.bank c).num X Y z = M.outside c X z + ∑ i, M.weighted c X z (Y i) :=
  baseline (M.weighted c X z) Y (M.outside c X z)

theorem positive (c : C) : (M.bank c).Positive := by
  intro X Y z
  rw [den]
  exact add_pos_of_nonneg_of_pos (M.nonneg c X z)
    (sum_pos (fun j _ => Real.exp_pos _) univ_nonempty)

theorem readout (X Y : ListOf n L) (z : Edge n) : Decoder.word M.bank X Y z = M.word X Y z := by
  funext c
  rw [Decoder.word,Ratio.result,num,den]
  rfl

/-- The projection is allowed to depend on the whole left side, even if
an ordinary attention head just returns the individual value coordinates. -/
def Small :=
  ∀ X z, ∃ S : Finset (C → ℝ), 50 * S.card < (L/2+1)^2 ∧ ∀ Y, M.word X Y z ∈ S

def Correct (d : ℕ) (strict : Bool) :=
  ∃ decode : ListOf n L → Edge n → (C → ℝ) → Prop,
    ∀ X Y z, decode X z (M.word X Y z) ↔ decision d strict X Y z

theorem small_bank (h : M.Small) : Decoder.small M.bank := by
  intro X z
  obtain ⟨S,hs,he⟩ := h X z
  exact ⟨S,hs,fun Y => by rw [M.readout]; exact he Y⟩

theorem decoder {d : ℕ} {strict : Bool} (h : M.Correct d strict) :
    Decoder.decides M.bank d strict := by
  obtain ⟨decode,h⟩ := h
  intro X Y Y' z e
  rw [M.readout,M.readout] at e
  rw [← h,← h,e]

theorem silent_iff (X : ListOf n L) (y z : Edge n) (c : C) :
    (M.bank c).mass X y z = 0 ∧ (M.bank c).paid X y z = 0 ↔
      M.logit c X z (some y) = M.logit c X z none ∧
      M.valAt c X z (some y) = M.valAt c X z none := by
  simp only [bank,amount,weighted,sub_eq_zero,Real.exp_eq_exp]
  apply and_congr_right
  intro h
  rw [h,mul_right_inj' (Real.exp_pos _).ne']

end Memory
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Memory.readout
#print axioms MultiTarget.Signed.Memory.silent_iff
