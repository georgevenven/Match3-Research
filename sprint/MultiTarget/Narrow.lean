import Wide
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
Matching upper bound in the number of attained responses. The first half of
a key encodes the inner index, the second its column. The query is allowed
to use the entire left input. A single outside term has score zero and value
one. All right values are zero, so the output is the reciprocal denominator.
-/
noncomputable section
namespace MultiTarget.Signed.Narrow
open BatchTags Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool}
abbrev Keys (n : ℕ) := Fin n ⊕ Fin n

def B (L : ℕ) : ℝ := 4*((L:ℝ)+1)
theorem Bpos : 0 < B L := by unfold B; positivity
theorem Bwide : 1 ≤ B L := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) L]

def row (X : ListOf n L) (z : Edge n) (k : Fin n) := ∃ i, X i = some (z.2,k)

def table (n L : ℕ) : Memory n L Unit (Keys n) Unit Unit where
  head _ := ()
  key _ y := Sum.elim (fun k => y.elim 0 (fun t => if t.1 = k then 1 else 0))
                       (fun j => y.elim 0 (fun t => if t.2 = j then 1 else 0))
  value _ _ _ := 0
  query _ X z := Sum.elim (fun k => if row X z k then Real.log (B L) else 0)
                           (fun j => if j = z.1 then Real.log (B L) else 0)
  read _ _ _ _ := 1
  outside _ _ _ := 1
  extra _ _ _ := 1
  nonneg _ _ _ := le_rfl.trans zero_le_one

def near (X : ListOf n L) (y : Option (Edge n)) (z : Edge n) :=
  ∃ t, y = some t ∧ (t.2 = z.1 ∨ row X z t.1)

def mass (X : ListOf n L) (y : Option (Edge n)) (z : Edge n) :=
  (table n L).amount () X z y

theorem split_mass (X : ListOf n L) (y : Option (Edge n)) (z : Edge n) :
    mass X y z =
      if Wide.accepts X y z then B L ^2 else if near X y z then B L else 1 := by
  cases y with
  | none =>
    simp [mass,Memory.amount,Memory.logit,table,Keys,Wide.accepts,near]
  | some y =>
    have he : Wide.accepts X (some y) z ↔ y.2 = z.1 ∧ row X z y.1 := by
      simp [Wide.accepts,owns,row]
    have hf : near X (some y) z ↔ y.2 = z.1 ∨ row X z y.1 := by simp [near]
    simp only [mass,Memory.amount,Memory.logit,table,Keys,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,Option.elim_some,mul_ite,mul_one,mul_zero,sum_ite_eq,
      mem_univ,ite_true]
    by_cases h₁ : y.2 = z.1 <;> by_cases h₂ : row X z y.1 <;>
      simp [he,hf,h₁,h₂,Real.exp_add,Real.exp_log Bpos,sq]

def Z (X Y : ListOf n L) (z : Edge n) := 1 + ∑ j, mass X (Y j) z

theorem output (X Y : ListOf n L) (z : Edge n) (c : Unit) :
    (table n L).word X Y z c = 1 / Z X Y z := by
  cases c
  change ((table n L).outside () X z + ∑ i, (table n L).weighted () X z (Y i)) /
    ((table n L).extra () X z + ∑ i, (table n L).amount () X z (Y i)) = _
  have he (i : Fin (L+1)) : (table n L).weighted () X z (Y i) = 0 := by
    simp [Memory.weighted,Memory.valAt,table]
  simp only [he,sum_const_zero,add_zero]
  rfl

theorem at_least_one (X : ListOf n L) (y : Option (Edge n)) (z : Edge n) : 1 ≤ mass X y z := by
  rw [split_mass]
  split_ifs
  · exact one_le_pow₀ Bwide
  · exact Bwide
  · exact le_rfl

theorem minimum (X Y : ListOf n L) (z : Edge n) : (L:ℝ) + 2 ≤ Z X Y z := by
  have h := sum_le_sum (s := univ) (fun j _ => at_least_one X (Y j) z)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at h
  unfold Z; linarith only [h]

theorem pos (X Y : ListOf n L) (z : Edge n) : 0 < Z X Y z :=
  lt_of_lt_of_le (by positivity) (minimum X Y z)

theorem yes (hn : 3 ≤ n) {X Y : ListOf n L} {z : Edge n} (hit : decision d strict X Y z) :
    B L ^2 < Z X Y z := by
  obtain ⟨y,⟨j,e⟩,h⟩ := (by_item hn X Y z).mp hit
  have hs := single_le_sum (s := univ) (f := fun j => mass X (Y j) z)
    (fun j _ => le_trans zero_le_one (at_least_one X (Y j) z)) (mem_univ j)
  rw [split_mass,ite_eq_left (show Wide.accepts X (Y j) z from ⟨y,e,h⟩)] at hs
  unfold Z; linarith only [hs]

theorem no (hn : 3 ≤ n) {X Y : ListOf n L} {z : Edge n} (miss : ¬decision d strict X Y z) :
    Z X Y z < B L ^2 / 2 := by
  have h (j : Fin (L+1)) : mass X (Y j) z ≤ B L := by
    have h₀ : ¬Wide.accepts X (Y j) z := by
      rintro ⟨y,e,hy⟩
      exact miss ((by_item hn X Y z).mpr ⟨y,⟨j,e⟩,hy⟩)
    rw [split_mass,ite_eq_right h₀]
    split
    · exact le_rfl
    · exact Bwide
  have hs := sum_le_sum (s := univ) (fun j _ => h j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  unfold Z B
  unfold B at hs
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

theorem correct (hn : 3 ≤ n) : (table n L).Correct d strict := by
  refine ⟨fun _ _ w => (B L ^2/2) * w () < 1,?_⟩
  intro X Y z
  dsimp only
  rw [output,mul_one_div,div_lt_iff₀ (pos _ _ _),one_mul]
  constructor
  · intro h
    by_contra he
    exact (not_lt_of_ge h.le) (no hn he)
  · intro h
    have he := yes hn h
    linarith [sq_nonneg (B L)]

theorem width (n : ℕ) :
    Fintype.card Unit * (Fintype.card (Keys n) + Fintype.card Unit) = 2*n+1 := by
  simp [Keys,two_mul]

end MultiTarget.Signed.Narrow
#print axioms MultiTarget.Signed.Narrow.correct
#print axioms MultiTarget.Signed.Narrow.width
