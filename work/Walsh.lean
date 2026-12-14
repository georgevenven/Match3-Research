import DistinctIdentity

/-!
The Walsh-Hadamard character system on `b`-bit words `Fin b → ZMod 2`.
-/

namespace Walsh
open Finset

abbrev Word (b : ℕ) := Fin b → ZMod 2

def overlap {b : ℕ} (x y : Word b) : ℕ :=
  ∑ a, (x a).val * (y a).val

private theorem stdAddChar_one_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h := Match3.character_sum (1 : ZMod 2)
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, sum_pair (by decide)] at h
  simp only [one_mul, mul_zero, AddChar.map_zero_eq_one] at h
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  rw [if_neg hne] at h
  linear_combination h

private theorem stdAddChar_natCast (n : ℕ) :
    ZMod.stdAddChar (n : ZMod 2) = (-1 : ℂ) ^ n := by
  have h : (n : ZMod 2) = n • (1 : ZMod 2) := by simp
  rw [h, AddChar.map_nsmul_eq_pow, stdAddChar_one_two]

private theorem overlap_cast {b : ℕ} (x r : Word b) :
    (overlap x r : ZMod 2) = ∑ a, x a * r a := by
  unfold overlap
  push_cast
  simp

private theorem overlap_comm {b : ℕ} (x y : Word b) :
    overlap x y = overlap y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

private theorem char_zero {b : ℕ} (r : Word b) :
    (-1 : ℂ) ^ overlap 0 r = 1 := by
  simp [overlap]

private theorem char_add {b : ℕ} (r x y : Word b) :
    (-1 : ℂ) ^ overlap (x + y) r = (-1 : ℂ) ^ overlap x r * (-1 : ℂ) ^ overlap y r := by
  rw [← stdAddChar_natCast, ← stdAddChar_natCast, ← stdAddChar_natCast,
    ← AddChar.map_add_eq_mul, overlap_cast, overlap_cast, overlap_cast, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  change (x a + y a) * r a = x a * r a + y a * r a
  ring

private theorem char_orth {b : ℕ} (x : Word b) :
    ∑ r : Word b, (-1 : ℂ) ^ overlap x r = if x = 0 then ((2 ^ b : ℕ) : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, char_zero, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [if_neg hx]
    have hex : ∃ i : Fin b, x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hex
    have hxi : x i = 1 := by
      have hv : (x i).val < 2 := ZMod.val_lt (x i)
      have hne : (x i).val ≠ 0 := fun h0 => hi (by rw [← ZMod.natCast_zmod_val (x i), h0]; rfl)
      have hv1 : (x i).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (x i), hv1, Nat.cast_one]
    let e : Word b := Pi.single i 1
    have hoe : (overlap x e : ZMod 2) = 1 := by
      rw [overlap_cast]
      have hterm : ∀ a : Fin b, x a * e a = if a = i then 1 else 0 := by
        intro a
        by_cases ha : a = i
        · subst ha
          simp [e, hxi]
        · simp [e, ha]
      simp [hterm]
    have hneg : ∀ r : Word b, (-1 : ℂ) ^ overlap x (r + e) = -((-1 : ℂ) ^ overlap x r) := by
      intro r
      rw [overlap_comm x (r + e), char_add, overlap_comm r x, overlap_comm e x,
        ← stdAddChar_natCast (overlap x e), hoe, stdAddChar_one_two]
      ring
    have hsum : ∑ r : Word b, (-1 : ℂ) ^ overlap x r =
        ∑ r : Word b, (-1 : ℂ) ^ overlap x (r + e) :=
      (Equiv.sum_comp (Equiv.addRight e) fun r => (-1 : ℂ) ^ overlap x r).symm
    simp_rw [hneg, sum_neg_distrib] at hsum
    linear_combination (1 / 2 : ℂ) * hsum

noncomputable def system (b : ℕ) : DistinctIdentity.System (Word b) (Word b) (2 ^ b) where
  char r x := (-1 : ℂ) ^ overlap x r
  zero := char_zero
  add := char_add
  norm _ _ := by simp
  orth := char_orth

theorem phase {b : ℕ} (r x : Word b) :
    ZMod.stdAddChar (overlap x r : ZMod 2) = (system b).char r x :=
  stdAddChar_natCast (overlap x r)

theorem bound {b : ℕ} (x r : Word b) : overlap x r ≤ b := by
  calc
    overlap x r ≤ ∑ _ : Fin b, 1 := by
      refine sum_le_sum fun a _ => ?_
      have hx : (x a).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt (x a))
      have hr : (r a).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt (r a))
      exact Nat.mul_le_mul hx hr
    _ = b := by simp

end Walsh
