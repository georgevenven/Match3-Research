import Mathlib.Analysis.Fourier.ZMod

namespace RadixOrder

open Finset

def pref (A y k : ℕ) := y / A^k

def digit (A y k : ℕ) := pref A y k % A

theorem parent {A : ℕ} (h : 0 < A) (x k : ℕ) : pref A x (k+1) = pref A x k / A := by
  have _ := h
  simp only [pref, pow_succ, Nat.div_div_eq_div_mul]

theorem child {A : ℕ} (h : 0 < A) (x y k : ℕ) :
    pref A y k = pref A x k ↔
      pref A y (k+1) = pref A x (k+1) ∧ digit A y k = digit A x k := by
  constructor
  · intro hxy
    refine ⟨?_, ?_⟩
    · rw [parent h, parent h, hxy]
    · simp only [digit, hxy]
  · rintro ⟨hp, hd⟩
    have hy := Nat.div_add_mod (pref A y k) A
    have hx := Nat.div_add_mod (pref A x k) A
    rw [← parent h] at hy hx
    change A * pref A y (k+1) + digit A y k = pref A y k at hy
    change A * pref A x (k+1) + digit A x k = pref A x k at hx
    rw [← hy, ← hx, hp, hd]

private lemma pref_lt_iff {A : ℕ} (ha : 0 < A) (x y k : ℕ) :
    pref A y k < pref A x k ↔
      pref A y (k+1) < pref A x (k+1) ∨
        (pref A y (k+1) = pref A x (k+1) ∧ digit A y k < digit A x k) := by
  have hy := Nat.div_add_mod (pref A y k) A
  have hx := Nat.div_add_mod (pref A x k) A
  rw [← parent ha] at hy hx
  have hdy : digit A y k < A := Nat.mod_lt _ ha
  have hdx : digit A x k < A := Nat.mod_lt _ ha
  change A * pref A y (k+1) + digit A y k = pref A y k at hy
  change A * pref A x (k+1) + digit A x k = pref A x k at hx
  constructor
  · intro hlt
    rcases lt_trichotomy (pref A y (k+1)) (pref A x (k+1)) with h1 | h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [h1] at hy
      omega
    · exfalso
      have : A * (pref A x (k+1) + 1) ≤ A * pref A y (k+1) := Nat.mul_le_mul_left A h1
      rw [mul_add, mul_one] at this
      omega
  · rintro (h1 | ⟨h1, h2⟩)
    · have : A * (pref A y (k+1) + 1) ≤ A * pref A x (k+1) := Nat.mul_le_mul_left A h1
      rw [mul_add, mul_one] at this
      omega
    · rw [h1] at hy
      omega

private lemma step_sum {A : ℕ} (ha : 0 < A) (x y k : ℕ) :
    (if pref A y (k+1) = pref A x (k+1) ∧ digit A y k < digit A x k then 1 else 0 : ℕ) +
      (if pref A y (k+1) < pref A x (k+1) then 1 else 0) =
      (if pref A y k < pref A x k then 1 else 0) := by
  have h := pref_lt_iff ha x y k
  split_ifs <;> omega

private lemma telescope {A : ℕ} (ha : 0 < A) (x y : ℕ) : ∀ m : ℕ,
    (∑ k ∈ range m, if pref A y (k+1) = pref A x (k+1) ∧ digit A y k < digit A x k then 1 else 0) +
      (if pref A y m < pref A x m then 1 else 0) =
      (if pref A y 0 < pref A x 0 then 1 else 0 : ℕ)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, add_assoc, step_sum ha, telescope ha x y m]

theorem rank {A L : ℕ} (ha : 0 < A) {x y : ℕ} (hx : x < A^L) (hy : y < A^L) :
    (∑ k ∈ range L, if pref A y (k+1) = pref A x (k+1) ∧ digit A y k < digit A x k then 1 else 0) =
      (if y < x then 1 else 0 : ℕ) := by
  have h := telescope ha x y L
  have h0y : pref A y 0 = y := by simp [pref]
  have h0x : pref A x 0 = x := by simp [pref]
  have hLy : pref A y L = 0 := Nat.div_eq_of_lt hy
  have hLx : pref A x L = 0 := Nat.div_eq_of_lt hx
  rw [h0y, h0x, hLy, hLx] at h
  simpa using h

end RadixOrder
