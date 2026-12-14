import ExactGather

/-!
Integer word-size bounds for the query and key coordinates and partial
inner products of `ExactGather`.
-/
noncomputable section
namespace GatherWords
open ExactGather Finset

theorem query {L a : ℕ} (hl : 2 ≤ L) (ha : a ≤ 2 ^ L) (t : Fin 3) :
    ∃ z : ℤ, |z| ≤ (2 : ℤ) ^ (10 * L) ∧ Q L a t = (z : ℝ) := by
  have hL : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  fin_cases t
  · refine ⟨-((192 * L * a ^ 2 : ℕ) : ℤ), ?_, ?_⟩
    · rw [abs_neg, Nat.abs_cast]
      have h : 192 * L * a ^ 2 ≤ 2 ^ (10 * L) := by
        calc 192 * L * a ^ 2
            ≤ 2 ^ 8 * 2 ^ L * (2 ^ L) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (by decide) hL) (Nat.pow_le_pow_left ha 2)
          _ = 2 ^ (8 + 3 * L) := by
              rw [← pow_mul, ← pow_add, ← pow_add]
              congr 1
              omega
          _ ≤ 2 ^ (10 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h
    · simp only [Q, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      push_cast
      ring
  · refine ⟨((384 * L * a : ℕ) : ℤ), ?_, ?_⟩
    · rw [Nat.abs_cast]
      have h : 384 * L * a ≤ 2 ^ (10 * L) := by
        calc 384 * L * a
            ≤ 2 ^ 9 * 2 ^ L * 2 ^ L :=
              Nat.mul_le_mul (Nat.mul_le_mul (by decide) hL) ha
          _ = 2 ^ (9 + 2 * L) := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
          _ ≤ 2 ^ (10 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h
    · simp only [Q, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      ring
  · refine ⟨-((192 * L : ℕ) : ℤ), ?_, ?_⟩
    · rw [abs_neg, Nat.abs_cast]
      have h : 192 * L ≤ 2 ^ (10 * L) := by
        calc 192 * L
            ≤ 2 ^ 8 * 2 ^ L := Nat.mul_le_mul (by decide) hL
          _ = 2 ^ (8 + L) := by rw [← pow_add]
          _ ≤ 2 ^ (10 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h
    · simp only [Q, Fin.reduceFinMk, Matrix.cons_val]
      push_cast
      ring

theorem key {L b : ℕ} (hl : 2 ≤ L) (hb : b ≤ 2 ^ L) (active : Bool) (t : Fin 3) :
    ∃ z : ℤ, |z| ≤ (2 : ℤ) ^ (10 * L) ∧ K b active t = (z : ℝ) := by
  cases active
  · refine ⟨0, by positivity, ?_⟩
    fin_cases t <;> simp [K]
  · fin_cases t
    · refine ⟨1, ?_, ?_⟩
      · have h : 1 ≤ 2 ^ (10 * L) := Nat.one_le_two_pow
        exact_mod_cast h
      · simp [K]
    · refine ⟨(b : ℤ), ?_, ?_⟩
      · rw [Nat.abs_cast]
        have h : b ≤ 2 ^ (10 * L) :=
          hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
        exact_mod_cast h
      · simp [K]
    · refine ⟨((b ^ 2 : ℕ) : ℤ), ?_, ?_⟩
      · rw [Nat.abs_cast]
        have h : b ^ 2 ≤ 2 ^ (10 * L) := by
          calc b ^ 2
              ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hb 2
            _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
            _ ≤ 2 ^ (10 * L) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast h
      · simp [K]

theorem sum {L a b : ℕ} (hl : 2 ≤ L) (ha : a ≤ 2 ^ L) (hb : b ≤ 2 ^ L)
    (active : Bool) (S : Finset (Fin 3)) :
    ∃ z : ℤ, |z| ≤ (2 : ℤ) ^ (22 * L) ∧
      ∑ t ∈ S, Q L a t * K b active t = (z : ℝ) := by
  choose qz hqb hqe using query hl ha
  choose kz hkb hke using key hl hb active
  refine ⟨∑ t ∈ S, qz t * kz t, ?_, ?_⟩
  · have hB : (0 : ℤ) ≤ (2 : ℤ) ^ (10 * L) := by positivity
    have hcard : (#S : ℤ) ≤ (2 : ℤ) ^ (2 * L) := by
      have h3 : #S ≤ 3 := (card_le_univ S).trans_eq (Fintype.card_fin 3)
      have hpow : 3 ≤ 2 ^ (2 * L) := by
        calc 3 ≤ 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h3.trans hpow
    calc |∑ t ∈ S, qz t * kz t|
        ≤ ∑ t ∈ S, |qz t * kz t| := abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ S, |qz t| * |kz t| := by simp_rw [abs_mul]
      _ ≤ ∑ _t ∈ S, (2 : ℤ) ^ (10 * L) * (2 : ℤ) ^ (10 * L) :=
          sum_le_sum fun t _ => mul_le_mul (hqb t) (hkb t) (abs_nonneg _) hB
      _ = (#S : ℤ) * ((2 : ℤ) ^ (10 * L) * (2 : ℤ) ^ (10 * L)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℤ) ^ (2 * L) * ((2 : ℤ) ^ (10 * L) * (2 : ℤ) ^ (10 * L)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hB hB)
      _ = (2 : ℤ) ^ (22 * L) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  · rw [Int.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [hqe t, hke t, Int.cast_mul]

end GatherWords
