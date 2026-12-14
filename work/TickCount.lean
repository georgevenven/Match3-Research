import Grid

/-!
# Tick Count Recovery

Arithmetic recovery of an unknown count `c` from the grid-softmax mean of
very small public constants `2^h / R^192`.
-/

namespace TickCount

noncomputable section

open Grid Finset

def tick (R : ℝ) (c h : ℕ) : ℝ :=
  (c : ℝ) * q R (q R (1 / (c : ℝ)) * ((2 : ℝ) ^ h / R ^ 192))

def first (R : ℝ) (L : ℕ) (v : ℕ → ℝ) : ℕ :=
  let s := (range (L + 2)).filter (fun h => 0 < v h)
  if h : s.Nonempty then ⌊v (s.min' h) * R ^ 192⌋₊ else 0

private lemma tick_mul_pow {R : ℝ} (hR : 0 < R) (c h : ℕ) :
    tick R c h * R ^ 192 = (c : ℝ) * (⌊q R (1 / (c : ℝ)) * (2 : ℝ) ^ h⌋ : ℝ) := by
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  have hne : R ^ 192 ≠ 0 := hR192.ne'
  set a : ℝ := q R (1 / (c : ℝ))
  have harg : a * ((2 : ℝ) ^ h / R ^ 192) * R ^ 192 = a * (2 : ℝ) ^ h := by
    field_simp [hne]
  change (c : ℝ) * q R (a * ((2 : ℝ) ^ h / R ^ 192)) * R ^ 192 = (c : ℝ) * (⌊a * (2 : ℝ) ^ h⌋ : ℝ)
  rw [q, harg]
  field_simp [hne]

private lemma tick_pos_iff {R : ℝ} (hR : 0 < R) {c : ℕ} (hc : 1 ≤ c) (h : ℕ) :
    0 < tick R c h ↔ (1 : ℝ) ≤ q R (1 / (c : ℝ)) * (2 : ℝ) ^ h := by
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  have hmul : 0 < tick R c h ↔ 0 < tick R c h * R ^ 192 :=
    (mul_pos_iff_of_pos_right hR192).symm
  rw [hmul, tick_mul_pow hR c h, mul_pos_iff_of_pos_left hc_pos]
  constructor
  · intro hpos
    have hz : (0 : ℤ) < ⌊q R (1 / (c : ℝ)) * (2 : ℝ) ^ h⌋ := by exact_mod_cast hpos
    have h1 : (1 : ℤ) ≤ ⌊q R (1 / (c : ℝ)) * (2 : ℝ) ^ h⌋ := by omega
    have hle := Int.le_floor.mp h1
    simpa using hle
  · intro h1
    have h1z : ((1 : ℤ) : ℝ) ≤ q R (1 / (c : ℝ)) * (2 : ℝ) ^ h := by simpa using h1
    have hfl : (1 : ℤ) ≤ ⌊q R (1 / (c : ℝ)) * (2 : ℝ) ^ h⌋ := Int.le_floor.mpr h1z
    have hz : (0 : ℤ) < ⌊q R (1 / (c : ℝ)) * (2 : ℝ) ^ h⌋ := by omega
    exact_mod_cast hz

theorem recover {L c : ℕ} (hl : 2 ≤ L) (hc : 1 ≤ c) (hn : c ≤ 2 ^ L) :
    first ((2 : ℝ) ^ L) L (tick ((2 : ℝ) ^ L) c) = c := by
  set R : ℝ := (2 : ℝ) ^ L
  have hR4 : (4 : ℝ) ≤ R := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4]
    exact pow_le_pow_right₀ (by norm_num) hl
  have hRpos : (0 : ℝ) < R := by linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  have hc_le_R : (c : ℝ) ≤ R := by
    have hcast : ((c : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hn
    simpa [R] using hcast
  set s := (range (L + 2)).filter (fun h => 0 < tick R c h)
  have hL1_mem : L + 1 ∈ s := by
    rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [tick_pos_iff hRpos hc]
    have herr := abs_le.mp (Grid.q_err hR4 (1 / (c : ℝ)))
    have hq_lb : 1 / (c : ℝ) - 1 / R ^ 192 ≤ q R (1 / (c : ℝ)) := by linarith [herr.1]
    have hinv : 1 / R ≤ 1 / (c : ℝ) := one_div_le_one_div_of_le hc_pos hc_le_R
    have hR191 : (2 : ℝ) ≤ R ^ 191 := by
      have h1 : (4 : ℝ) ^ 1 ≤ R ^ 191 :=
        le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 191))
          (pow_le_pow_left₀ (by norm_num) hR4 191)
      linarith
    have hR192_lb : 2 * R ≤ R ^ 192 := by
      have hpow : R ^ 192 = R ^ 191 * R := by ring
      rw [hpow]
      nlinarith
    have h192 : 1 / R ^ 192 ≤ 1 / (2 * R) :=
      one_div_le_one_div_of_le (by positivity) hR192_lb
    have hq_ge : 1 / (2 * R) ≤ q R (1 / (c : ℝ)) := by
      have hhalf : 1 / R - 1 / (2 * R) = 1 / (2 * R) := by
        field_simp [hRpos.ne']
        ring
      linarith
    have hpow2 : (2 : ℝ) ^ (L + 1) = 2 * R := by
      simp [R, pow_succ, mul_comm]
    rw [hpow2]
    calc (1 : ℝ) = 1 / (2 * R) * (2 * R) := by field_simp [hRpos.ne']
      _ ≤ q R (1 / (c : ℝ)) * (2 * R) :=
        mul_le_mul_of_nonneg_right hq_ge (by positivity)
  have hs : s.Nonempty := ⟨L + 1, hL1_mem⟩
  unfold first
  change (if h : s.Nonempty then ⌊tick R c (s.min' h) * R ^ 192⌋₊ else 0) = c
  rw [dif_pos hs]
  set h0 := s.min' hs
  have hh0_mem : h0 ∈ s := min'_mem s hs
  have hh0_lt : h0 < L + 2 := (mem_range.mp (mem_filter.mp hh0_mem).1)
  have hh0_pos : 0 < tick R c h0 := (mem_filter.mp hh0_mem).2
  have hge1 : (1 : ℝ) ≤ q R (1 / (c : ℝ)) * (2 : ℝ) ^ h0 :=
    (tick_pos_iff hRpos hc h0).mp hh0_pos
  have hlt2 : q R (1 / (c : ℝ)) * (2 : ℝ) ^ h0 < 2 := by
    rcases Nat.eq_zero_or_pos h0 with hzero | hpos
    · rw [hzero, pow_zero, mul_one]
      have hle : q R (1 / (c : ℝ)) ≤ 1 / (c : ℝ) := Grid.q_le hR4 (1 / (c : ℝ))
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have hdiv1 : 1 / (c : ℝ) ≤ 1 := div_le_one_of_le₀ hc1 hc_pos.le
      linarith
    · have hprev_lt : h0 - 1 < h0 := Nat.sub_lt hpos Nat.zero_lt_one
      have hprev_not_mem : h0 - 1 ∉ s := by
        intro hmem
        have hle := min'_le s (h0 - 1) hmem
        omega
      have hprev_not_pos : ¬ (0 < tick R c (h0 - 1)) := by
        intro htp
        apply hprev_not_mem
        rw [mem_filter, mem_range]
        exact ⟨by omega, htp⟩
      have hprev_lt1 : q R (1 / (c : ℝ)) * (2 : ℝ) ^ (h0 - 1) < 1 := by
        by_contra hge
        push_neg at hge
        exact hprev_not_pos ((tick_pos_iff hRpos hc (h0 - 1)).mpr hge)
      have hpow : (2 : ℝ) ^ h0 = (2 : ℝ) ^ (h0 - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
      rw [hpow, ← mul_assoc]
      linarith
  have hfl : ⌊q R (1 / (c : ℝ)) * (2 : ℝ) ^ h0⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; exact hge1, by push_cast; linarith⟩
  rw [tick_mul_pow hRpos c h0, hfl]
  simp

end

end TickCount
