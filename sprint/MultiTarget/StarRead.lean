import StarGrid
/-!
A zero penalty denotes an exact match. The read also needs one zero
penalty position, which may have value zero. It need not be unique.
-/
noncomputable section
namespace StarMasks.Grid
open Finset
variable {b : ℕ} {J : Type} [Fintype J]

def denom (m : Mode) (b : ℕ) (d : J → ℕ) := ∑ j, mass m b (d j)

def prob (m : Mode) (b : ℕ) (d : J → ℕ) (j : J) :=
  trunc (m == .inside) b (mass m b (d j) / denom m b d)

def mean (m : Mode) (b : ℕ) (d : J → ℕ) (v : J → Bool) :=
  ∑ j, if v j then prob m b d j else 0

def attend (m : Mode) (b : ℕ) (d : J → ℕ) (v : J → Bool) :=
  trunc (m == .output) b (mean m b d v)

def detect (m : Mode) (b : ℕ) (d : J → ℕ) (v : J → Bool) : Bool :=
  decide (1/(2*(Fintype.card J:ℝ)) < attend m b d v)

variable (m : Mode) {d : J → ℕ} {v : J → Bool}
theorem normalizer (b : ℕ) (hd : ∃ j, d j = 0) :
    1 ≤ denom m b d ∧ denom m b d ≤ Fintype.card J := by
  obtain ⟨j,hj⟩ := hd
  constructor
  · have h := single_le_sum (s := univ) (f := fun i => mass m b (d i))
      (fun i _ => mass_nonneg m b (d i)) (mem_univ j)
    rw [hj,mass_zero] at h
    exact h
  · simpa [denom] using sum_le_sum (s := univ) (fun i _ => mass_le m b (d i))

theorem prob_nonneg (b : ℕ) (d : J → ℕ) (j : J) : 0 ≤ prob m b d j :=
  nonneg _ _ (div_nonneg (mass_nonneg _ _ _) (sum_nonneg (fun _ _ => mass_nonneg _ _ _)))

theorem missed (hd : ∃ j, d j = 0) (hm : ¬ ∃ j, d j = 0 ∧ v j = true) :
    attend m b d v ≤ (Fintype.card J:ℝ) / scale b := by
  have h (j : J) : (if v j then prob m b d j else 0) ≤ 1 / scale b := by
    split
    next hv =>
      have hp := (normalizer m b hd).1
      have hj : d j ≠ 0 := fun e => hm ⟨j,e,hv⟩
      exact (below _ _ (div_nonneg (mass_nonneg _ _ _) (zero_le_one.trans hp))).trans
        ((div_le_self (mass_nonneg _ _ _) hp).trans
        ((below _ _ (Real.exp_pos _).le).trans (exp_small hj)))
    next => exact (one_div_pos.mpr (pos b)).le
  have hh : 0 ≤ mean m b d v :=
    sum_nonneg fun j _ => by split <;> [exact prob_nonneg _ _ _ _;exact le_rfl]
  apply le_trans (below _ _ hh)
  simpa [mean,div_eq_mul_inv] using sum_le_sum (s := univ) (fun j _ => h j)

theorem marked (ht : ∃ j, d j = 0 ∧ v j = true) :
    1/(Fintype.card J:ℝ) - 2/scale b < attend m b d v := by
  obtain ⟨j,hj,hv⟩ := ht
  have hz := normalizer m b ⟨j,hj⟩
  have hs : prob m b d j ≤ mean m b d v := by
    have h := single_le_sum (s := univ) (f := fun i => if v i then prob m b d i else 0)
      (fun i _ => by split <;> [exact prob_nonneg _ _ _ _;exact le_rfl]) (mem_univ j)
    rwa [ite_eq_left hv] at h
  have ht : 1/(Fintype.card J:ℝ) - 1 / scale b < prob m b d j := by
    unfold prob
    rw [hj,mass_zero]
    exact lt_of_le_of_lt (sub_le_sub (one_div_le_one_div_of_le
      (zero_lt_one.trans_le hz.1) hz.2) le_rfl) (lost _ _ _)
  unfold attend
  rw [show 2 / scale b = 1 / scale b + 1 / scale b by ring,← sub_sub]
  exact lt_of_le_of_lt (sub_le_sub (ht.le.trans hs) le_rfl) (lost _ _ _)

theorem correct (hb : 1 ≤ b) (hN : Fintype.card J < 2^b)
    (hd : ∃ j, d j = 0) :
    detect m b d v = true ↔ ∃ j, d j = 0 ∧ v j = true := by
  have hs := grid_large hb hN
  have hp := pos b
  have h₁ : (1:ℝ) ≤ Fintype.card J :=
    (normalizer m b hd).1.trans (normalizer m b hd).2
  have h₀ := zero_lt_one.trans_le h₁
  rw [detect,decide_eq_true_eq]
  constructor
  · intro h
    by_contra he
    have ht := h.trans_le (missed m hd he)
    field_simp at ht
    nlinarith
  · intro h
    apply lt_trans _ (marked m h)
    field_simp
    nlinarith

end StarMasks.Grid
#print axioms StarMasks.Grid.correct
