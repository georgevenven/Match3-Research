import AnchorRaw

/-! A reference is a value coordinate, with ideal weights summing to one
on sources of score zero. No source is removed from the signal. -/
noncomputable section
namespace AnchorHead
open Finset FourierLayer GenericHead AnchorRaw Grid
variable {N : ℕ} [NeZero N] {R : ℝ}

def coord (mode : Mode) (R : ℝ) (s a v : Fin N → ℝ) :=
  q R (head mode R s v / head mode R s (q R ∘ a))

def moment (mode : Mode) (R : ℝ) (s a : Fin N → ℝ) (v : Fin N → ℂ) :=
  (coord mode R s a (fun j => (v j).re) : ℂ) +
    (coord mode R s a (fun j => (v j).im) : ℂ) * Complex.I

omit [NeZero N] in
theorem size (hr : 4 ≤ R) (hn : (N:ℝ) ≤ R) (t v : Fin N → ℝ)
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, |v j| ≤ 4*R^2) :
    |∑ j, Real.exp (t j)*v j| ≤ R^4 := by
  have hp : 0 < R := by linarith
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => 4*R^2) (fun j _ => ?_)).trans ?_
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (ht j))).trans (hv j)
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    calc R*(4*R^2) ≤ R*(R*R^2) := by gcongr
         _ = R^4 := by ring

private theorem eps (hr : 4 ≤ R) : R^8/R^192 ≤ 1/6 := by
  have hp : 0 < R := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc R^8*6 ≤ R^8*R^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
       _ = R^10 := by ring
       _ ≤ R^192 := pow_le_pow_right₀ (by linarith) (by decide)

private theorem margin (hr : 4 ≤ R) {u : ℝ} (hu : |u| ≤ R^4) :
    1/R^192 + 6*(R^8/R^192+|u| *(R^8/R^192)) ≤ R^16/R^192 := by
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (by positivity))) (by norm_num))).trans ?_
  have h16 : 13*R^12 ≤ R^16 := by
    rw [show (16:ℕ)=4+12 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right ((by nlinarith : 13 ≤ R^2).trans
      (pow_le_pow_right₀ h1 (by decide))) (by positivity)
  have h8 : R^8 ≤ R^12 := pow_le_pow_right₀ h1 (by decide)
  have h0 : 1 ≤ R^12 := one_le_pow₀ h1
  field_simp
  linarith

theorem coord_error (mode : Mode) (hr : 4 ≤ R) (ho : q R 1 = 1) (hn : (N:ℝ) ≤ R)
    (s t a v : Fin N → ℝ) (hs : ∀ j, s j ≤ 0) (ht : ∀ j, t j ≤ 0) (ha : Marker s a)
    (he : ∀ j, |expVal mode R (s j) - Real.exp (t j)| ≤ R^3/R^192)
    (hv : ∀ j, |v j| ≤ 4*R^2) :
    |coord mode R s a v - ∑ j, Real.exp (t j)*v j| ≤ R^16/R^192 := by
  obtain ⟨hz,hb⟩ := AnchorRaw.bounds mode hr ho hn s hs (exists_zero ha)
  have hz' : Z mode R s ≠ 0 := by linarith
  have hu := signal mode hr hn s t v hz hb he hv
  have hf := flag mode hr ho hn s a hz hb ha
  have h := SoftmaxSums.ratio_stability_six (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ)/3 ≤ 1) hu hf (eps hr)
  simp only [one_mul,div_one,raw,mul_div_mul_left _ _ hz'] at h
  unfold coord
  exact (abs_sub_le _ _ _).trans ((add_le_add (q_err hr _) h).trans (margin hr (size hr hn _ _ ht hv)))

theorem error (mode : Mode) (hr : 4 ≤ R) (ho : q R 1 = 1) (hn : (N:ℝ) ≤ R)
    (s t a : Fin N → ℝ) (v : Fin N → ℂ) (hs : ∀ j, s j ≤ 0) (ht : ∀ j, t j ≤ 0)
    (ha : Marker s a) (he : ∀ j, |expVal mode R (s j) - Real.exp (t j)| ≤ R^3/R^192)
    (hv : ∀ j, ‖v j‖ ≤ 4*R^2) :
    ‖moment mode R s a v - ∑ j, (Real.exp (t j):ℂ)*v j‖ ≤ 1/R^170 := by
  have hp : 0 < R := by linarith
  have hu := coord_error mode hr ho hn s t a (fun j => (v j).re) hs ht ha he
    (fun j => (Complex.abs_re_le_norm _).trans (hv j))
  have hw := coord_error mode hr ho hn s t a (fun j => (v j).im) hs ht ha he
    (fun j => (Complex.abs_im_le_norm _).trans (hv j))
  have hh : R^16/R^192 + R^16/R^192 ≤ 1/R^170 := by
    have h : 4 ≤ R^6 := hr.trans (le_self_pow₀ (by linarith) (by decide))
    field_simp
    linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_ hh)
  simpa [moment,Complex.re_sum,Complex.im_sum] using add_le_add hu hw

end AnchorHead
