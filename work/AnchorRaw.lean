import SharedBank

/-! A single known reference mass is sufficient, even if every source
must also send data. Bounds work for arbitrary class sizes. -/
noncomputable section
namespace AnchorRaw
open Finset Grid FourierLayer GenericHead
variable {N : ℕ} {R : ℝ}

def Z (mode : Mode) (R : ℝ) (s : Fin N → ℝ) := ∑ j, expVal mode R (s j)
def raw (mode : Mode) (R : ℝ) (s v : Fin N → ℝ) := Z mode R s * head mode R s v

theorem bounds (mode : Mode) (hr : 4 ≤ R) (ho : q R 1 = 1) (hn : (N:ℝ) ≤ R)
    (s : Fin N → ℝ) (hs : ∀ j, s j ≤ 0) (hz : ∃ i, s i = 0) :
    1 ≤ Z mode R s ∧ Z mode R s ≤ R := by
  have ha (j) : 0 ≤ expVal mode R (s j) ∧ expVal mode R (s j) ≤ 1 := by
    have ht := Real.exp_le_one_iff.mpr (hs j)
    cases mode with
    | fixed => exact ⟨q_nonneg hr (Real.exp_pos _).le,(q_le hr _).trans ht⟩
    | boundary => exact ⟨(Real.exp_pos _).le,ht⟩
  obtain ⟨i,hi⟩ := hz
  constructor
  · have he : expVal mode R (s i) = 1 := by cases mode <;> simp [expVal,hi,ho]
    exact he.ge.trans (single_le_sum (f:=fun j => expVal mode R (s j))
      (fun j _ => (ha j).1) (mem_univ i))
  · refine (sum_le_sum (s:=univ) (fun j _ => (ha j).2)).trans ?_
    simpa using hn

private theorem term (hr : 4 ≤ R) (a v : ℝ) (hv : |v| ≤ 4*R^2) :
    |q R (q R a * v) - a*v| ≤ R^4 / R^192 := by
  have hp : 0 < R := by linarith
  refine (abs_sub_le _ (q R a * v) _).trans ?_
  rw [← sub_mul,abs_mul]
  refine (add_le_add (q_err hr _) (mul_le_mul (q_err hr a) hv (abs_nonneg _) (by positivity))).trans ?_
  have h4 : 1+4*R^2 ≤ R^4 := by nlinarith [sq_nonneg (R^2-4)]
  field_simp
  linarith

theorem scaled [NeZero N] (mode : Mode) (hr : 4 ≤ R) (hn : (N:ℝ) ≤ R)
    (s v : Fin N → ℝ) (hz : 1 ≤ Z mode R s) (hb : Z mode R s ≤ R)
    (hv : ∀ j, |v j| ≤ 4*R^2) :
    |raw mode R s v - ∑ j, expVal mode R (s j)*v j| ≤ R^6 / R^192 := by
  have hp : 0 < R := by linarith
  let m := Z mode R s
  let y := ∑ j, expVal mode R (s j)*v j
  have hm : 0 < m := by unfold m; linarith
  have hh : |head mode R s v - y/m| ≤ (N:ℝ)*(R^4/R^192) := by
    cases mode with
    | fixed =>
      change |(∑ j, q R (q R (expVal .fixed R (s j) / m) * v j)) - y/m| ≤ _
      unfold y
      rw [sum_div,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g:=fun _ => R^4/R^192) (fun j _ => ?_)).trans (by simp)
      rw [mul_div_right_comm]
      exact term hr _ _ (hv j)
    | boundary =>
      have he : head .boundary R s v = q R (y/m) := rfl
      rw [he]
      have hk : 1 ≤ (N:ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      exact (q_err hr _).trans ((div_le_div_of_nonneg_right
        (one_le_pow₀ (by linarith : 1 ≤ R)) (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) hk))
  change |m * head mode R s v - y| ≤ _
  have hc := mul_le_mul_of_nonneg_left hh hm.le
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,mul_sub,mul_div_cancel₀ _ hm.ne'] at hc
  refine hc.trans ((mul_le_mul hb (mul_le_mul_of_nonneg_right hn (by positivity))
    (by positivity) hp.le).trans ?_)
  exact le_of_eq (by ring)


variable [NeZero N]

theorem signal (mode : Mode) (hr : 4 ≤ R) (hn : (N:ℝ) ≤ R)
    (s t v : Fin N → ℝ) (hz : 1 ≤ Z mode R s) (hb : Z mode R s ≤ R)
    (he : ∀ j, |expVal mode R (s j) - Real.exp (t j)| ≤ R^3/R^192)
    (hv : ∀ j, |v j| ≤ 4*R^2) :
    |raw mode R s v - ∑ j, Real.exp (t j)*v j| ≤ R^8/R^192 := by
  have hp : 0 < R := by linarith
  refine (abs_sub_le _ (∑ j, expVal mode R (s j)*v j) _).trans ?_
  rw [← sum_sub_distrib]
  refine (add_le_add (scaled mode hr hn s v hz hb hv)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g:=fun _ => R^3/R^192 * (4*R^2))
    (fun j _ => ?_)))).trans ?_
  · rw [← sub_mul,abs_mul]
    exact mul_le_mul (he j) (hv j) (abs_nonneg _) (by positivity)
  · simp only [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (by positivity))).trans ?_
    have hu : 5*R^6 ≤ R^8 := by
      rw [show (8:ℕ) = 2+6 from rfl,pow_add]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    field_simp
    nlinarith

structure Marker (s : Fin N → ℝ) (a : Fin N → ℝ) : Prop where
  sum : ∑ j, a j = 1
  small : ∀ j, |a j| ≤ 1
  where_zero : ∀ j, a j ≠ 0 → s j = 0

omit [NeZero N] in
theorem exists_zero {s a : Fin N → ℝ} (ha : Marker s a) : ∃ i, s i = 0 := by
  obtain ⟨j,_,h⟩ := exists_ne_zero_of_sum_ne_zero (ha.sum.trans_ne one_ne_zero)
  exact ⟨j,ha.where_zero j h⟩

theorem flag (mode : Mode) (hr : 4 ≤ R) (ho : q R 1 = 1) (hn : (N:ℝ) ≤ R)
    (s a : Fin N → ℝ) (hz : 1 ≤ Z mode R s) (hb : Z mode R s ≤ R)
    (ha : Marker s a) : |raw mode R s (q R ∘ a) - 1| ≤ R^8/R^192 := by
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  have hv (j) : |(q R ∘ a) j| ≤ 4*R^2 := by
    have hε : 1/R^192 ≤ 1 := (div_le_self (by norm_num) (one_le_pow₀ h1))
    have h := (abs_sub_le (q R (a j)) (a j) 0).trans
      (add_le_add (q_err hr _) (by simpa using ha.small j : |a j - 0| ≤ 1))
    simp only [sub_zero] at h
    exact h.trans (by nlinarith)
  let e := fun j => expVal mode R (s j)*(q R ∘ a) j
  have he (j) : e j = q R (a j) := by
    by_cases hj : a j = 0
    · simp [e,hj,q]
    · cases mode <;> simp [e,ha.where_zero j hj,expVal,ho]
  refine (abs_sub_le _ (∑ j, e j) _).trans ?_
  refine (add_le_add (scaled mode hr hn s (q R ∘ a) hz hb hv)
    (show |(∑ j, e j) - 1| ≤ R*(1/R^192) from ?_)).trans ?_
  · conv_lhs => rw [← ha.sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 1/R^192)
      (fun j _ => by rw [he]; exact q_err hr _)).trans ?_)
    simpa using mul_le_mul_of_nonneg_right hn (show 0 ≤ 1/R^192 by positivity)
  · have hu : R^6+R ≤ R^8 := by
      have h2 : 2*R^6 ≤ R^8 := by
        rw [show (8:ℕ) = 2+6 from rfl,pow_add]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      linarith [le_self_pow₀ h1 (by decide : (6:ℕ) ≠ 0)]
    rw [mul_one_div,← add_div]
    exact div_le_div_of_nonneg_right hu (by positivity)

end AnchorRaw
