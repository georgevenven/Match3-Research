import FixedScores
import Coord
import Balanced

/-!
All-rounding version of a pair of softmax heads, including the two signed
value coordinates and the reference flag. Products inside the local map can
be computed exactly on twice as many fractional bits and then truncated.
-/
noncomputable section
open Finset Grid Transforms FixedScores Balanced PhaseKernel
namespace FixedHeads
variable {N M L : ℕ} {R : ℝ}

def coord (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e v : Fin N → ℝ) : ℝ :=
  let D := b + ∑ j ∈ s, e j
  let p := fun j => q R (e j / D)
  let a := b * q R (1 / D)
  let u := ∑ j ∈ s, q R (p j * v j)
  q R (b * u / a)

theorem coord_err (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hn : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b)
    {t v e : Fin N → ℝ}
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, |v j| ≤ 4*R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    |coord R s b e v - SoftmaxSums.unnormSum s t v| ≤ R^13/R^192 := by
  let D := b + ∑ j ∈ s, e j
  let p := fun j => q R (e j / D)
  let a := b * q R (1 / D)
  let u := ∑ j ∈ s, q R (p j * v j)
  refine Coord.bound (p:=p) (a:=a) (r:=u) (e:=e) hr hb hn hf (fun j _ => ht j)
    (fun j _ => hv j) (fun j _ => he0 j) (fun j _ => he j)
    (fun j _ => q_err hr _) ?_ ?_ (q_err hr _)
  · change |b * q R (1 / D) - b / D| ≤ b / R^192
    rw [show b / D = b * (1 / D) by ring, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ b by linarith)]
    exact (mul_le_mul_of_nonneg_left (q_err hr _) (by linarith : 0 ≤ b)).trans_eq (by ring)
  · unfold u
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, (1:ℝ) / R^192 := sum_le_sum fun _ _ => q_err hr _
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

def side (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e : Fin N → ℝ)
    (v : Fin N → ℂ) : ℂ :=
  (coord R s b e (fun j => (v j).re) : ℂ) +
  (coord R s b e (fun j => (v j).im) : ℂ) * Complex.I

theorem side_err (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hn : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b)
    {t e : Fin N → ℝ} {v : Fin N → ℂ}
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, ‖v j‖ ≤ 4*R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    ‖side R s b e v - recovered s t v b‖ ≤ R^13/R^192 + R^13/R^192 := by
  have hu := coord_err hr hb hn hf ht (v:=fun j => (v j).re)
    (fun j => (Complex.abs_re_le_norm _).trans (hv j)) he0 he
  have hw := coord_err hr hb hn hf ht (v:=fun j => (v j).im)
    (fun j => (Complex.abs_im_le_norm _).trans (hv j)) he0 he
  have bp : 0 < b := by linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa [side, recovered, SoftmaxSums.recover_unnormSum bp] using add_le_add hu hw

def approxMoment (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  let e := fun j => mass R L a (b j) h
  side R g.left (#g.right) e v + side R g.right (#g.left) e v

theorem moment_err [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4 * R^2) (h : ℕ) :
    ‖approxMoment g R L a b v h - moment L a b v h‖ ≤ 1/R^170 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hp : 0 < R := by linarith
  have hc : (#g.left:ℝ) + #g.right = (N:ℝ) := by exact_mod_cast card_pair g
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hl : (N:ℝ) ≤ 3 * (#g.left:ℝ) := by exact_mod_cast g.left_big
  have hr' : (N:ℝ) ≤ 3 * (#g.right:ℝ) := by exact_mod_cast g.right_big
  have hu := side_err (s:=g.left) hr (one_le g.rightpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => mass_nonneg hr a (b j) h) (fun j => mass_error hL hR hm a (b j) h)
  have hw := side_err (s:=g.right) hr (one_le g.leftpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => mass_nonneg hr a (b j) h) (fun j => mass_error hL hR hm a (b j) h)
  rw [← head_pair g.left g.right g.disjoint g.cover g.leftpos g.rightpos]
  unfold approxMoment
  dsimp only
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hu hw).trans ?_)
  have h9 : 4 ≤ R^9 := hr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by decide))
  field_simp
  linarith

end FixedHeads
