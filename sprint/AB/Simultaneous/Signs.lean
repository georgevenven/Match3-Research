import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Finite fair signs and a real lower Khintchine estimate. -/

noncomputable section
namespace Simultaneous
open Finset
open scoped BigOperators

variable {I : Type*}

def sg (s : I → Bool) (i : I) : ℝ := if s i then 1 else -1

@[simp] lemma sg_sq (s : I → Bool) (i : I) : sg s i ^ 2 = 1 := by
  unfold sg
  split <;> norm_num

@[simp] lemma sg_abs (s : I → Bool) (i : I) : |sg s i| = 1 := by
  unfold sg
  split <;> norm_num

variable [DecidableEq I]

def flipBit (i : I) (s : I → Bool) (j : I) := if j = i then !(s j) else s j

lemma flipBit_inv (i : I) : Function.Involutive (flipBit i) := by
  intro s
  funext j
  by_cases h : j = i <;> simp [flipBit,h]

lemma sg_flip (i j : I) (s : I → Bool) :
    sg (flipBit i s) j = if j = i then -sg s j else sg s j := by
  by_cases h : j = i <;> cases hj : s j <;> simp_all [sg,flipBit]

variable [Fintype I]

lemma sym_expect (i : I) (f : (I → Bool) → ℝ) :
    (𝔼 s, f (flipBit i s)) = 𝔼 s, f s :=
  Fintype.expect_bijective _ (flipBit_inv i).bijective _ _ (fun _ => rfl)

lemma pair_sign (i j : I) : (𝔼 s, sg s i * sg s j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [← sq,sg_sq,Fintype.expect_const,if_true]
  · have e := sym_expect i (fun s => sg s i * sg s j)
    simp only [sg_flip,if_true,if_neg (Ne.symm h),neg_mul,expect_neg_distrib] at e
    rw [if_neg h]
    linarith

def lin (a : I → ℝ) (s : I → Bool) : ℝ := ∑ i, a i * sg s i

theorem sign_second (a : I → ℝ) :
    (𝔼 s, lin a s ^ 2) = ∑ i, a i ^ 2 := by
  have ht (s : I → Bool) :
      lin a s ^ 2 = ∑ i, ∑ j, (a i * a j) * (sg s i * sg s j) := by
    rw [sq,lin,sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  simp_rw [ht,expect_sum_comm,← mul_expect,pair_sign]
  simp [mul_ite,sq]

lemma lin_flip (a : I → ℝ) (i : I) (s : I → Bool) :
    lin a (flipBit i s) = lin a s - 2*a i*sg s i := by
  have he : lin a s - lin a (flipBit i s) = 2*a i*sg s i := by
    rw [lin,lin,← sum_sub_distrib,sum_eq_single i]
    · rw [sg_flip,if_pos rfl]; ring
    · intro j _ hji
      rw [sg_flip,if_neg hji,sub_self]
    · simp
  linarith

theorem sign_fourth (a : I → ℝ) :
    (𝔼 s, lin a s ^ 4) = 3*(∑ i, a i ^ 2)^2 - 2*∑ i, a i ^ 4 := by
  have hi (i : I) :
      (𝔼 s, a i * sg s i * lin a s ^ 3) =
      3 * a i ^ 2 * (∑ j, a j ^ 2) - 2 * a i ^ 4 := by
    let f := fun s => a i * sg s i * lin a s ^ 3
    have h (s : I → Bool) : f s + f (flipBit i s) =
        (3 * a i ^ 2) * (lin a s ^ 2 + lin a (flipBit i s) ^ 2) - 4 * a i ^ 4 := by
      dsimp only [f]
      simp only [lin_flip,sg_flip,if_true]
      unfold sg
      split <;> ring
    have hh := congrArg (fun g : (I → Bool) → ℝ => 𝔼 s, g s) (funext h)
    dsimp only at hh
    rw [expect_add_distrib,sym_expect,expect_sub_distrib,← mul_expect,
      expect_add_distrib,sym_expect i (fun s => lin a s ^ 2),sign_second,Fintype.expect_const] at hh
    unfold f at hh
    linarith
  have ht (s : I → Bool) : lin a s ^ 4 = ∑ i, a i * sg s i * lin a s ^ 3 := by
    rw [← sum_mul,← lin]
    ring
  simp_rw [ht,expect_sum_comm,hi,sum_sub_distrib,← mul_sum,← sum_mul,← mul_sum]
  ring

theorem sign_lower (a : I → ℝ) :
    Real.sqrt (∑ i, a i ^ 2) ≤ 2 * 𝔼 s, |lin a s| := by
  let t := Real.sqrt (∑ i, a i ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : ∑ i, a i ^ 2 = t^2 := (Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))).symm
  have hmean : 0 ≤ 𝔼 s, |lin a s| := expect_nonneg (fun _ _ => abs_nonneg _)
  change t ≤ _
  rcases ht.eq_or_lt with h0|hp
  · linarith
  have hpoint (x : ℝ) : 12*t^2*x^2 ≤ x^4 + (16*t^3)*|x| := by
    have h := mul_nonneg (mul_nonneg (sq_nonneg (|x|-2*t)) (abs_nonneg x))
      (add_nonneg (abs_nonneg x) (show 0 ≤ 4*t by linarith))
    rw [show x^4 = |x|^4 by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,pow_mul,sq_abs],
        ← sq_abs x]
    linarith only [h]
  have h := expect_le_expect (s := univ) (fun s _ => hpoint (lin a s))
  rw [← mul_expect,sign_second,expect_add_distrib,← mul_expect,sign_fourth,ht2] at h
  apply le_of_mul_le_mul_left _ (show 0 < 8*t^3 by positivity)
  linarith only [h,show 0 ≤ ∑ i, a i ^ 4 from sum_nonneg (fun _ _ => by positivity),
    show 0 ≤ t^4 by positivity]

#print axioms pair_sign
#print axioms sign_second
#print axioms sign_fourth
#print axioms sign_lower

end Simultaneous
