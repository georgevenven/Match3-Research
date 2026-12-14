import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
A shared low-dimensional approximation to log-sums cannot interpolate
many well-separated thresholds. All errors are additive and measured
only at the displayed finite list of columns.
-/
noncomputable section
namespace SharedHinge
open Finset Matrix
variable {p r : ℕ} {ε : ℝ}

def staircase (w : Fin p → ℝ) (i : ℕ) (j : Fin p) : ℝ :=
  if i ≤ j.val then w j else 0

theorem tail_diff (w f : Fin p → ℝ) (i : Fin p) :
    (∑ j, staircase w i.val j * f j) - (∑ j, staircase w (i.val + 1) j * f j) =
    w i * f i := by
  rw [← sum_sub_distrib]
  rw [sum_eq_single i]
  · simp [staircase]
  · intro j _ hj
    have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
    by_cases hl : i.val ≤ j.val
    · simp [staircase,hl,show i.val + 1 ≤ j.val by omega]
    · simp [staircase,hl,show ¬ i.val + 1 ≤ j.val by omega]
  · simp

theorem staircase_injective (M : Matrix (Fin p) (Fin p) ℝ) (w : Fin p → ℝ)
    (he : 0 ≤ ε) (hwide : ∀ j, 2 * (p : ℝ) * ε < w j)
    (hclose : ∀ i j, |M i j - staircase w i.val j| ≤ ε) :
    Function.Injective M.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hnf
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hnf
  have hn : (univ : Finset (Fin p)).Nonempty := ⟨u,mem_univ u⟩
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => |f j|) hn
  have hpos : 0 < |f i| := (abs_pos.mpr hu).trans_le (hi u (mem_univ _))
  have htail (k : ℕ) : |∑ j, staircase w k j * f j| ≤ p * ε * |f i| := by
    by_cases hk : k < p
    · let a : Fin p := ⟨k,hk⟩
      have hz : (∑ j, M a j * f j) = 0 := congrFun hf a
      calc
        _ = |∑ j, (staircase w k j - M a j) * f j| := by
          simp only [sub_mul,sum_sub_distrib,hz,sub_zero]
        _ ≤ ∑ j, |(staircase w k j - M a j) * f j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin p, ε * |f i| := by
          apply sum_le_sum
          intro j _
          rw [abs_mul,abs_sub_comm]
          exact mul_le_mul (hclose a j) (hi j (mem_univ j)) (abs_nonneg _) he
        _ = _ := by simp [mul_assoc]
    · have hz (j : Fin p) : staircase w k j = 0 := if_neg (by omega)
      simp only [hz,zero_mul,sum_const_zero,abs_zero]
      positivity
  have hb : |w i * f i| ≤ 2 * (p : ℝ) * ε * |f i| := by
    rw [← tail_diff w f i]
    exact (abs_sub _ _).trans (by linarith [htail i.val,htail (i.val+1)])
  rw [abs_mul,abs_of_pos ((show 0 ≤ 2*(p:ℝ)*ε by positivity).trans_lt (hwide i))] at hb
  exact (mul_lt_mul_of_pos_right (hwide i) hpos).not_ge hb

/-- The lower and upper columns of interval j are sampled at a j and b j.
Threshold i lies to the left of interval j iff i ≤ j. -/
theorem max_rank (a b t : Fin p → ℝ) (he : 0 ≤ ε)
    (hwide : ∀ j, 4 * (p:ℝ) * ε < b j - a j)
    (hleft : ∀ i j, i ≤ j → t i ≤ a j)
    (hright : ∀ i j, j < i → b j ≤ t i)
    (U : Fin p → Fin r → ℝ) (A B : Fin r → Fin p → ℝ)
    (ha : ∀ i j, |(∑ k, U i k * A k j) - max (a j) (t i)| ≤ ε)
    (hb : ∀ i j, |(∑ k, U i k * B k j) - max (b j) (t i)| ≤ ε) :
    p ≤ r := by
  let F : Matrix (Fin p) (Fin r) ℝ := Matrix.of U
  let G : Matrix (Fin r) (Fin p) ℝ := Matrix.of fun k j => B k j - A k j
  let w := fun j => b j - a j
  have hinj : Function.Injective (F * G).mulVecLin := by
    apply staircase_injective (ε := 2*ε) _ w (by positivity) (fun j => by
      unfold w
      linarith [hwide j])
    intro i j
    have hw : a j < b j := by linarith [hwide j,show 0 ≤ 4*(p:ℝ)*ε by positivity]
    have hdiff : staircase w i.val j = max (b j) (t i) - max (a j) (t i) := by
      by_cases hij : i ≤ j
      · have h := hleft i j hij
        rw [max_eq_left (h.trans hw.le),max_eq_left h]
        exact if_pos hij
      · have h := hright i j (lt_of_not_ge hij)
        rw [max_eq_right h,max_eq_right (hw.le.trans h),sub_self]
        exact if_neg hij
    rw [hdiff]
    simp only [F,G,Matrix.mul_apply,Matrix.of_apply,mul_sub,sum_sub_distrib]
    have h1 := abs_le.mp (ha i j)
    have h2 := abs_le.mp (hb i j)
    rw [abs_le]
    constructor <;> linarith
  have hi : Function.Injective G.mulVecLin := by
    rw [Matrix.mulVecLin_mul,LinearMap.coe_comp] at hinj
    exact Function.Injective.of_comp hinj
  simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hi

theorem logsum_max (s t : ℝ) :
    max s t ≤ Real.log (Real.exp s + Real.exp t) ∧
    Real.log (Real.exp s + Real.exp t) ≤ max s t + 1 := by
  have h : Real.exp (max s t) ≤ Real.exp s + Real.exp t := by
    rcases le_total s t with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  constructor
  · exact (Real.le_log_iff_exp_le (by positivity)).mpr h
  · rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add]
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (max s t)).le
    linarith [Real.exp_le_exp.mpr (le_max_left s t),Real.exp_le_exp.mpr (le_max_right s t)]

theorem logsum_rank (a b t : Fin p → ℝ) (he : 0 ≤ ε)
    (hwide : ∀ j, 4 * (p:ℝ) * (ε+1) < b j - a j)
    (hleft : ∀ i j, i ≤ j → t i ≤ a j) (hright : ∀ i j, j < i → b j ≤ t i)
    (U : Fin p → Fin r → ℝ) (A B : Fin r → Fin p → ℝ)
    (ha : ∀ i j, |(∑ k, U i k * A k j) - Real.log (Real.exp (a j) + Real.exp (t i))| ≤ ε)
    (hb : ∀ i j, |(∑ k, U i k * B k j) - Real.log (Real.exp (b j) + Real.exp (t i))| ≤ ε) :
    p ≤ r := by
  apply max_rank a b t (by positivity) hwide hleft hright U A B
  · intro i j
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (ha i j)).1,(abs_le.mp (ha i j)).2,
      (logsum_max (a j) (t i)).1,(logsum_max (a j) (t i)).2]
  · intro i j
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hb i j)).1,(abs_le.mp (hb i j)).2,
      (logsum_max (b j) (t i)).1,(logsum_max (b j) (t i)).2]

#print axioms SharedHinge.tail_diff
#print axioms SharedHinge.staircase_injective
#print axioms SharedHinge.max_rank
#print axioms SharedHinge.logsum_max
#print axioms SharedHinge.logsum_rank
end SharedHinge
