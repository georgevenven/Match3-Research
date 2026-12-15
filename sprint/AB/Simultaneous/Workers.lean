import SquareMatch

/-!
Shared nonlinear features can be charged when the final prethreshold
score is affine-bilinear on the full Boolean cube. Target-dependent
one-party terms are allowed free in the feature representation.
-/
noncomputable section
namespace Simultaneous
open Arithmetic.BMM
open Finset

variable {t : ℕ} {W : Type*} [Fintype W]
abbrev Func (t : ℕ) := BoolMatrix t → BoolMatrix t → ℝ

def evaluate (A : Cell t × Cell t → ℝ) (u v : Cell t → ℝ) (c : ℝ) : Func t :=
  fun X Y => score A u v c (bit X) (bitT Y)

def diff (P : Func t) (p : Cell t × Cell t) : ℝ :=
  let xa := singleton p.1
  let yb := singleton p.2.swap
  let empty : BoolMatrix t := fun _ => false
  P xa yb + P empty empty - P xa empty - P empty yb

theorem diff_eval (A : Cell t × Cell t → ℝ) (u v : Cell t → ℝ) (c : ℝ)
    (p : Cell t × Cell t) : diff (evaluate A u v c) p = A p := by
  rcases p with ⟨a,b⟩
  dsimp only [diff,evaluate]
  rw [score_difference]
  have hx : bit (singleton a) - bit (fun _ => false) =
      (fun i => if i = a then (1:ℝ) else 0) := by
    funext i; simp [bit,Arithmetic.BMM.singleton_apply]
  have hy : bitT (singleton b.swap) - bitT (fun _ => false) =
      (fun j => if j = b then (1:ℝ) else 0) := by
    funext j
    simp [bitT,bit,Arithmetic.BMM.singleton_apply,Prod.swap_inj]
  simp only [hx,hy,mixed]
  simp [ite_mul]

lemma diff_share (P : Func t) (coeff : W → ℝ) (φ : W → Func t)
    (U V : BoolMatrix t → ℝ)
    (h : ∀ X Y, P X Y = U X + V Y + ∑ w, coeff w * φ w X Y) (p : Cell t × Cell t) :
    diff P p = ∑ w, coeff w * diff (φ w) p := by
  simp only [diff,h,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  ring

/-- Shared functions may depend jointly and nonlinearly on both inputs.
The equality here is before thresholding, on every matrix pair. -/
theorem quartic_shared (ht : 114 ≤ t) {strict : Bool} {A : Coeff t}
    {u v : Cell t → Cell t → ℝ} {c : Cell t → ℝ}
    (hs : ScoreCorrect strict A u v c)
    (C : Matrix (Cell t) W ℝ) (φ : W → Func t)
    (U V : Cell t → BoolMatrix t → ℝ)
    (h : ∀ z X Y, evaluate (A z) (u z) (v z) (c z) X Y =
      U z X + V z Y + ∑ w, C z w * φ w X Y) :
    t^2 ≤ Fintype.card W := by
  let B : Matrix W (Cell t × Cell t) ℝ := Matrix.of (fun w p => diff (φ w) p)
  have he : A = C * B := by
    ext z p
    rw [Matrix.mul_apply]
    exact (diff_eval _ _ _ _ p).symm.trans
      (diff_share _ _ φ (U z) (V z) (h z) p)
  rw [← quartic_full ht hs,he]
  exact (Matrix.rank_mul_le_left C B).trans (Matrix.rank_le_card_width C)

/-- A model with a separate shared representation of each numerator and
denominator may use arbitrary fixed threshold levels, one per target. -/
theorem quartic_quotient (ht : 114 ≤ t) (strict : Bool)
    (P D : Coeff t) (uP vP uD vD : Cell t → Cell t → ℝ)
    (cP cD θ : Cell t → ℝ)
    (hd : ∀ z X Y, 0 < evaluate (D z) (uD z) (vD z) (cD z) X Y)
    (hs : ∀ z X Y, θ z < evaluate (P z) (uP z) (vP z) (cP z) X Y /
        evaluate (D z) (uD z) (vD z) (cD z) X Y ↔
        Accept (M t) strict (label t X Y) (.target z))
    (CP CD : Matrix (Cell t) W ℝ) (φ : W → Func t)
    (UP VP UD VD : Cell t → BoolMatrix t → ℝ)
    (hP : ∀ z X Y, evaluate (P z) (uP z) (vP z) (cP z) X Y =
      UP z X + VP z Y + ∑ w, CP z w * φ w X Y)
    (hD : ∀ z X Y, evaluate (D z) (uD z) (vD z) (cD z) X Y =
      UD z X + VD z Y + ∑ w, CD z w * φ w X Y) :
    t^2 ≤ Fintype.card W := by
  let A : Coeff t := Matrix.of (fun z p => P z p - θ z * D z p)
  let u := fun z i => uP z i - θ z * uD z i
  let v := fun z i => vP z i - θ z * vD z i
  let c := fun z => cP z - θ z * cD z
  have he (z : Cell t) (X Y : BoolMatrix t) :
      evaluate (A z) (u z) (v z) (c z) X Y =
        evaluate (P z) (uP z) (vP z) (cP z) X Y -
        θ z * evaluate (D z) (uD z) (vD z) (cD z) X Y := by
    simp only [evaluate,score,A,u,v,c,Matrix.of_apply,mul_sub,sum_sub_distrib]
    simp only [mul_add,mul_sum]
    simp only [mul_assoc,mul_left_comm _ (θ z)]
    ring
  have hcorrect : ScoreCorrect strict A u v c := by
    intro z X Y
    change 0 < evaluate _ _ _ _ X Y ↔ _
    rw [he,sub_pos,← lt_div_iff₀ (hd z X Y)]
    exact hs z X Y
  refine quartic_shared ht hcorrect (Matrix.of (fun z w => CP z w - θ z * CD z w)) φ
    (fun z X => UP z X - θ z * UD z X) (fun z Y => VP z Y - θ z * VD z Y) ?_
  intro z X Y
  rw [he,hP,hD]
  simp only [Matrix.of_apply,sub_mul,sum_sub_distrib,mul_add,mul_sum,mul_assoc]
  ring

#print axioms diff_eval
#print axioms quartic_shared
#print axioms quartic_quotient
end Simultaneous
