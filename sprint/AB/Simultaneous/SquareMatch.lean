import ThresholdRank
import BMM

/-!
Apply the real threshold theorem to the unpadded, distinct-token
quartic Match3 input. The second matrix is stored transposed to put
the shared inner index last on either side.
-/

noncomputable section
namespace Simultaneous
open Arithmetic.BMM
open Finset

variable {t : ℕ}
abbrev Cell (t : ℕ) := Fin t × Fin t
abbrev Coeff (t : ℕ) := Mixed (Fin t) (Fin t) (Fin t) (Cell t)

def bit (X : BoolMatrix t) (p : Cell t) : ℝ := if X p then 1 else 0

def bitT (Y : BoolMatrix t) (p : Cell t) : ℝ := bit Y p.swap

def ScoreCorrect (strict : Bool) (A : Coeff t) (u v : Cell t → Cell t → ℝ) (c : Cell t → ℝ) :=
  ∀ (z : Cell t) (X Y : BoolMatrix t),
    0 < score (A z) (u z) (v z) (c z) (bit X) (bitT Y) ↔
      Accept (M t) strict (label t X Y) (.target z)

lemma score_to_threshold (ht : 2 ≤ t) {strict : Bool} {A : Coeff t}
    {u v : Cell t → Cell t → ℝ} {c : Cell t → ℝ}
    (hs : ScoreCorrect strict A u v c) (z : Cell t) : Threshold z (A z) := by
  classical
  refine ⟨u z, v z, c z, ?_⟩
  intro f g hf hg
  let X : BoolMatrix t := fun p => decide (f p = 1)
  let Y : BoolMatrix t := fun p => decide (g p.swap = 1)
  have hf' : bit X = f := by
    funext p
    rcases hf p with h|h <;> simp [bit,X,h]
  have hg' : bitT Y = g := by
    funext p
    rcases hg p with h|h <;> simp [bitT,bit,Y,h]
  have h := hs z X Y
  rw [hf',hg',accept_target_iff ht] at h
  simpa only [Hit,left,right,X,Y,decide_eq_true_eq,Prod.swap_prod_mk] using h

lemma square_loss (ht : 114 ≤ t) : (t:ℝ)^2 * loss t 15 < 1 := by
  have ht' : (114:ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) - 15 := by linarith
  have h : (t:ℝ)*120^2 < (13*((t:ℝ)-15))^2 := by
    nlinarith [sq_nonneg ((t:ℝ)-114)]
  have h2 := pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide)
  unfold loss anchorFactor
  push_cast
  rw [show (15 : ℝ) - 2 = 13 by norm_num,← mul_div_assoc,div_pow,
    ← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [h2]

/-- No loss of dimension at all in the balanced case from t = 114 on. -/
theorem square_full (ht : 114 ≤ t) (A : Coeff t) (h : ∀ z, Threshold z (A z)) :
    A.rank = t ^ 2 := by
  have hn : 15 < Fintype.card (Fin t) := by rw [Fintype.card_fin]; omega
  have hh : Fintype.card (Cell t) = t^2 := by simp [Cell,sq]
  have hc : Fintype.card (Cell t) * loss (Fintype.card (Fin t)) 15 < 1 := by
    rw [hh,Fintype.card_fin,Nat.cast_pow]
    exact square_loss ht
  rw [real_threshold_full id Function.injective_id A h 15 (by decide) hn hc,hh]

theorem quartic_full (ht : 114 ≤ t) {strict : Bool} {A : Coeff t}
    {u v : Cell t → Cell t → ℝ} {c : Cell t → ℝ}
    (hs : ScoreCorrect strict A u v c) : A.rank = t ^ 2 :=
  square_full ht A (score_to_threshold (by omega) hs)

#print axioms score_to_threshold
#print axioms square_loss
#print axioms square_full
#print axioms quartic_full

end Simultaneous
