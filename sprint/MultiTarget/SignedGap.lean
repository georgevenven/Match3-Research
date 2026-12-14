import SignedInputs

/-!
A signed bilinear score can use arbitrary real coefficients and a different
final threshold at every output. Repetition forces every wrong coefficient
to be tiny in comparison with a positive score on the same output.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags
variable {n L d : ℕ} {strict : Bool} {T : Signals n} {θ : Edge n → ℝ}

theorem Correct.bias (h : Correct L d strict T θ) (hn : 3 ≤ n) (z : Edge n) : 0 ≤ θ z := by
  have hh := h (repeated L z 0) (repeated L z 0) z
  rw [empty_score, repeated_decision hn _ _ _ _ (Nat.zero_le _)] at hh
  exact le_of_not_gt (fun ht => (lt_irrefl 0) (hh.mp ht).1)

theorem Correct.hit (h : Correct L d strict T θ) (hn : 3 ≤ n) {x y z : Edge n}
    (hg : good x y z) : θ z < T x y z := by
  have hh := h (repeated L x 1) (repeated L y 1) z
  rw [one_score, repeated_decision hn _ _ _ _ (by omega)] at hh
  exact hh.mpr ⟨by decide,hg⟩

theorem Correct.miss (h : Correct L d strict T θ) (hn : 3 ≤ n) {x y z : Edge n}
    (hg : ¬good x y z) : ((L:ℝ)+1)^2 * T x y z ≤ θ z := by
  have hh := h (repeated L x (L+1)) (repeated L y (L+1)) z
  rw [full_score, repeated_decision hn _ _ _ _ le_rfl] at hh
  exact le_of_not_gt (fun ht => hg (hh.mp ht).2)

theorem Correct.live (h : Correct L d strict T θ) (hn : 3 ≤ n) : Active T := by
  intro i j k
  exact ((h.bias hn (j,i)).trans_lt
    (h.hit hn (x := (i,k)) (y := (k,j)) ⟨rfl,rfl,rfl⟩)).ne'

private lemma spare (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_cases h : 0 ≠ i.val ∧ 0 ≠ j.val
  · exact ⟨⟨0,by omega⟩, fun e => h.1 (congrArg Fin.val e), fun e => h.2 (congrArg Fin.val e)⟩
  by_cases h₁ : 1 ≠ i.val ∧ 1 ≠ j.val
  · exact ⟨⟨1,by omega⟩, fun e => h₁.1 (congrArg Fin.val e), fun e => h₁.2 (congrArg Fin.val e)⟩
  have h₂ : 2 ≠ i.val ∧ 2 ≠ j.val := by omega
  exact ⟨⟨2,by omega⟩, fun e => h₂.1 (congrArg Fin.val e), fun e => h₂.2 (congrArg Fin.val e)⟩

private lemma cross_payment {l u v θ : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ θ)
    (hu : (l+1)^2*u ≤ θ) (hv : (l+1)^2*v ≤ θ) : l*u + l*v ≤ θ := by
  have hc : 2*l ≤ (l+1)^2 := by nlinarith [sq_nonneg l]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (l+1)^2)
  calc
    _ = l*((l+1)^2*u + (l+1)^2*v) := by ring
    _ ≤ l*(θ+θ) := mul_le_mul_of_nonneg_left (add_le_add hu hv) hl
    _ = 2*l*θ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc ht

/-- This is a real inequality, before imposing any condition on precision. -/
theorem Correct.suppression (h : Correct L d strict T θ) (hn : 3 ≤ n)
    {x y z : Edge n} (hz : ¬good x y z) :
    ∃ a b, good a b z ∧ (L:ℝ)^2 * |T x y z| < T a b z := by
  obtain ⟨k,hk,hk'⟩ := spare hn x.2 y.1
  let a := (z.2,k)
  let b := (k,z.1)
  have hab : good a b z := ⟨rfl,rfl,rfl⟩
  refine ⟨a,b,hab,?_⟩
  rcases le_total 0 (T x y z) with hpos|hneg
  · rw [abs_of_nonneg hpos]
    have hl : (L:ℝ)^2 ≤ ((L:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    exact ((mul_le_mul_of_nonneg_right hl hpos).trans (h.miss hn hz)).trans_lt (h.hit hn hab)
  have hy : ¬good a y z := fun hh => hk' hh.1
  have hx : ¬good x b z := fun hh => hk hh.1.symm
  have hxy := cross_payment (Nat.cast_nonneg (α := ℝ) L) (h.bias hn z)
    (h.miss hn hy) (h.miss hn hx)
  have hh := (h (extra L a x) (extra L b y) z).mpr
    (augmented_decision hn x y z a b strict hab)
  rw [extra_score] at hh
  rw [abs_of_nonpos hneg, mul_neg]
  linarith only [hxy,hh]

def dynamicFactor (L : ℕ) : ℝ := ((L:ℝ)+1)^2 * (L:ℝ)^2

/-- A wrong nonzero coefficient forces a dynamic range exceeding this factor
    between scores on two legal, equal-length inputs at the same target. -/
theorem Correct.dichotomy (h : Correct L d strict T θ) (hn : 3 ≤ n) :
    (Quiet T ∧ Active T) ∨ ∃ (X Y X' Y' : ListOf n L) (z : Edge n),
      score T X Y z ≠ 0 ∧
      dynamicFactor L * |score T X Y z| < score T X' Y' z := by
  by_cases hq : Quiet T
  · exact Or.inl ⟨hq,h.live hn⟩
  unfold Quiet at hq
  push Not at hq
  obtain ⟨x,y,z,hz,he⟩ := hq
  obtain ⟨a,b,_,h₁⟩ := h.suppression hn hz
  refine Or.inr ⟨repeated L x 1,repeated L y 1,repeated L a (L+1),repeated L b (L+1),z,?_,?_⟩
  · rwa [one_score]
  · rw [one_score,full_score,dynamicFactor,mul_assoc]
    exact mul_lt_mul_of_pos_left h₁ (by positivity)

def Within (L : ℕ) (T : Signals n) (δ U : ℝ) : Prop :=
  ∀ (X Y : ListOf n L) (z : Edge n),
    (score T X Y z ≠ 0 → δ ≤ |score T X Y z|) ∧ score T X Y z ≤ U

theorem Correct.grid {δ U : ℝ} (h : Correct L d strict T θ) (hn : 3 ≤ n)
    (range : Within L T δ U) (budget : U ≤ dynamicFactor L * δ) :
    Quiet T ∧ Active T := by
  rcases h.dichotomy hn with ok|⟨X,Y,X',Y',z,h₀,h₁⟩
  · exact ok
  have hs := mul_le_mul_of_nonneg_left ((range X Y z).1 h₀)
    (show 0 ≤ dynamicFactor L by unfold dynamicFactor; positivity)
  exact False.elim ((not_lt_of_ge ((range X' Y' z).2.trans (budget.trans hs))) h₁)
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Correct.suppression
#print axioms MultiTarget.Signed.Correct.dichotomy
#print axioms MultiTarget.Signed.Correct.grid
