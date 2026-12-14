import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Softmax Unnormalized Sum Recovery via Reference Positions

Consider `N` positions split into:
* active positions `j ∈ active` with logit `t j ≤ 0` and value `v j`, and
* `b > 0` reference positions with logit `0`, value `0`, and reference indicator `1`,
  satisfying `b ≥ N / 3`.

The softmax partition function is `Z = b + ∑ j ∈ active, exp (t j)`. A softmax head returning
the value coordinate `u = (∑ j ∈ active, exp (t j) * v j) / Z` and the reference-indicator
coordinate `a = b / Z` satisfies:
1. `b * u / a = ∑ j ∈ active, exp (t j) * v j` (exact unnormalized sum recovery),
2. `1 / 3 ≤ a ≤ 1`, and
3. a perturbation stability bound on `b * u' / a' - b * u / a` for perturbed `(u', a')`.
-/

namespace SoftmaxSums

section Definitions

variable {ι : Type*}

/-- The desired unnormalized weighted sum over active positions: `∑ j ∈ active, exp (t j) * v j`. -/
noncomputable def unnormSum (active : Finset ι) (t v : ι → ℝ) : ℝ :=
  ∑ j ∈ active, Real.exp (t j) * v j

/-- The total softmax weight of active positions: `∑ j ∈ active, exp (t j)`. -/
noncomputable def activeWeight (active : Finset ι) (t : ι → ℝ) : ℝ :=
  ∑ j ∈ active, Real.exp (t j)

/-- The softmax partition function `Z = b + ∑ j ∈ active, exp (t j)`. -/
noncomputable def partitionFn (active : Finset ι) (t : ι → ℝ) (b : ℝ) : ℝ :=
  b + activeWeight active t

/-- The softmax value coordinate `u = (∑ j ∈ active, exp (t j) * v j) / Z`. -/
noncomputable def softmaxValue (active : Finset ι) (t v : ι → ℝ) (b : ℝ) : ℝ :=
  unnormSum active t v / partitionFn active t b

/-- The softmax reference-indicator coordinate `a = b / Z`. -/
noncomputable def softmaxRef (active : Finset ι) (t : ι → ℝ) (b : ℝ) : ℝ :=
  b / partitionFn active t b

end Definitions

section BasicBounds

variable {ι : Type*}

lemma activeWeight_nonneg (active : Finset ι) (t : ι → ℝ) :
    0 ≤ activeWeight active t :=
  Finset.sum_nonneg fun j _ => le_of_lt (Real.exp_pos (t j))

lemma activeWeight_le_card {active : Finset ι} {t : ι → ℝ}
    (ht : ∀ j ∈ active, t j ≤ 0) :
    activeWeight active t ≤ (active.card : ℝ) := by
  calc
    activeWeight active t = ∑ j ∈ active, Real.exp (t j) := rfl
    _ ≤ ∑ _j ∈ active, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact Real.exp_le_one_iff.mpr (ht j hj)
    _ = (active.card : ℝ) := by simp

lemma partitionFn_ge_ref (active : Finset ι) (t : ι → ℝ) (b : ℝ) :
    b ≤ partitionFn active t b := by
  unfold partitionFn
  linarith [activeWeight_nonneg active t]

lemma partitionFn_pos {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    0 < partitionFn active t b :=
  lt_of_lt_of_le hb (partitionFn_ge_ref active t b)

lemma partitionFn_ne_zero {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    partitionFn active t b ≠ 0 :=
  ne_of_gt (partitionFn_pos hb)

lemma partitionFn_le_add_card {active : Finset ι} {t : ι → ℝ} {b : ℝ}
    (ht : ∀ j ∈ active, t j ≤ 0) :
    partitionFn active t b ≤ b + (active.card : ℝ) := by
  unfold partitionFn
  linarith [activeWeight_le_card ht]

lemma softmaxRef_pos {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    0 < softmaxRef active t b :=
  div_pos hb (partitionFn_pos hb)

lemma softmaxRef_le_one {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    softmaxRef active t b ≤ 1 := by
  unfold softmaxRef
  exact (div_le_one (partitionFn_pos hb)).2 (partitionFn_ge_ref active t b)

/-- Lower bound `1 / 3 ≤ a` when `t j ≤ 0` on active positions and `b ≥ N / 3`
where `N = active.card + b`. -/
lemma one_third_le_softmaxRef {active : Finset ι} {t : ι → ℝ} {b N : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b) :
    (1 : ℝ) / 3 ≤ softmaxRef active t b := by
  unfold softmaxRef
  have hZpos : 0 < partitionFn active t b := partitionFn_pos hb
  have hZle : partitionFn active t b ≤ 3 * b := by
    have h1 : partitionFn active t b ≤ b + (active.card : ℝ) := partitionFn_le_add_card ht
    linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hZpos]
  linarith

/-- Combined bounds `1 / 3 ≤ a ≤ 1`. -/
theorem softmaxRef_bounds {active : Finset ι} {t : ι → ℝ} {b N : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b) :
    (1 : ℝ) / 3 ≤ softmaxRef active t b ∧ softmaxRef active t b ≤ 1 :=
  ⟨one_third_le_softmaxRef hb ht hN hfrac, softmaxRef_le_one hb⟩

/-- Exact recovery of the unnormalized sum: `b * u / a = ∑ j ∈ active, exp (t j) * v j`. -/
theorem recover_unnormSum {active : Finset ι} {t v : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    b * softmaxValue active t v b / softmaxRef active t b = unnormSum active t v := by
  unfold softmaxValue softmaxRef
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hZ0 : partitionFn active t b ≠ 0 := partitionFn_ne_zero hb
  field_simp [hb0, hZ0]

end BasicBounds

section PartitionForm

variable {ι : Type*} [DecidableEq ι]

/-- Partition function over the disjoint union `active ∪ ref` when active positions have
logits `t j` and reference positions have logit `0`. -/
lemma partitionFn_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t : ι → ℝ) :
    (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      partitionFn active t (ref.card : ℝ) := by
  rw [Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active, Real.exp (if j ∈ active then t j else 0)) = activeWeight active t := by
    unfold activeWeight
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  have href :
      (∑ j ∈ ref, Real.exp (if j ∈ active then t j else 0)) = (ref.card : ℝ) := by
    have hmem : ∀ j ∈ ref, j ∉ active := fun j hj =>
      Finset.disjoint_right.mp hdisj hj
    calc
      (∑ j ∈ ref, Real.exp (if j ∈ active then t j else 0))
          = ∑ _j ∈ ref, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [hmem j hj]
      _ = (ref.card : ℝ) := by simp
  rw [hact, href, partitionFn, add_comm]

/-- Softmax value coordinate over the disjoint union `active ∪ ref` when reference positions
carry value `0`. -/
lemma softmaxValue_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t v : ι → ℝ) :
    (∑ j ∈ active ∪ ref,
        Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) /
      (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      softmaxValue active t v (ref.card : ℝ) := by
  rw [partitionFn_eq_union_sum hdisj t, Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) =
        unnormSum active t v := by
    unfold unnormSum
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  have href :
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : j ∉ active := Finset.disjoint_right.mp hdisj hj
    simp [hnot]
  rw [hact, href, add_zero, softmaxValue]

/-- Softmax reference-indicator coordinate over the disjoint union `active ∪ ref`. -/
lemma softmaxRef_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t : ι → ℝ) :
    (∑ j ∈ active ∪ ref,
        Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) /
      (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      softmaxRef active t (ref.card : ℝ) := by
  rw [partitionFn_eq_union_sum hdisj t, Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : j ∉ ref := Finset.disjoint_left.mp hdisj hj
    simp [hnot]
  have href :
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) =
        (ref.card : ℝ) := by
    calc
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0))
          = ∑ _j ∈ ref, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hnot : j ∉ active := Finset.disjoint_right.mp hdisj hj
            simp [hj, hnot]
      _ = (ref.card : ℝ) := by simp
  rw [hact, href, zero_add, softmaxRef]

/-- Full split-position theorem: for a disjoint split `active ∪ ref` of `N` positions with
`b = ref.card > 0`, `b ≥ N / 3`, and `t j ≤ 0` on active positions, the softmax head outputs
`u` and `a` satisfy `b * u / a = ∑ j ∈ active, exp (t j) * v j` and `1 / 3 ≤ a ≤ 1`. -/
theorem split_softmax_recovery {active ref : Finset ι} {N : ℕ} {t v : ι → ℝ}
    (hdisj : Disjoint active ref)
    (hcard : (active ∪ ref).card = N)
    (hb : 0 < ref.card)
    (hfrac : (N : ℝ) / 3 ≤ (ref.card : ℝ))
    (ht : ∀ j ∈ active, t j ≤ 0) :
    let b : ℝ := (ref.card : ℝ)
    let Z : ℝ := ∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)
    let u : ℝ :=
      (∑ j ∈ active ∪ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) / Z
    let a : ℝ :=
      (∑ j ∈ active ∪ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) / Z
    b * u / a = unnormSum active t v ∧ (1 : ℝ) / 3 ≤ a ∧ a ≤ 1 := by
  intro b Z u a
  have hb_real : (0 : ℝ) < b := by
    dsimp [b]
    exact_mod_cast hb
  have hu : u = softmaxValue active t v b := softmaxValue_eq_union_sum hdisj t v
  have ha : a = softmaxRef active t b := softmaxRef_eq_union_sum hdisj t
  have hN : (active.card : ℝ) + b = (N : ℝ) := by
    have hsum : active.card + ref.card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hcard]
    dsimp [b]
    exact_mod_cast hsum
  rw [hu, ha]
  refine ⟨recover_unnormSum hb_real, ?_⟩
  exact softmaxRef_bounds hb_real ht hN hfrac

end PartitionForm

section Stability

/-- Exact perturbation identity for the ratio `b * u / a`. -/
lemma ratio_sub_identity {b u a u' a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    b * u' / a' - b * u / a =
      (b * (u' - u) - (b * u / a) * (a' - a)) / a' := by
  field_simp [ha, ha']
  ring

/-- General stability bound for the ratio `b * u' / a'` when `0 ≤ b` and `0 < a'`. -/
theorem ratio_stability {b u a u' a' : ℝ}
    (hb : 0 ≤ b) (ha : a ≠ 0) (ha' : 0 < a') :
    |b * u' / a' - b * u / a| ≤
      (b * |u' - u| + |b * u / a| * |a' - a|) / a' := by
  rw [ratio_sub_identity ha (ne_of_gt ha'), abs_div, abs_of_pos ha']
  refine div_le_div_of_nonneg_right ?_ (le_of_lt ha')
  calc
    |b * (u' - u) - (b * u / a) * (a' - a)|
        ≤ |b * (u' - u)| + |(b * u / a) * (a' - a)| := abs_sub _ _
    _ = b * |u' - u| + |b * u / a| * |a' - a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb]

/-- Stability bound when `1 / 3 ≤ a` and `|a' - a| ≤ ε_a < 1 / 3`. -/
theorem ratio_stability_of_lower_bound {b u a u' a' ε_u ε_a : ℝ}
    (hb : 0 ≤ b)
    (ha : (1 : ℝ) / 3 ≤ a)
    (hu' : |u' - u| ≤ ε_u)
    (ha' : |a' - a| ≤ ε_a)
    (hε : ε_a < (1 : ℝ) / 3) :
    |b * u' / a' - b * u / a| ≤
      (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) := by
  have ha_pos : 0 < a := by linarith
  have hlow_pos : 0 < (1 : ℝ) / 3 - ε_a := by linarith
  have ha'_ge : (1 : ℝ) / 3 - ε_a ≤ a' := by
    have h1 : -(a' - a) ≤ |a' - a| := neg_le_abs (a' - a)
    linarith
  have ha'_pos : 0 < a' := lt_of_lt_of_le hlow_pos ha'_ge
  have hmain := ratio_stability (u := u) (u' := u') hb (ne_of_gt ha_pos) ha'_pos
  have hnum_nonneg : 0 ≤ b * |u' - u| + |b * u / a| * |a' - a| := by
    positivity
  have hnum_le :
      b * |u' - u| + |b * u / a| * |a' - a| ≤ b * ε_u + |b * u / a| * ε_a := by
    have h1 : b * |u' - u| ≤ b * ε_u := mul_le_mul_of_nonneg_left hu' hb
    have h2 : |b * u / a| * |a' - a| ≤ |b * u / a| * ε_a :=
      mul_le_mul_of_nonneg_left ha' (abs_nonneg _)
    linarith
  calc
    |b * u' / a' - b * u / a|
        ≤ (b * |u' - u| + |b * u / a| * |a' - a|) / a' := hmain
    _ ≤ (b * |u' - u| + |b * u / a| * |a' - a|) / ((1 : ℝ) / 3 - ε_a) :=
      div_le_div_of_nonneg_left hnum_nonneg hlow_pos ha'_ge
    _ ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hlow_pos)

/-- Explicit factor-`6` stability corollary when `1 / 3 ≤ a` and `|a' - a| ≤ 1 / 6`. -/
theorem ratio_stability_six {b u a u' a' ε_u ε_a : ℝ}
    (hb : 0 ≤ b)
    (ha : (1 : ℝ) / 3 ≤ a)
    (hu' : |u' - u| ≤ ε_u)
    (ha' : |a' - a| ≤ ε_a)
    (hε : ε_a ≤ (1 : ℝ) / 6) :
    |b * u' / a' - b * u / a| ≤ 6 * (b * ε_u + |b * u / a| * ε_a) := by
  have hε_lt : ε_a < (1 : ℝ) / 3 := by linarith
  have h := ratio_stability_of_lower_bound hb ha hu' ha' hε_lt
  have hnum_nonneg : 0 ≤ b * ε_u + |b * u / a| * ε_a := by
    have hεu : 0 ≤ ε_u := le_trans (abs_nonneg _) hu'
    have hεa : 0 ≤ ε_a := le_trans (abs_nonneg _) ha'
    positivity
  have hdenom : (1 : ℝ) / 6 ≤ (1 : ℝ) / 3 - ε_a := by linarith
  calc
    |b * u' / a' - b * u / a|
        ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) := h
    _ ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 6) :=
      div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hdenom
    _ = 6 * (b * ε_u + |b * u / a| * ε_a) := by ring

/-- Applied stability bound for the recovered unnormalized sum under perturbed softmax outputs. -/
theorem recover_unnormSum_stability {ι : Type*} {active : Finset ι} {t v : ι → ℝ}
    {b N u' a' ε_u ε_a : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b)
    (hu' : |u' - softmaxValue active t v b| ≤ ε_u)
    (ha' : |a' - softmaxRef active t b| ≤ ε_a)
    (hε : ε_a < (1 : ℝ) / 3) :
    |b * u' / a' - unnormSum active t v| ≤
      (b * ε_u + |unnormSum active t v| * ε_a) / ((1 : ℝ) / 3 - ε_a) := by
  have hrec := recover_unnormSum (active := active) (t := t) (v := v) hb
  have ha := one_third_le_softmaxRef hb ht hN hfrac
  have hstab :=
    ratio_stability_of_lower_bound (le_of_lt hb) ha hu' ha' hε
  simpa [hrec] using hstab

end Stability

end SoftmaxSums
