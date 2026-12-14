import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic 2D Leave-One-Out Marks and Clipped-Energy Bound

Formalizes the deterministic finite estimates underlying `sprint/repeated.md` (2) and (4):

1. **2D leave-one-out mark bound**: for any finite set of positions `S` (or `[Fintype I]`)
   and any planar vectors `v : I → ℝ × ℝ`, at most two indices `i` have a direction `u : ℝ × ℝ`
   such that `2 * |dot (v j) u| < |dot (v i) u|` for all `j ≠ i`.
   If all pairwise determinants `det (v x) (v y)` vanish, at most one index is marked.
   Both the plain predicate (`MarkedOn` / `Marked`) and the positive-projection variant
   (`MarkedPosOn` / `MarkedPos`, also equivalent to a signed positive projection) are proved,
   covering empty and singleton index sets with no nonemptiness assumptions.

2. **Deterministic clipped-energy bound**: for any `f : I → ℝ` and finite `S`, the sum over
   indices `i ∈ S` satisfying `(f i) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (f j) ^ 2` of
   `(f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2)` (with Lean's `ℝ` division `x / 0 = 0`) is at most `5`.
   In particular, for any planar vectors `v : I → ℝ × ℝ` and direction `u : ℝ × ℝ`, the same
   leave-one-out energy summed over all unmarked (light) indices is at most `5`.
-/

noncomputable section

namespace PlaneMarks

open Finset

/-- Euclidean dot product on `ℝ × ℝ`. -/
def dot (x u : ℝ × ℝ) : ℝ :=
  x.1 * u.1 + x.2 * u.2

/-- 2D determinant on `ℝ × ℝ`. -/
def det (x y : ℝ × ℝ) : ℝ :=
  x.1 * y.2 - x.2 * y.1

/-- 2D Cramer identity projected along `u`. -/
lemma cramer_dot (x a b u : ℝ × ℝ) :
    dot x u * det a b = det x b * dot a u + det a x * dot b u := by
  unfold dot det
  ring

lemma collinear_dot_fst (x a u : ℝ × ℝ) (h : det x a = 0) :
    dot x u * a.1 = x.1 * dot a u := by
  have h' : x.1 * a.2 = x.2 * a.1 := sub_eq_zero.mp h
  unfold dot
  calc
    (x.1 * u.1 + x.2 * u.2) * a.1 = x.1 * a.1 * u.1 + (x.2 * a.1) * u.2 := by ring
    _ = x.1 * a.1 * u.1 + (x.1 * a.2) * u.2 := by rw [← h']
    _ = x.1 * (a.1 * u.1 + a.2 * u.2) := by ring

lemma collinear_dot_snd (x a u : ℝ × ℝ) (h : det x a = 0) :
    dot x u * a.2 = x.2 * dot a u := by
  have h' : x.1 * a.2 = x.2 * a.1 := sub_eq_zero.mp h
  unfold dot
  calc
    (x.1 * u.1 + x.2 * u.2) * a.2 = (x.1 * a.2) * u.1 + x.2 * a.2 * u.2 := by ring
    _ = (x.2 * a.1) * u.1 + x.2 * a.2 * u.2 := by rw [h']
    _ = x.2 * (a.1 * u.1 + a.2 * u.2) := by ring

lemma abs_dot_mul_l1_of_det_eq_zero (x a u : ℝ × ℝ) (h : det x a = 0) :
    |dot x u| * (|a.1| + |a.2|) = (|x.1| + |x.2|) * |dot a u| := by
  have h1 : |dot x u| * |a.1| = |x.1| * |dot a u| := by
    rw [← abs_mul, ← abs_mul, collinear_dot_fst x a u h]
  have h2 : |dot x u| * |a.2| = |x.2| * |dot a u| := by
    rw [← abs_mul, ← abs_mul, collinear_dot_snd x a u h]
  linarith

/-- If all pairwise determinants vanish on a nonempty finite set `S`, a single vector in `S`
dominates every projection `|dot (v i) u|`. -/
theorem exists_single_dom_of_det_eq_zero {I : Type*} (v : I → ℝ × ℝ) {S : Finset I}
    (hS : S.Nonempty) (hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0) :
    ∃ a ∈ S, ∀ i ∈ S, ∀ u : ℝ × ℝ, |dot (v i) u| ≤ |dot (v a) u| := by
  obtain ⟨a, haS, hmax⟩ := S.exists_max_image (fun x => |(v x).1| + |(v x).2|) hS
  refine ⟨a, haS, fun i hiS u => ?_⟩
  have hnonneg : 0 ≤ |(v a).1| + |(v a).2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hi_le : |(v i).1| + |(v i).2| ≤ 0 := (hmax i hiS).trans (le_of_eq hzero.symm)
    have h1 : (v i).1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v i).1, abs_nonneg (v i).2])
    have h2 : (v i).2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v i).1, abs_nonneg (v i).2])
    simp [dot, h1, h2]
  · have heq := abs_dot_mul_l1_of_det_eq_zero (v i) (v a) u (hdet i hiS a haS)
    have hmul : |dot (v i) u| * (|(v a).1| + |(v a).2|) ≤
        |dot (v a) u| * (|(v a).1| + |(v a).2|) := by
      calc
        |dot (v i) u| * (|(v a).1| + |(v a).2|)
            = (|(v i).1| + |(v i).2|) * |dot (v a) u| := heq
        _ ≤ (|(v a).1| + |(v a).2|) * |dot (v a) u| :=
            mul_le_mul_of_nonneg_right (hmax i hiS) (abs_nonneg _)
        _ = |dot (v a) u| * (|(v a).1| + |(v a).2|) := mul_comm _ _
    exact le_of_mul_le_mul_right hmul hpos

/-- For any nonempty finite set `S` of planar vectors, some pair `a, b ∈ S` dominates every
projection `|dot (v i) u|` by `|dot (v a) u| + |dot (v b) u|`. -/
theorem exists_pair_dom {I : Type*} (v : I → ℝ × ℝ) {S : Finset I} (hS : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, ∀ i ∈ S, ∀ u : ℝ × ℝ, |dot (v i) u| ≤ |dot (v a) u| + |dot (v b) u| := by
  by_cases hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0
  · obtain ⟨a, haS, hdom⟩ := exists_single_dom_of_det_eq_zero v hS hdet
    exact ⟨a, haS, a, haS, fun i hiS u => by linarith [hdom i hiS u, abs_nonneg (dot (v a) u)]⟩
  · push_neg at hdet
    obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := hdet
    have hprod : (S ×ˢ S).Nonempty := hS.product hS
    obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
      (S ×ˢ S).exists_max_image (fun p : I × I => |det (v p.1) (v p.2)|) hprod
    obtain ⟨haS, hbS⟩ := mem_product.mp hab
    have hpos : 0 < |det (v a) (v b)| :=
      lt_of_lt_of_le (abs_pos.mpr hne) (hmax (x₀, y₀) (mem_product.mpr ⟨hx₀, hy₀⟩))
    refine ⟨a, haS, b, hbS, fun i hiS u => ?_⟩
    have hib : |det (v i) (v b)| ≤ |det (v a) (v b)| :=
      hmax (i, b) (mem_product.mpr ⟨hiS, hbS⟩)
    have hai : |det (v a) (v i)| ≤ |det (v a) (v b)| :=
      hmax (a, i) (mem_product.mpr ⟨haS, hiS⟩)
    have hmul : |dot (v i) u| * |det (v a) (v b)| ≤
        (|dot (v a) u| + |dot (v b) u|) * |det (v a) (v b)| := by
      calc
        |dot (v i) u| * |det (v a) (v b)|
            = |dot (v i) u * det (v a) (v b)| := (abs_mul _ _).symm
        _ = |det (v i) (v b) * dot (v a) u + det (v a) (v i) * dot (v b) u| := by
            rw [cramer_dot]
        _ ≤ |det (v i) (v b) * dot (v a) u| + |det (v a) (v i) * dot (v b) u| :=
            abs_add_le _ _
        _ = |det (v i) (v b)| * |dot (v a) u| + |det (v a) (v i)| * |dot (v b) u| := by
            rw [abs_mul, abs_mul]
        _ ≤ |det (v a) (v b)| * |dot (v a) u| + |det (v a) (v b)| * |dot (v b) u| :=
            add_le_add (mul_le_mul_of_nonneg_right hib (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hai (abs_nonneg _))
        _ = (|dot (v a) u| + |dot (v b) u|) * |det (v a) (v b)| := by ring
    exact le_of_mul_le_mul_right hmul hpos

/-- `i` is marked within `S` if some direction `u` satisfies `2 * |v j ⋅ u| < |v i ⋅ u|`
for every `j ∈ S` with `j ≠ i`. -/
def MarkedOn {I : Type*} (v : I → ℝ × ℝ) (S : Finset I) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, ∀ j ∈ S, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

/-- Positive-projection variant of `MarkedOn`, also requiring `0 < |v i ⋅ u|`. -/
def MarkedPosOn {I : Type*} (v : I → ℝ × ℝ) (S : Finset I) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, 0 < |dot (v i) u| ∧ ∀ j ∈ S, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

/-- Leave-one-out mark predicate on a full index type `I`. -/
def Marked {I : Type*} (v : I → ℝ × ℝ) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, ∀ j : I, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

/-- Positive-projection leave-one-out mark predicate on a full index type `I`. -/
def MarkedPos {I : Type*} (v : I → ℝ × ℝ) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, 0 < |dot (v i) u| ∧ ∀ j : I, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

lemma markedPosOn_imp_markedOn {I : Type*} {v : I → ℝ × ℝ} {S : Finset I} {i : I}
    (h : MarkedPosOn v S i) : MarkedOn v S i :=
  let ⟨u, _, hu⟩ := h; ⟨u, hu⟩

lemma markedPos_imp_marked {I : Type*} {v : I → ℝ × ℝ} {i : I}
    (h : MarkedPos v i) : Marked v i :=
  let ⟨u, _, hu⟩ := h; ⟨u, hu⟩

lemma markedOn_iff_markedPosOn_of_exists_ne {I : Type*} {v : I → ℝ × ℝ} {S : Finset I} {i : I}
    (hne : ∃ j ∈ S, j ≠ i) : MarkedOn v S i ↔ MarkedPosOn v S i := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨j, hjS, hji⟩ := hne
    have hpos : 0 < |dot (v i) u| := by linarith [hu j hjS hji, abs_nonneg (dot (v j) u)]
    exact ⟨u, hpos, hu⟩
  · exact markedPosOn_imp_markedOn

lemma markedPosOn_iff_signed {I : Type*} (v : I → ℝ × ℝ) (S : Finset I) (i : I) :
    MarkedPosOn v S i ↔
      ∃ u : ℝ × ℝ, 0 < dot (v i) u ∧ ∀ j ∈ S, j ≠ i → 2 * |dot (v j) u| < dot (v i) u := by
  constructor
  · rintro ⟨u, hpos, hu⟩
    rcases lt_trichotomy (dot (v i) u) 0 with hneg | hzero | hgt
    · refine ⟨(-u.1, -u.2), ?_, ?_⟩
      · have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        linarith
      · intro j hjS hji
        have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        have h2 : dot (v j) (-u.1, -u.2) = -dot (v j) u := by unfold dot; ring
        rw [h1, h2, abs_neg]
        have habs := hu j hjS hji
        rw [abs_of_neg hneg] at habs
        exact habs
    · simp [hzero] at hpos
    · refine ⟨u, hgt, fun j hjS hji => ?_⟩
      have habs := hu j hjS hji
      rw [abs_of_pos hgt] at habs
      exact habs
  · rintro ⟨u, hpos, hu⟩
    refine ⟨u, by rwa [abs_of_pos hpos], fun j hjS hji => ?_⟩
    rw [abs_of_pos hpos]
    exact hu j hjS hji

lemma markedPos_iff_signed {I : Type*} (v : I → ℝ × ℝ) (i : I) :
    MarkedPos v i ↔
      ∃ u : ℝ × ℝ, 0 < dot (v i) u ∧ ∀ j : I, j ≠ i → 2 * |dot (v j) u| < dot (v i) u := by
  constructor
  · rintro ⟨u, hpos, hu⟩
    rcases lt_trichotomy (dot (v i) u) 0 with hneg | hzero | hgt
    · refine ⟨(-u.1, -u.2), ?_, ?_⟩
      · have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        linarith
      · intro j hji
        have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        have h2 : dot (v j) (-u.1, -u.2) = -dot (v j) u := by unfold dot; ring
        rw [h1, h2, abs_neg]
        have habs := hu j hji
        rw [abs_of_neg hneg] at habs
        exact habs
    · simp [hzero] at hpos
    · refine ⟨u, hgt, fun j hji => ?_⟩
      have habs := hu j hji
      rw [abs_of_pos hgt] at habs
      exact habs
  · rintro ⟨u, hpos, hu⟩
    refine ⟨u, by rwa [abs_of_pos hpos], fun j hji => ?_⟩
    rw [abs_of_pos hpos]
    exact hu j hji

lemma marked_iff_markedOn_univ {I : Type*} [Fintype I] (v : I → ℝ × ℝ) (i : I) :
    Marked v i ↔ MarkedOn v Finset.univ i := by
  simp [Marked, MarkedOn]

lemma markedPos_iff_markedPosOn_univ {I : Type*} [Fintype I] (v : I → ℝ × ℝ) (i : I) :
    MarkedPos v i ↔ MarkedPosOn v Finset.univ i := by
  simp [MarkedPos, MarkedPosOn]

/-- Collinear (zero-determinant) leave-one-out bound on a `Finset`: at most `1` marked index. -/
theorem card_markedOn_le_one_of_det_eq_zero {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedOn v S)]
    (hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0) :
    (S.filter (MarkedOn v S)).card ≤ 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨a, haS, hdom⟩ := exists_single_dom_of_det_eq_zero v hS hdet
    have hsub : S.filter (MarkedOn v S) ⊆ {a} := by
      intro i hi
      obtain ⟨hiS, u, hu⟩ := mem_filter.mp hi
      rw [mem_singleton]
      by_contra hia
      have h1 : 2 * |dot (v a) u| < |dot (v i) u| := hu a haS (Ne.symm hia)
      have h2 : |dot (v i) u| ≤ |dot (v a) u| := hdom i hiS u
      linarith [abs_nonneg (dot (v a) u)]
    exact (card_le_card hsub).trans (by simp)

/-- Deterministic 2D leave-one-out mark bound on any finite set `S` (including empty and
singleton): at most `2` indices in `S` are marked. -/
theorem card_markedOn_le_two {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedOn v S)] :
    (S.filter (MarkedOn v S)).card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨a, haS, b, hbS, hdom⟩ := exists_pair_dom v hS
    have hsub : S.filter (MarkedOn v S) ⊆ {a, b} := by
      intro i hi
      obtain ⟨hiS, u, hu⟩ := mem_filter.mp hi
      rw [mem_insert, mem_singleton]
      by_contra hnot
      push_neg at hnot
      have h1 : 2 * |dot (v a) u| < |dot (v i) u| := hu a haS (Ne.symm hnot.1)
      have h2 : 2 * |dot (v b) u| < |dot (v i) u| := hu b hbS (Ne.symm hnot.2)
      have h3 : |dot (v i) u| ≤ |dot (v a) u| + |dot (v b) u| := hdom i hiS u
      linarith
    exact (card_le_card hsub).trans card_le_two

/-- Positive-projection collinear bound on a `Finset`: at most `1` marked index. -/
theorem card_markedPosOn_le_one_of_det_eq_zero {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedPosOn v S)]
    (hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0) :
    (S.filter (MarkedPosOn v S)).card ≤ 1 := by
  classical
  have hsub : S.filter (MarkedPosOn v S) ⊆ S.filter (MarkedOn v S) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPosOn_imp_markedOn hm⟩
  exact (card_le_card hsub).trans (card_markedOn_le_one_of_det_eq_zero v S hdet)

/-- Positive-projection 2D leave-one-out bound on a `Finset`: at most `2` marked indices. -/
theorem card_markedPosOn_le_two {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedPosOn v S)] :
    (S.filter (MarkedPosOn v S)).card ≤ 2 := by
  classical
  have hsub : S.filter (MarkedPosOn v S) ⊆ S.filter (MarkedOn v S) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPosOn_imp_markedOn hm⟩
  exact (card_le_card hsub).trans (card_markedOn_le_two v S)

/-- Collinear leave-one-out bound on a `Fintype I`: at most `1` marked index. -/
theorem card_marked_le_one_of_det_eq_zero {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (Marked v)]
    (hdet : ∀ x y : I, det (v x) (v y) = 0) :
    (Finset.univ.filter (Marked v)).card ≤ 1 := by
  classical
  have heq : Finset.univ.filter (Marked v) = Finset.univ.filter (MarkedOn v Finset.univ) := by
    ext i
    simp [marked_iff_markedOn_univ]
  rw [heq]
  exact card_markedOn_le_one_of_det_eq_zero v Finset.univ (fun x _ y _ => hdet x y)

/-- Deterministic 2D leave-one-out mark bound on any `Fintype I` (including empty and
singleton): at most `2` indices are marked. -/
theorem card_marked_le_two {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (Marked v)] :
    (Finset.univ.filter (Marked v)).card ≤ 2 := by
  classical
  have heq : Finset.univ.filter (Marked v) = Finset.univ.filter (MarkedOn v Finset.univ) := by
    ext i
    simp [marked_iff_markedOn_univ]
  rw [heq]
  exact card_markedOn_le_two v Finset.univ

/-- Positive-projection collinear bound on a `Fintype I`: at most `1` marked index. -/
theorem card_markedPos_le_one_of_det_eq_zero {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (MarkedPos v)]
    (hdet : ∀ x y : I, det (v x) (v y) = 0) :
    (Finset.univ.filter (MarkedPos v)).card ≤ 1 := by
  classical
  have hsub : Finset.univ.filter (MarkedPos v) ⊆ Finset.univ.filter (Marked v) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPos_imp_marked hm⟩
  exact (card_le_card hsub).trans (card_marked_le_one_of_det_eq_zero v hdet)

/-- Positive-projection 2D leave-one-out bound on a `Fintype I`: at most `2` marked indices. -/
theorem card_markedPos_le_two {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (MarkedPos v)] :
    (Finset.univ.filter (MarkedPos v)).card ≤ 2 := by
  classical
  have hsub : Finset.univ.filter (MarkedPos v) ⊆ Finset.univ.filter (Marked v) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPos_imp_marked hm⟩
  exact (card_le_card hsub).trans (card_marked_le_two v)

/-! ## Deterministic Clipped-Energy Analog (`sprint/repeated.md` (4)) -/

/-- Pointwise clipped-energy comparison with `ℝ` division (`x / 0 = 0`):
if `0 ≤ a ≤ c * b` with `0 ≤ b` and `0 ≤ c`, then `a / b ≤ (c + 1) * (a / (b + a))`. -/
lemma div_le_mul_div_add_of_le_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ c * b) : a / b ≤ (c + 1) * (a / (b + a)) := by
  rcases hb.eq_or_lt with rfl | hbpos
  · simp only [div_zero]
    exact mul_nonneg (by linarith) (div_nonneg ha (by linarith))
  · have hsum : 0 < b + a := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hbpos hsum]
    have hba : b + a ≤ (c + 1) * b := by linarith
    calc
      a * (b + a) ≤ a * ((c + 1) * b) := mul_le_mul_of_nonneg_left hba ha
      _ = (c + 1) * a * b := by ring

/-- General deterministic clipped-energy bound on a `Finset`: summing `(f i) ^ 2 / D_i`
over indices `i ∈ S` with `(f i) ^ 2 ≤ c * D_i` (where `D_i = ∑ j ∈ S.erase i, (f j) ^ 2`)
gives at most `c + 1`. -/
theorem clipped_energy_sum_le_of_nonneg {I : Type*} [DecidableEq I] (f : I → ℝ) (S : Finset I)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ c * ∑ j ∈ S.erase i, (f j) ^ 2),
      (f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2) ≤ c + 1 := by
  let T : ℝ := ∑ j ∈ S, (f j) ^ 2
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  calc
    ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ c * ∑ j ∈ S.erase i, (f j) ^ 2),
        (f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2)
      ≤ ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ c * ∑ j ∈ S.erase i, (f j) ^ 2),
          (c + 1) * ((f i) ^ 2 / T) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hiS, hclip⟩ := mem_filter.mp hi
        have hD : 0 ≤ ∑ j ∈ S.erase i, (f j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have hadd : ∑ j ∈ S.erase i, (f j) ^ 2 + (f i) ^ 2 = T :=
          sum_erase_add S (fun j => (f j) ^ 2) hiS
        simpa only [hadd] using div_le_mul_div_add_of_le_mul (sq_nonneg (f i)) hD hc hclip
    _ ≤ ∑ i ∈ S, (c + 1) * ((f i) ^ 2 / T) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => ?_)
        exact mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) hT)
    _ = (c + 1) * (T / T) := by
        rw [← mul_sum]
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul]
    _ ≤ c + 1 := by
        rcases hT.eq_or_lt with hzero | hpos
        · rw [← hzero, div_zero, mul_zero]
          linarith
        · rw [div_self (ne_of_gt hpos), mul_one]

/-- Deterministic clipped-energy bound (`c = 4`, upper bound `5`) on any `Finset S`. -/
theorem clipped_energy_sum_le_five {I : Type*} [DecidableEq I] (f : I → ℝ) (S : Finset I) :
    ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (f j) ^ 2),
      (f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2) ≤ 5 := by
  have h := clipped_energy_sum_le_of_nonneg f S (c := 4) (by linarith)
  linarith

/-- Deterministic clipped-energy bound (`c = 4`, upper bound `5`) on a `Fintype I`. -/
theorem clipped_energy_univ_le_five {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => (f i) ^ 2 ≤ 4 * ∑ j ∈ Finset.univ.erase i, (f j) ^ 2),
      (f i) ^ 2 / (∑ j ∈ Finset.univ.erase i, (f j) ^ 2) ≤ 5 :=
  clipped_energy_sum_le_five f Finset.univ

/-- Any unmarked (light) index `i ∈ S` satisfies the factor-`4` clipped-energy condition along
every direction `u : ℝ × ℝ`. -/
lemma sq_dot_le_four_mul_erase_of_not_markedPosOn {I : Type*} [DecidableEq I]
    (v : I → ℝ × ℝ) (S : Finset I) {i : I}
    (hlight : ¬ MarkedPosOn v S i) (u : ℝ × ℝ) :
    (dot (v i) u) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (dot (v j) u) ^ 2 := by
  unfold MarkedPosOn at hlight
  push_neg at hlight
  rcases (abs_nonneg (dot (v i) u)).eq_or_lt with hzero | hpos
  · have hdot : dot (v i) u = 0 := abs_eq_zero.mp hzero.symm
    rw [hdot]
    have hsum : 0 ≤ ∑ j ∈ S.erase i, (dot (v j) u) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · obtain ⟨j, hjS, hji, hle⟩ := hlight u hpos
    have hsq : (dot (v i) u) ^ 2 ≤ 4 * (dot (v j) u) ^ 2 := by
      have h1 : |dot (v i) u| ^ 2 ≤ (2 * |dot (v j) u|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
      have h2 : (dot (v i) u) ^ 2 ≤ 2 ^ 2 * (dot (v j) u) ^ 2 := by
        simpa [sq_abs, mul_pow] using h1
      linarith
    have hmem : j ∈ S.erase i := mem_erase.mpr ⟨hji, hjS⟩
    have hsingle : (dot (v j) u) ^ 2 ≤ ∑ k ∈ S.erase i, (dot (v k) u) ^ 2 :=
      single_le_sum (fun k _ => sq_nonneg (dot (v k) u)) hmem
    linarith

/-- Leave-one-out energy summed over all light (unmarked under `MarkedPosOn`) indices in `S`
along any direction `u` is at most `5`. -/
theorem light_energy_sum_le_five {I : Type*} [DecidableEq I] (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (fun i => ¬ MarkedPosOn v S i)] (u : ℝ × ℝ) :
    ∑ i ∈ S.filter (fun i => ¬ MarkedPosOn v S i),
      (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  have hsub : S.filter (fun i => ¬ MarkedPosOn v S i) ⊆
      S.filter (fun i => (dot (v i) u) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (dot (v j) u) ^ 2) := by
    intro i hi
    obtain ⟨hiS, hlight⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, sq_dot_le_four_mul_erase_of_not_markedPosOn v S hlight u⟩
  calc
    ∑ i ∈ S.filter (fun i => ¬ MarkedPosOn v S i),
        (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2)
      ≤ ∑ i ∈ S.filter (fun i => (dot (v i) u) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (dot (v j) u) ^ 2),
          (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        exact div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 5 := clipped_energy_sum_le_five (fun i => dot (v i) u) S

/-- Leave-one-out energy summed over all light (unmarked under `MarkedPos`) indices in a
`Fintype I` along any direction `u` is at most `5`. -/
theorem light_energy_univ_le_five {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ × ℝ)
    [DecidablePred (fun i => ¬ MarkedPos v i)] (u : ℝ × ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ MarkedPos v i),
      (dot (v i) u) ^ 2 / (∑ j ∈ Finset.univ.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  classical
  have heq : Finset.univ.filter (fun i => ¬ MarkedPos v i) =
      Finset.univ.filter (fun i => ¬ MarkedPosOn v Finset.univ i) := by
    ext i
    simp [markedPos_iff_markedPosOn_univ]
  rw [heq]
  exact light_energy_sum_le_five v Finset.univ u

/-- Leave-one-out energy summed over all unmarked (under `MarkedOn`) indices in `S` along any
direction `u` is at most `5`. -/
theorem light_energy_sum_of_not_markedOn_le_five {I : Type*} [DecidableEq I] (v : I → ℝ × ℝ)
    (S : Finset I) [DecidablePred (fun i => ¬ MarkedOn v S i)] (u : ℝ × ℝ) :
    ∑ i ∈ S.filter (fun i => ¬ MarkedOn v S i),
      (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  classical
  have hsub : S.filter (fun i => ¬ MarkedOn v S i) ⊆ S.filter (fun i => ¬ MarkedPosOn v S i) := by
    intro i hi
    obtain ⟨hiS, hnot⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, fun hpos => hnot (markedPosOn_imp_markedOn hpos)⟩
  calc
    ∑ i ∈ S.filter (fun i => ¬ MarkedOn v S i),
        (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2)
      ≤ ∑ i ∈ S.filter (fun i => ¬ MarkedPosOn v S i),
          (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        exact div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 5 := light_energy_sum_le_five v S u

/-- Leave-one-out energy summed over all unmarked (under `Marked`) indices in a `Fintype I`
along any direction `u` is at most `5`. -/
theorem light_energy_univ_of_not_marked_le_five {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ × ℝ) [DecidablePred (fun i => ¬ Marked v i)] (u : ℝ × ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ Marked v i),
      (dot (v i) u) ^ 2 / (∑ j ∈ Finset.univ.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  classical
  have heq : Finset.univ.filter (fun i => ¬ Marked v i) =
      Finset.univ.filter (fun i => ¬ MarkedOn v Finset.univ i) := by
    ext i
    simp [marked_iff_markedOn_univ]
  rw [heq]
  exact light_energy_sum_of_not_markedOn_le_five v Finset.univ u

end PlaneMarks
