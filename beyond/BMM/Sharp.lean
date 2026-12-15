import Six
import Coloring

/-!
# Sharp `3 d` Row/Column Maxima and `4 d²` Frobenius-Squared Bounds

For any isolated bilinear form `Isolated z C` (and in particular for a paired
checkerboard `paired e A` from `UniqueThreshold z A`), where `d` is the value
at any matching anchor `k₀` (in particular `minAnchor z C`), we prove the sharp
bounds:
* `∑ x, rowMax (offMatching z C) x < 3 * d` (hence `≤ 3 * d`),
* `∑ y, rowMax (offMatching z C ∘ Prod.swap) y < 3 * d` (hence `≤ 3 * d`),
* `∑ p, interiorMat z k₀ C p ^ 2 < 3 * d ^ 2`,
* `∑ p, offMatching z C p ^ 2 < 4 * d ^ 2` (hence `≤ 4 * d ^ 2`).

Proof overview:
1. For any non-anchor row subset `R` and ternary column vector `b` avoiding `y₀`
   and all matching partners of `R`, minimizing row signs gives
   `∑ x ∈ R, |C (x, y₀) + ∑ y, C (x, y) * b y| < C (x₀, y₀) + ∑ y, C (x₀, y) * b y`.
2. Fix a maximizing off-matching column selector `f` (with `¬ isMatching z (x, f x)`
   for `x ≠ x₀`). Draw an arrow from each non-anchor row `x` to the non-anchor
   matching inverse of `f x`, if any. By `exists_sharp_coloring`, 3-color the
   non-anchor rows so the matching inverse `u` of `c = f x₀` avoids color `2`,
   every color-`2` row has an outgoing arrow not pointing to `u`, and arrows
   connect distinct colors.
3. Apply the signed strip bound separately to colors `0`, `1`, and `2` using
   eligible columns; fix column `c`'s sign opposite to `C (x₀, c)` only in
   color `2`. Averaging and summing yields `< 3 d`. Transpose for columns.
4. Every row `x` (interior or anchor) satisfies `∑ y ≠ y₀, |E (x, y)| < d`,
   so `∑ x, ∑ y ≠ y₀, E (x, y)² ≤ d * ∑ x, rowMax E x < 3 d²`. Adding the
   anchor column `∑ x ≠ x₀, C (x, y₀)² < d²` gives `∑ E² < 4 d²`.
-/

noncomputable section
namespace Simultaneous
open Finset
open scoped BigOperators

section SharpHelpers

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

lemma expect_signing_sum (S : Finset Y) (w : Y → ℝ) :
    (𝔼 t : Y → Bool, ∑ y : Y, w y * signing S t y) = 0 := by
  rw [expect_sum_comm]
  refine sum_eq_zero (fun y _ => ?_)
  by_cases hy : y ∈ S
  · have h : (fun t : Y → Bool => w y * signing S t y) = fun t => w y * sg t y := by
      funext t; simp [signing, hy]
    rw [h, ← mul_expect, expect_sg, mul_zero]
  · simp [signing, hy]

lemma abs_le_expect_const_add_signing (a₀ : ℝ) (S : Finset Y) (w : Y → ℝ) :
    |a₀| ≤ 𝔼 t : Y → Bool, |a₀ + ∑ y : Y, w y * signing S t y| := by
  have hmean : (𝔼 t : Y → Bool, (a₀ + ∑ y : Y, w y * signing S t y)) = a₀ := by
    rw [expect_add_distrib, Fintype.expect_const, expect_signing_sum, add_zero]
  calc |a₀|
      = |𝔼 t : Y → Bool, (a₀ + ∑ y : Y, w y * signing S t y)| := by rw [hmean]
    _ ≤ 𝔼 t : Y → Bool, |a₀ + ∑ y : Y, w y * signing S t y| := abs_expect_le _ _

lemma sum_signing_flipBit (S : Finset Y) (w : Y → ℝ) {y₀ : Y} (hy₀ : y₀ ∈ S) (t : Y → Bool) :
    (∑ y : Y, w y * signing S t y) - (∑ y : Y, w y * signing S (flipBit y₀ t) y) =
      2 * w y₀ * sg t y₀ := by
  rw [← sum_sub_distrib, sum_eq_single y₀]
  · simp only [signing, if_pos hy₀, sg_flip, ↓reduceIte]
    ring
  · intro y _ hy
    by_cases hyS : y ∈ S
    · simp only [signing, if_pos hyS, sg_flip, if_neg hy, sub_self]
    · simp only [signing, if_neg hyS, mul_zero, sub_self]
  · simp

lemma abs_coeff_le_expect_const_add_signing (a₀ : ℝ) (S : Finset Y) (w : Y → ℝ)
    {y₀ : Y} (hy₀ : y₀ ∈ S) :
    |w y₀| ≤ 𝔼 t : Y → Bool, |a₀ + ∑ y : Y, w y * signing S t y| := by
  have hpoint (t : Y → Bool) :
      2 * |w y₀| ≤
        |a₀ + ∑ y : Y, w y * signing S t y| +
        |a₀ + ∑ y : Y, w y * signing S (flipBit y₀ t) y| := by
    have hsub :
        (a₀ + ∑ y : Y, w y * signing S t y) -
          (a₀ + ∑ y : Y, w y * signing S (flipBit y₀ t) y) =
          2 * w y₀ * sg t y₀ := by
      have hf := sum_signing_flipBit S w hy₀ t
      linarith
    calc 2 * |w y₀|
        = |2 * w y₀ * sg t y₀| := by
          rw [abs_mul, abs_mul, sg_abs, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = |(a₀ + ∑ y : Y, w y * signing S t y) -
            (a₀ + ∑ y : Y, w y * signing S (flipBit y₀ t) y)| := by rw [hsub]
      _ ≤ |a₀ + ∑ y : Y, w y * signing S t y| +
            |a₀ + ∑ y : Y, w y * signing S (flipBit y₀ t) y| := abs_sub _ _
  have hexp := expect_le_expect (s := univ) (fun t _ => hpoint t)
  rw [Fintype.expect_const, expect_add_distrib,
    sym_expect y₀ (fun t => |a₀ + ∑ y : Y, w y * signing S t y|)] at hexp
  linarith

omit [Fintype Y] [DecidableEq Y] in
lemma ternary_add_of_disjoint {b₀ b₁ : Y → ℝ} (h₀ : ternary b₀) (h₁ : ternary b₁)
    (hdisj : ∀ y, b₀ y = 0 ∨ b₁ y = 0) : ternary (b₀ + b₁) := by
  intro y
  rcases hdisj y with h | h
  · simpa [Pi.add_apply, h] using h₁ y
  · simpa [Pi.add_apply, h] using h₀ y

lemma expect_lt_expect_of_forall_lt {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} (h : ∀ a, f a < g a) :
    (𝔼 a : α, f a) < 𝔼 a : α, g a := by
  rw [← sub_pos, ← expect_sub_distrib]
  exact expect_pos (fun a _ => sub_pos.mpr (h a)) univ_nonempty

end SharpHelpers

section SharpBounds

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Minimizing row signs on a non-anchor row subset `R` against a ternary column vector `b`
avoiding `right z k₀` and all matching partners of `R`. -/
theorem Isolated.row_abs_sum_lt {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) (R : Finset (I × K)) (hx₀ : left z k₀ ∉ R)
    (b : J × K → ℝ) (hb : ternary b) (hby₀ : b (right z k₀) = 0)
    (hdisj : ∀ l : K, left z l ∈ R → b (right z l) = 0) :
    ∑ x ∈ R, |C (x, right z k₀) + ∑ y, C (x, y) * b y| <
      C (left z k₀, right z k₀) + ∑ y, C (left z k₀, y) * b y := by
  let x₀ := left z k₀
  let y₀ := right z k₀
  let v : I × K → ℝ := fun x => C (x, y₀) + ∑ y, C (x, y) * b y
  let a : I × K → ℝ := fun x => if x ∈ R then (if 0 ≤ v x then -1 else 1) else 0
  have ha : ternary a := by
    intro x; unfold a; split
    · split <;> simp
    · simp
  have hax₀ : a x₀ = 0 := by simp [a, x₀, hx₀]
  have h0 : ∀ l : K, a (left z l) = 0 ∨ b (right z l) = 0 := by
    intro l
    by_cases hl : left z l ∈ R
    · exact Or.inr (hdisj l hl)
    · exact Or.inl (by simp [a, hl])
  have hpos := h.augment k₀ a b ha hb hax₀ hby₀ h0
  have hrow (x : I × K) :
      (∑ y : J × K, (a + spike x₀) x * (b + spike y₀) y * C (x, y)) =
        (a + spike x₀) x * v x := by
    have hinner : (∑ y : J × K, (b + spike y₀) y * C (x, y)) = v x := by
      simp only [Pi.add_apply, add_mul, sum_add_distrib, spike, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, ↓reduceIte, v]
      rw [add_comm]
      congr 1
      exact sum_congr rfl (fun y _ => mul_comm _ _)
    rw [← hinner, mul_sum]
    refine sum_congr rfl (fun y _ => ?_)
    ring
  have hmix :
      mixed C (a + spike x₀) (b + spike y₀) = v x₀ - ∑ x ∈ R, |v x| := by
    unfold mixed
    simp_rw [hrow]
    simp only [Pi.add_apply, add_mul, sum_add_distrib, spike, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    have hsumR : (∑ x : I × K, a x * v x) = - ∑ x ∈ R, |v x| := by
      rw [← sum_neg_distrib]
      have hfilt : (∑ x : I × K, a x * v x) = ∑ x ∈ R, a x * v x := by
        rw [← sum_subset (subset_univ R)]
        intro x _ hxR
        simp [a, hxR]
      rw [hfilt]
      refine sum_congr rfl (fun x hxR => ?_)
      simp only [a, if_pos hxR]
      split
      · rename_i hge
        rw [neg_one_mul, abs_of_nonneg hge]
      · rename_i hlt
        rw [one_mul, abs_of_neg (lt_of_not_ge hlt), neg_neg]
    rw [hsumR]
    ring
  rw [hmix] at hpos
  dsimp only [v, x₀, y₀] at hpos
  linarith

/-- Expectation form of `Isolated.row_abs_sum_lt` with a fixed ternary vector `b₀`
plus uniform random signs on a disjoint column subset `S`. -/
theorem Isolated.expect_row_abs_sum_lt {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) (R : Finset (I × K)) (hx₀ : left z k₀ ∉ R)
    (b₀ : J × K → ℝ) (hb₀ : ternary b₀) (hb₀y₀ : b₀ (right z k₀) = 0)
    (S : Finset (J × K)) (hy₀S : right z k₀ ∉ S) (hSb₀ : ∀ y ∈ S, b₀ y = 0)
    (hdisj : ∀ l : K, left z l ∈ R → b₀ (right z l) = 0 ∧ right z l ∉ S) :
    ∑ x ∈ R, 𝔼 t : (J × K) → Bool,
        |C (x, right z k₀) + (∑ y, C (x, y) * b₀ y) + ∑ y, C (x, y) * signing S t y| <
      C (left z k₀, right z k₀) + ∑ y, C (left z k₀, y) * b₀ y := by
  have hpoint (t : (J × K) → Bool) :
      (∑ x ∈ R, |C (x, right z k₀) + (∑ y, C (x, y) * b₀ y) +
          ∑ y, C (x, y) * signing S t y|) <
        C (left z k₀, right z k₀) + (∑ y, C (left z k₀, y) * b₀ y) +
          ∑ y, C (left z k₀, y) * signing S t y := by
    have hb : ternary (b₀ + signing S t) := by
      refine ternary_add_of_disjoint hb₀ (ternary_signing S t) (fun y => ?_)
      by_cases hy : y ∈ S
      · exact Or.inl (hSb₀ y hy)
      · exact Or.inr (by simp [signing, hy])
    have hby₀ : (b₀ + signing S t) (right z k₀) = 0 := by
      simp [Pi.add_apply, hb₀y₀, signing, hy₀S]
    have hdisj' : ∀ l : K, left z l ∈ R → (b₀ + signing S t) (right z l) = 0 := by
      intro l hl
      obtain ⟨h1, h2⟩ := hdisj l hl
      simp [Pi.add_apply, h1, signing, h2]
    have hlt := h.row_abs_sum_lt k₀ R hx₀ (b₀ + signing S t) hb hby₀ hdisj'
    have hsum_add (x : I × K) :
        (∑ y, C (x, y) * (b₀ + signing S t) y) =
          (∑ y, C (x, y) * b₀ y) + ∑ y, C (x, y) * signing S t y := by
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
    simpa only [hsum_add, add_assoc] using hlt
  have hexp := expect_lt_expect_of_forall_lt hpoint
  rw [expect_sum_comm] at hexp
  have hrhs :
      (𝔼 t : (J × K) → Bool,
        (C (left z k₀, right z k₀) + (∑ y, C (left z k₀, y) * b₀ y) +
          ∑ y, C (left z k₀, y) * signing S t y)) =
        C (left z k₀, right z k₀) + ∑ y, C (left z k₀, y) * b₀ y := by
    rw [expect_add_distrib, Fintype.expect_const, expect_signing_sum, add_zero]
  rwa [hrhs] at hexp

/-- Matching inverse of a column `y` outside the anchor pair `(left z k₀, right z k₀)`. -/
def matchInv (z : I × J) (k₀ : K) (y : J × K) : Option (I × K) :=
  if y.1 = z.2 ∧ y.2 ≠ k₀ then some (z.1, y.2) else none

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] in
lemma matchInv_right_anchor (z : I × J) (k₀ : K) :
    matchInv z k₀ (right z k₀) = none := by
  simp [matchInv, right]

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] in
lemma matchInv_eq_some_iff (z : I × J) (k₀ : K) (x : I × K) (y : J × K) :
    matchInv z k₀ y = some x ↔ x ≠ left z k₀ ∧ isMatching z (x, y) := by
  constructor
  · intro h
    unfold matchInv at h
    split at h
    · rename_i hy
      have hx : x = (z.1, y.2) := (Option.some.inj h).symm
      subst hx
      refine ⟨?_, rfl, hy.1, rfl⟩
      intro heq
      exact hy.2 (congrArg Prod.snd heq)
    · cases h
  · rintro ⟨hx, h1, h2, h3⟩
    have hy2 : y.2 ≠ k₀ := by
      intro hk
      exact hx (Prod.ext h1 (h3.trans hk))
    unfold matchInv
    rw [if_pos ⟨h2, hy2⟩]
    exact congrArg some (Prod.ext h1.symm h3.symm)

omit [Fintype I] in
/-- There exists a row-maximum selector for `offMatching z C` that never selects
the matched partner on any non-anchor row. -/
lemma exists_offMatching_selector (z : I × J) (k₀ : K) (C : (I × K) × (J × K) → ℝ) :
    ∃ f : I × K → J × K,
      (∀ x, |offMatching z C (x, f x)| = rowMax (offMatching z C) x) ∧
      (∀ x, x ≠ left z k₀ → ¬ isMatching z (x, f x)) := by
  have hY : (univ : Finset (J × K)).Nonempty := ⟨right z k₀, mem_univ _⟩
  have hex (x : I × K) :
      ∃ y : J × K,
        |offMatching z C (x, y)| = rowMax (offMatching z C) x ∧
        (x ≠ left z k₀ → ¬ isMatching z (x, y)) := by
    by_cases h0 : rowMax (offMatching z C) x = 0
    · refine ⟨right z k₀, ?_, fun hx => not_isMatching_right_anchor z k₀ hx⟩
      have hle : |offMatching z C (x, right z k₀)| ≤ 0 := by
        rw [← h0]; exact abs_le_rowMax (offMatching z C) x (right z k₀)
      linarith [abs_nonneg (offMatching z C (x, right z k₀))]
    · obtain ⟨y, hy⟩ := exists_rowMax_attained hY (offMatching z C) x
      refine ⟨y, hy, fun _ hm => ?_⟩
      simp only [offMatching, if_pos hm, abs_zero] at hy
      exact h0 hy.symm
  choose f hf1 hf2 using hex
  exact ⟨f, hf1, hf2⟩

/-- Partition of a `Finset` sum into three fibers of a `Fin 3` coloring. -/
lemma sum_fin3_fibers {α : Type*} [DecidableEq α] (V : Finset α) (χ : α → Fin 3) (g : α → ℝ) :
    (∑ x ∈ V.filter (fun x => χ x = 0), g x) +
    (∑ x ∈ V.filter (fun x => χ x = 1), g x) +
    (∑ x ∈ V.filter (fun x => χ x = 2), g x) = ∑ x ∈ V, g x := by
  have h := sum_fiberwise_of_maps_to (s := V) (t := (univ : Finset (Fin 3)))
    (g := χ) (f := g) (fun _ _ => mem_univ _)
  have huniv : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  linarith

/-- Sharp strict row-maximum bound `< 3 d` at any matching anchor `k₀`. -/
theorem Isolated.offMatching_sum_rowMax_lt_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ x : I × K, rowMax (offMatching z C) x < 3 * C (left z k₀, right z k₀) := by
  set x₀ := left z k₀
  set y₀ := right z k₀
  let V : Finset (I × K) := univ.erase x₀
  obtain ⟨f, hf_max, hf_nm⟩ := exists_offMatching_selector z k₀ C
  let next : I × K → Option (I × K) := fun x => matchInv z k₀ (f x)
  let c : J × K := f x₀
  let u : Option (I × K) := matchInv z k₀ c
  have hloopless : ∀ x ∈ V, next x ≠ some x := by
    intro x hx hloop
    have hm := ((matchInv_eq_some_iff z k₀ x (f x)).mp hloop).2
    exact hf_nm x (ne_of_mem_erase hx) hm
  obtain ⟨χ, hprop, hu_ne2, h2_out⟩ := exists_sharp_coloring V next u hloopless
  let R : Fin 3 → Finset (I × K) := fun k => V.filter (fun x => χ x = k)
  let S : Fin 3 → Finset (J × K) := fun k =>
    (univ.erase y₀).filter (fun y => ∀ x ∈ R k, ¬ isMatching z (x, y))
  have hR_not_x₀ (k : Fin 3) : x₀ ∉ R k := by
    intro hx
    exact (notMem_erase x₀ univ) (mem_filter.mp hx).1
  have hf_mem_S (k : Fin 3) {x : I × K} (hx : x ∈ R k) (hfy : f x ≠ y₀) : f x ∈ S k := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hfy, mem_univ _⟩, ?_⟩
    intro x' hx' hm
    have hxV : x ∈ V := (mem_filter.mp hx).1
    have hx'V : x' ∈ V := (mem_filter.mp hx').1
    have hnext : next x = some x' :=
      (matchInv_eq_some_iff z k₀ x' (f x)).mpr ⟨ne_of_mem_erase hx'V, hm⟩
    have hne : χ x ≠ χ x' := hprop x hxV x' hx'V hnext
    exact hne ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
  have hcolor01 (k : Fin 3) :
      ∑ x ∈ R k, rowMax (offMatching z C) x < C (x₀, y₀) := by
    have hexp := h.expect_row_abs_sum_lt k₀ (R k) (hR_not_x₀ k) 0 (by simp [ternary]) rfl
      (S k) (by simp [S, y₀]) (fun _ _ => rfl) (fun l hl => ⟨rfl, by
        intro hmem
        exact (mem_filter.mp hmem).2 (left z l) hl ⟨rfl, rfl, rfl⟩⟩)
    have hlow :
        ∑ x ∈ R k, rowMax (offMatching z C) x ≤
          ∑ x ∈ R k, 𝔼 t : (J × K) → Bool,
            |C (x, y₀) + (∑ y, C (x, y) * (0 : J × K → ℝ) y) +
              ∑ y, C (x, y) * signing (S k) t y| := by
      refine sum_le_sum (fun x hx => ?_)
      have hxV : x ∈ V := (mem_filter.mp hx).1
      have hnm : ¬ isMatching z (x, f x) := hf_nm x (ne_of_mem_erase hxV)
      rw [← hf_max x, offMatching, if_neg hnm]
      simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
      by_cases hfy : f x = y₀
      · rw [hfy]
        exact abs_le_expect_const_add_signing (C (x, y₀)) (S k) (fun y => C (x, y))
      · exact abs_coeff_le_expect_const_add_signing (C (x, y₀)) (S k) (fun y => C (x, y))
          (hf_mem_S k hx hfy)
    have hrhs : C (x₀, y₀) + ∑ y, C (x₀, y) * (0 : J × K → ℝ) y = C (x₀, y₀) := by simp
    have hlt : ∑ x ∈ R k, rowMax (offMatching z C) x <
        C (x₀, y₀) + ∑ y, C (x₀, y) * (0 : J × K → ℝ) y := hlow.trans_lt hexp
    rwa [hrhs] at hlt
  have hcolor2 :
      ∑ x ∈ R 2, rowMax (offMatching z C) x < C (x₀, y₀) - rowMax (offMatching z C) x₀ := by
    let b₀ : J × K → ℝ :=
      if c = y₀ then 0 else fun y => if y = c then (if 0 ≤ C (x₀, c) then -1 else 1) else 0
    let S₂ : Finset (J × K) := (S 2).erase c
    have hb₀ : ternary b₀ := by
      intro y
      by_cases hc : c = y₀
      · simp [b₀, hc]
      · by_cases hyc : y = c
        · by_cases hge : 0 ≤ C (x₀, c) <;> simp [b₀, hc, hyc, hge]
        · simp [b₀, hc, hyc]
    have hb₀y₀ : b₀ y₀ = 0 := by
      unfold b₀; split
      · rfl
      · rename_i hc
        exact if_neg (Ne.symm hc)
    have hy₀S₂ : y₀ ∉ S₂ := by simp [S₂, S]
    have hSb₀ : ∀ y ∈ S₂, b₀ y = 0 := by
      intro y hy
      have hyc : y ≠ c := ne_of_mem_erase hy
      unfold b₀; split
      · rfl
      · exact if_neg hyc
    have hdisj : ∀ l : K, left z l ∈ R 2 → b₀ (right z l) = 0 ∧ right z l ∉ S₂ := by
      intro l hl
      constructor
      · unfold b₀; split
        · rfl
        · rename_i hc
          by_cases hrc : right z l = c
          · exfalso
            have hlV : left z l ∈ V := (mem_filter.mp hl).1
            have hlu : some (left z l) = u := by
              have hinv : matchInv z k₀ (right z l) = some (left z l) :=
                (matchInv_eq_some_iff z k₀ (left z l) (right z l)).mpr
                  ⟨ne_of_mem_erase hlV, rfl, rfl, rfl⟩
              exact hinv.symm.trans (congrArg (matchInv z k₀) hrc)
            exact hu_ne2 (left z l) hlV hlu (mem_filter.mp hl).2
          · exact if_neg hrc
      · intro hmem
        exact (mem_filter.mp (mem_of_mem_erase hmem)).2 (left z l) hl ⟨rfl, rfl, rfl⟩
    have hexp := h.expect_row_abs_sum_lt k₀ (R 2) (hR_not_x₀ 2) b₀ hb₀ hb₀y₀ S₂ hy₀S₂ hSb₀ hdisj
    have hlow :
        ∑ x ∈ R 2, rowMax (offMatching z C) x ≤
          ∑ x ∈ R 2, 𝔼 t : (J × K) → Bool,
            |C (x, y₀) + (∑ y, C (x, y) * b₀ y) + ∑ y, C (x, y) * signing S₂ t y| := by
      refine sum_le_sum (fun x hx => ?_)
      have hxV : x ∈ V := (mem_filter.mp hx).1
      have hx2 : χ x = 2 := (mem_filter.mp hx).2
      have hnm : ¬ isMatching z (x, f x) := hf_nm x (ne_of_mem_erase hxV)
      obtain ⟨hnext_ne_none, hnext_ne_u⟩ := h2_out x hxV hx2
      have hfy : f x ≠ y₀ := by
        intro heq
        apply hnext_ne_none
        change matchInv z k₀ (f x) = none
        rw [heq]
        exact matchInv_right_anchor z k₀
      have hfc : f x ≠ c := by
        intro heq
        apply hnext_ne_u
        simp [next, u, heq]
      have hfS₂ : f x ∈ S₂ := mem_erase.mpr ⟨hfc, hf_mem_S 2 hx hfy⟩
      rw [← hf_max x, offMatching, if_neg hnm]
      exact abs_coeff_le_expect_const_add_signing
        (C (x, y₀) + ∑ y, C (x, y) * b₀ y) S₂ (fun y => C (x, y)) hfS₂
    have hrhs : ∑ y, C (x₀, y) * b₀ y = - rowMax (offMatching z C) x₀ := by
      rw [← hf_max x₀]
      unfold b₀
      by_cases hc : c = y₀
      · rw [if_pos hc]
        have hm : isMatching z (x₀, f x₀) := by
          change isMatching z (x₀, c)
          rw [hc]
          exact ⟨rfl, rfl, rfl⟩
        simp [offMatching, hm]
      · rw [if_neg hc]
        have hnm : ¬ isMatching z (x₀, f x₀) := by
          change ¬ isMatching z (x₀, c)
          exact not_isMatching_left_anchor z k₀ hc
        simp only [offMatching, if_neg hnm, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        change (if 0 ≤ C (x₀, c) then C (x₀, c) * -1 else C (x₀, c) * 1) = -|C (x₀, c)|
        split
        · rename_i hge
          rw [mul_neg_one, abs_of_nonneg hge]
        · rename_i hlt
          rw [mul_one, abs_of_neg (lt_of_not_ge hlt), neg_neg]
    have hlt : ∑ x ∈ R 2, rowMax (offMatching z C) x <
        C (x₀, y₀) + ∑ y, C (x₀, y) * b₀ y := hlow.trans_lt hexp
    rw [hrhs] at hlt
    linarith
  have htotal :
      (∑ x : I × K, rowMax (offMatching z C) x) =
        rowMax (offMatching z C) x₀ +
        (∑ x ∈ R 0, rowMax (offMatching z C) x) +
        (∑ x ∈ R 1, rowMax (offMatching z C) x) +
        (∑ x ∈ R 2, rowMax (offMatching z C) x) := by
    rw [← add_sum_erase _ _ (mem_univ x₀), ← sum_fin3_fibers V χ (rowMax (offMatching z C))]
    ring
  have h0 := hcolor01 0
  have h1 := hcolor01 1
  linarith

/-- Sharp row-maximum bound `≤ 3 d` at any matching anchor `k₀`. -/
theorem Isolated.offMatching_sum_rowMax_sharp_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ x : I × K, rowMax (offMatching z C) x ≤ 3 * C (left z k₀, right z k₀) :=
  (h.offMatching_sum_rowMax_lt_at k₀).le

/-- Sharp strict column-maximum bound `< 3 d` at any matching anchor `k₀`. -/
theorem Isolated.offMatching_sum_colMax_lt_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y < 3 * C (left z k₀, right z k₀) := by
  have hswap : offMatching z C ∘ Prod.swap = offMatching z.swap (C ∘ Prod.swap) := by
    funext ⟨y, x⟩
    simp only [Function.comp_apply, Prod.swap_prod_mk, offMatching, isMatching,
      Prod.fst_swap, Prod.snd_swap]
    by_cases h1 : x.1 = z.1 ∧ y.1 = z.2 ∧ x.2 = y.2
    · have h2 : y.1 = z.2 ∧ x.1 = z.1 ∧ y.2 = x.2 := ⟨h1.2.1, h1.1, h1.2.2.symm⟩
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ (y.1 = z.2 ∧ x.1 = z.1 ∧ y.2 = x.2) :=
        fun ⟨a, b, c⟩ => h1 ⟨b, a, c.symm⟩
      rw [if_neg h1, if_neg h2]
  rw [hswap]
  simpa [left, right, Function.comp_apply] using h.transpose.offMatching_sum_rowMax_lt_at k₀

/-- Sharp column-maximum bound `≤ 3 d` at any matching anchor `k₀`. -/
theorem Isolated.offMatching_sum_colMax_sharp_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y ≤ 3 * C (left z k₀, right z k₀) :=
  (h.offMatching_sum_colMax_lt_at k₀).le

/-- Every non-anchor row has interior off-matching `ℓ₁` sum strictly less than `d`. -/
theorem Isolated.interior_row_l1 {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) {x : I × K} (hx : x ≠ left z k₀) :
    ∑ y ∈ univ.erase (right z k₀), |offMatching z C (x, y)| < C (left z k₀, right z k₀) := by
  let x₀ := left z k₀
  let y₀ := right z k₀
  let S : Finset (J × K) := (univ.erase y₀).filter (fun y => ¬ isMatching z (x, y))
  let a : I × K → ℝ := spike x
  let b : J × K → ℝ := fun y => if y ∈ S then (if 0 ≤ C (x, y) then 1 else -1) else 0
  have ha : ternary a := by
    intro x'; unfold a spike; split <;> simp
  have hb : ternary b := by
    intro y; unfold b; split
    · split <;> simp
    · simp
  have hax₀ : a x₀ = 0 := by simp [a, spike, x₀, hx.symm]
  have hby₀ : b y₀ = 0 := by simp [b, S]
  have h0 : ∀ l : K, a (left z l) = 0 ∨ b (right z l) = 0 := by
    intro l
    by_cases hl : left z l = x
    · refine Or.inr ?_
      have hnotS : right z l ∉ S := by
        intro hmem
        exact (mem_filter.mp hmem).2 (hl ▸ ⟨rfl, rfl, rfl⟩)
      simp [b, hnotS]
    · exact Or.inl (by simp [a, spike, hl])
  have hbd := h.bound k₀ a b ha hb hax₀ hby₀ h0
  have hmix : mixed C a b = ∑ y ∈ univ.erase y₀, |offMatching z C (x, y)| := by
    have h1 : mixed C a b = ∑ y : J × K, b y * C (x, y) := by
      simp [mixed, a, spike, ite_mul]
    rw [h1, ← add_sum_erase _ _ (mem_univ y₀), hby₀, zero_mul, zero_add]
    refine sum_congr rfl (fun y hy => ?_)
    by_cases hm : isMatching z (x, y)
    · have hnotS : y ∉ S := fun hmem => (mem_filter.mp hmem).2 hm
      simp [b, hnotS, offMatching, hm]
    · have hyS : y ∈ S := mem_filter.mpr ⟨hy, hm⟩
      simp only [b, if_pos hyS, offMatching, if_neg hm]
      split
      · rename_i hge
        rw [one_mul, abs_of_nonneg hge]
      · rename_i hlt
        rw [neg_one_mul, abs_of_neg (lt_of_not_ge hlt)]
  rw [hmix] at hbd
  exact (le_abs_self _).trans_lt hbd

/-- Every row `x` (anchor or non-anchor) has off-matching `ℓ₁` sum off `right z k₀` strictly `< d`. -/
theorem Isolated.row_l1_erase {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) (x : I × K) :
    ∑ y ∈ univ.erase (right z k₀), |offMatching z C (x, y)| < C (left z k₀, right z k₀) := by
  by_cases hx : x = left z k₀
  · subst hx
    have heq :
        (∑ y ∈ univ.erase (right z k₀), |offMatching z C (left z k₀, y)|) =
          ∑ y ∈ univ.erase (right z k₀), |C (left z k₀, y)| := by
      refine sum_congr rfl (fun y hy => ?_)
      simp [offMatching, not_isMatching_left_anchor z k₀ (ne_of_mem_erase hy)]
    rw [heq]
    exact h.left_strip_l1 k₀
  · exact h.interior_row_l1 k₀ hx

/-- Squared off-matching sum off the anchor column is strictly less than `3 d²`. -/
theorem Isolated.offMatching_sum_sq_erase_lt {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ x : I × K, ∑ y ∈ univ.erase (right z k₀), offMatching z C (x, y) ^ 2 <
      3 * C (left z k₀, right z k₀) ^ 2 := by
  let d := C (left z k₀, right z k₀)
  have hd : 0 < d := h.positive k₀
  have hrow (x : I × K) :
      (∑ y ∈ univ.erase (right z k₀), offMatching z C (x, y) ^ 2) ≤
        rowMax (offMatching z C) x * d := by
    have hrm_nn : 0 ≤ rowMax (offMatching z C) x :=
      (abs_nonneg _).trans (abs_le_rowMax (offMatching z C) x (right z k₀))
    calc ∑ y ∈ univ.erase (right z k₀), offMatching z C (x, y) ^ 2
        = ∑ y ∈ univ.erase (right z k₀),
            |offMatching z C (x, y)| * |offMatching z C (x, y)| := by
          refine sum_congr rfl (fun y _ => ?_)
          rw [← sq, sq_abs]
      _ ≤ ∑ y ∈ univ.erase (right z k₀),
            rowMax (offMatching z C) x * |offMatching z C (x, y)| :=
          sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
            (abs_le_rowMax (offMatching z C) x y) (abs_nonneg _))
      _ = rowMax (offMatching z C) x *
            ∑ y ∈ univ.erase (right z k₀), |offMatching z C (x, y)| := by
          rw [mul_sum]
      _ ≤ rowMax (offMatching z C) x * d :=
          mul_le_mul_of_nonneg_left (h.row_l1_erase k₀ x).le hrm_nn
  calc ∑ x : I × K, ∑ y ∈ univ.erase (right z k₀), offMatching z C (x, y) ^ 2
      ≤ ∑ x : I × K, rowMax (offMatching z C) x * d := sum_le_sum (fun x _ => hrow x)
    _ = (∑ x : I × K, rowMax (offMatching z C) x) * d := by rw [sum_mul]
    _ < (3 * d) * d := mul_lt_mul_of_pos_right (h.offMatching_sum_rowMax_lt_at k₀) hd
    _ = 3 * d ^ 2 := by ring

/-- Sharp strict interior Frobenius-squared bound `< 3 d²`. -/
theorem Isolated.interior_sum_sq_lt {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ p : (I × K) × (J × K), interiorMat z k₀ C p ^ 2 < 3 * C (left z k₀, right z k₀) ^ 2 := by
  have hle :
      (∑ p : (I × K) × (J × K), interiorMat z k₀ C p ^ 2) ≤
        ∑ x : I × K, ∑ y ∈ univ.erase (right z k₀), offMatching z C (x, y) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum (fun x _ => ?_)
    rw [← add_sum_erase _ _ (mem_univ (right z k₀))]
    have hy₀ : interiorMat z k₀ C (x, right z k₀) ^ 2 = 0 := by
      simp [interiorMat, isInterior]
    rw [hy₀, zero_add]
    refine sum_le_sum (fun y _ => ?_)
    by_cases hint : isInterior z k₀ (x, y)
    · simp [interiorMat, hint, offMatching, hint.2.2]
    · simp only [interiorMat, if_neg hint, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  exact hle.trans_lt (h.offMatching_sum_sq_erase_lt k₀)

/-- Sharp strict squared off-matching bound `< 4 d²` at any matching anchor `k₀`. -/
theorem Isolated.offMatching_sum_sq_lt_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ p : (I × K) × (J × K), offMatching z C p ^ 2 < 4 * C (left z k₀, right z k₀) ^ 2 := by
  set x₀ := left z k₀
  set y₀ := right z k₀
  set d := C (x₀, y₀)
  have hsplit :
      (∑ p : (I × K) × (J × K), offMatching z C p ^ 2) =
        (∑ x ∈ univ.erase x₀, C (x, y₀) ^ 2) +
        ∑ x : I × K, ∑ y ∈ univ.erase y₀, offMatching z C (x, y) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hrow (x : I × K) :
        (∑ y : J × K, offMatching z C (x, y) ^ 2) =
          offMatching z C (x, y₀) ^ 2 + ∑ y ∈ univ.erase y₀, offMatching z C (x, y) ^ 2 :=
      (add_sum_erase _ _ (mem_univ y₀)).symm
    simp_rw [hrow, sum_add_distrib]
    congr 1
    rw [← add_sum_erase _ _ (mem_univ x₀)]
    have hm : isMatching z (x₀, y₀) := ⟨rfl, rfl, rfl⟩
    simp only [offMatching, if_pos hm, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    refine sum_congr rfl (fun x hx => ?_)
    have hnm : ¬ isMatching z (x, y₀) := not_isMatching_right_anchor z k₀ (ne_of_mem_erase hx)
    simp only [if_neg hnm]
  have hcol : ∑ x ∈ univ.erase x₀, C (x, y₀) ^ 2 < d ^ 2 := by
    set s := ∑ x ∈ univ.erase x₀, |C (x, y₀)|
    have hnn : 0 ≤ s := sum_nonneg (fun _ _ => abs_nonneg _)
    have hlt : s < d := h.right_strip_l1 k₀
    have hsq : s ^ 2 < d ^ 2 := by nlinarith
    exact (sum_sq_le_sq_sum_abs _ _).trans_lt hsq
  have herase : ∑ x : I × K, ∑ y ∈ univ.erase y₀, offMatching z C (x, y) ^ 2 < 3 * d ^ 2 :=
    h.offMatching_sum_sq_erase_lt k₀
  linarith

/-- Sharp squared off-matching bound `≤ 4 d²` at any matching anchor `k₀`. -/
theorem Isolated.offMatching_sum_sq_sharp_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ p : (I × K) × (J × K), offMatching z C p ^ 2 ≤ 4 * C (left z k₀, right z k₀) ^ 2 :=
  (h.offMatching_sum_sq_lt_at k₀).le

/-- Sharp strict `3 d` row-max bound using `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_rowMax_lt_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ x : I × K, rowMax (offMatching z C) x < 3 * minAnchor z C := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  rw [← hk₀]
  exact h.offMatching_sum_rowMax_lt_at k₀

/-- Sharp `3 d` row-max bound using `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_rowMax_sharp_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ x : I × K, rowMax (offMatching z C) x ≤ 3 * minAnchor z C :=
  h.offMatching_sum_rowMax_lt_min.le

/-- Sharp strict `3 d` column-max bound using `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_colMax_lt_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y < 3 * minAnchor z C := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  rw [← hk₀]
  exact h.offMatching_sum_colMax_lt_at k₀

/-- Sharp `3 d` column-max bound using `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_colMax_sharp_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y ≤ 3 * minAnchor z C :=
  h.offMatching_sum_colMax_lt_min.le

/-- Sharp strict `4 d²` Frobenius-squared bound using `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_sq_lt_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ p : (I × K) × (J × K), offMatching z C p ^ 2 < 4 * minAnchor z C ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  rw [← hk₀]
  exact h.offMatching_sum_sq_lt_at k₀

/-- Sharp `4 d²` Frobenius-squared bound using `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_sq_sharp_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ p : (I × K) × (J × K), offMatching z C p ^ 2 ≤ 4 * minAnchor z C ^ 2 :=
  h.offMatching_sum_sq_lt_min.le

/-- Combined minimum-anchor package with sharp strict bounds (`< 4 d²`, `< 3 d`, `< 3 d`). -/
theorem Isolated.exists_min_anchor_sharp_bounds_lt [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∃ k₀ : K,
      0 < C (left z k₀, right z k₀) ∧
      (∀ k : K, C (left z k₀, right z k₀) ≤ C (left z k, right z k)) ∧
      (∑ p : (I × K) × (J × K), offMatching z C p ^ 2 < 4 * C (left z k₀, right z k₀) ^ 2) ∧
      (∑ x : I × K, rowMax (offMatching z C) x < 3 * C (left z k₀, right z k₀)) ∧
      (∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y < 3 * C (left z k₀, right z k₀)) := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  refine ⟨k₀, h.positive k₀, ?_, h.offMatching_sum_sq_lt_at k₀,
    h.offMatching_sum_rowMax_lt_at k₀, h.offMatching_sum_colMax_lt_at k₀⟩
  intro k
  rw [hk₀]
  exact minAnchor_le z C k

/-- Combined minimum-anchor package with sharp non-strict bounds (`≤ 4 d²`, `≤ 3 d`, `≤ 3 d`). -/
theorem Isolated.exists_min_anchor_sharp_bounds [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∃ k₀ : K,
      0 < C (left z k₀, right z k₀) ∧
      (∀ k : K, C (left z k₀, right z k₀) ≤ C (left z k, right z k)) ∧
      (∑ p : (I × K) × (J × K), offMatching z C p ^ 2 ≤ 4 * C (left z k₀, right z k₀) ^ 2) ∧
      (∑ x : I × K, rowMax (offMatching z C) x ≤ 3 * C (left z k₀, right z k₀)) ∧
      (∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y ≤ 3 * C (left z k₀, right z k₀)) := by
  obtain ⟨k₀, hpos, hmin, hsq, hrow, hcol⟩ := h.exists_min_anchor_sharp_bounds_lt
  exact ⟨k₀, hpos, hmin, hsq.le, hrow.le, hcol.le⟩

/-- End-to-end strict sharp bounds after pairing the checkerboard via `UniqueThreshold.isolated`. -/
theorem UniqueThreshold.paired_sharp_bounds_lt {L : Type*} [Fintype L] [Nonempty K]
    {e : K × Bool → L} (he : Function.Injective e)
    {z : I × J} {A : (I × L) × (J × L) → ℝ} (h : UniqueThreshold z A) :
    0 < minAnchor z (paired e A) ∧
    (∑ p : (I × K) × (J × K), offMatching z (paired e A) p ^ 2 <
      4 * minAnchor z (paired e A) ^ 2) ∧
    (∑ x : I × K, rowMax (offMatching z (paired e A)) x <
      3 * minAnchor z (paired e A)) ∧
    (∑ y : J × K, rowMax (offMatching z (paired e A) ∘ Prod.swap) y <
      3 * minAnchor z (paired e A)) := by
  have hi := h.isolated he
  exact ⟨hi.minAnchor_pos, hi.offMatching_sum_sq_lt_min,
    hi.offMatching_sum_rowMax_lt_min, hi.offMatching_sum_colMax_lt_min⟩

/-- End-to-end sharp bounds (`≤ 4 d²`, `≤ 3 d`, `≤ 3 d`) after pairing via `UniqueThreshold.isolated`. -/
theorem UniqueThreshold.paired_sharp_bounds {L : Type*} [Fintype L] [Nonempty K]
    {e : K × Bool → L} (he : Function.Injective e)
    {z : I × J} {A : (I × L) × (J × L) → ℝ} (h : UniqueThreshold z A) :
    0 < minAnchor z (paired e A) ∧
    (∑ p : (I × K) × (J × K), offMatching z (paired e A) p ^ 2 ≤
      4 * minAnchor z (paired e A) ^ 2) ∧
    (∑ x : I × K, rowMax (offMatching z (paired e A)) x ≤
      3 * minAnchor z (paired e A)) ∧
    (∑ y : J × K, rowMax (offMatching z (paired e A) ∘ Prod.swap) y ≤
      3 * minAnchor z (paired e A)) := by
  obtain ⟨hpos, hsq, hrow, hcol⟩ := h.paired_sharp_bounds_lt he
  exact ⟨hpos, hsq.le, hrow.le, hcol.le⟩

end SharpBounds

#print axioms Isolated.row_abs_sum_lt
#print axioms Isolated.expect_row_abs_sum_lt
#print axioms Isolated.offMatching_sum_rowMax_lt_at
#print axioms Isolated.offMatching_sum_rowMax_sharp_at
#print axioms Isolated.offMatching_sum_colMax_lt_at
#print axioms Isolated.offMatching_sum_colMax_sharp_at
#print axioms Isolated.interior_row_l1
#print axioms Isolated.row_l1_erase
#print axioms Isolated.offMatching_sum_sq_erase_lt
#print axioms Isolated.interior_sum_sq_lt
#print axioms Isolated.offMatching_sum_sq_lt_at
#print axioms Isolated.offMatching_sum_sq_sharp_at
#print axioms Isolated.offMatching_sum_rowMax_lt_min
#print axioms Isolated.offMatching_sum_rowMax_sharp_min
#print axioms Isolated.offMatching_sum_colMax_lt_min
#print axioms Isolated.offMatching_sum_colMax_sharp_min
#print axioms Isolated.offMatching_sum_sq_lt_min
#print axioms Isolated.offMatching_sum_sq_sharp_min
#print axioms Isolated.exists_min_anchor_sharp_bounds_lt
#print axioms Isolated.exists_min_anchor_sharp_bounds
#print axioms UniqueThreshold.paired_sharp_bounds_lt
#print axioms UniqueThreshold.paired_sharp_bounds

end Simultaneous
