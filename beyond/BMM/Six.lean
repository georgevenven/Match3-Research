import Unique

/-!
Off-matching `ℓ₂² ≤ 6 d²` and row-maximum `∑ rowMax ≤ 6 d` bounds for any
isolated bilinear form `Isolated z C` (and in particular for a paired
checkerboard `paired e A` from `UniqueThreshold z A`), where `d` is the value
at any matching anchor `k₀` — in particular the minimum matching anchor.

Proof outline:
1. Both anchor strips (`x = left z k₀` and `y = right z k₀`, off the anchor)
   satisfy `ℓ₁ < d` by augmenting one side of the anchor with ternary signs.
   This gives `ℓ₂² ≤ d²` on each strip and contributes `d + d` to the row-max sum.
2. On the interior (`x ≠ left z k₀`, `y ≠ right z k₀`, off-matching), delete
   the anchor endpoints, flip an independent fair coin per matching pair `l : K`
   keeping `left z l` on heads and `right z l` on tails, and keep all unmatched
   endpoints. Every interior entry survives with probability `≥ 1/4`.
3. Every surviving rectangle avoids all matching pairs and both anchor
   endpoints, so `Isolated.bound` gives a `SignedBound` of `d`.
4. Averaging the square over independent row and column signs yields
   `∑_{(x,y) ∈ U×V} C(x,y)² ≤ d²`; averaging over the coin flips gives
   `∑_int C² ≤ 4 d²`, hence `∑_off C² ≤ 6 d²`.
5. Choosing row signs to maximize the signed sum for each column signing `t`,
   averaging over `t`, and flipping the sign at any fixed selector `f x` yields
   `∑_x |M(x, f x)| ≤ d`; averaging over the coin flips gives
   `∑_x |interiorMat (x, f x)| ≤ 4 d`, hence `∑_x rowMax (offMatching z C) x ≤ 6 d`.
-/

noncomputable section
namespace Simultaneous
open Finset
open scoped BigOperators

section Helpers

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
  [DecidableEq X] [DecidableEq Y] [DecidableEq K]

lemma expect_sg (l : K) : (𝔼 c : K → Bool, sg c l) = 0 := by
  have e := sym_expect l (fun c => sg c l)
  simp only [sg_flip, if_true, expect_neg_distrib] at e
  linarith

lemma expect_coin_true (l : K) :
    (𝔼 c : K → Bool, if c l = true then (1 : ℝ) else 0) = 1 / 2 := by
  have h (c : K → Bool) : (if c l = true then (1 : ℝ) else 0) = (1 + sg c l) / 2 := by
    cases hcl : c l <;> norm_num [sg, hcl]
  simp_rw [h, div_eq_mul_inv, ← expect_mul, expect_add_distrib, Fintype.expect_const, expect_sg]
  norm_num

lemma expect_coin_false (l : K) :
    (𝔼 c : K → Bool, if c l = false then (1 : ℝ) else 0) = 1 / 2 := by
  have h (c : K → Bool) : (if c l = false then (1 : ℝ) else 0) = (1 - sg c l) / 2 := by
    cases hcl : c l <;> norm_num [sg, hcl]
  simp_rw [h, div_eq_mul_inv, ← expect_mul, expect_sub_distrib, Fintype.expect_const, expect_sg]
  norm_num

lemma expect_coin_pair {l₁ l₂ : K} (hne : l₁ ≠ l₂) :
    (𝔼 c : K → Bool, if c l₁ = true ∧ c l₂ = false then (1 : ℝ) else 0) = 1 / 4 := by
  have h (c : K → Bool) :
      (if c l₁ = true ∧ c l₂ = false then (1 : ℝ) else 0) =
        (1 + sg c l₁ - sg c l₂ - sg c l₁ * sg c l₂) / 4 := by
    cases h1 : c l₁ <;> cases h2 : c l₂ <;> norm_num [sg, h1, h2]
  simp_rw [h, div_eq_mul_inv, ← expect_mul, expect_sub_distrib, expect_add_distrib,
    Fintype.expect_const, expect_sg, pair_sign, if_neg hne]
  norm_num

lemma abs_le_expect_lin (a : Y → ℝ) (y : Y) :
    |a y| ≤ 𝔼 t : Y → Bool, |lin a t| := by
  have hpoint (t : Y → Bool) : 2 * |a y| ≤ |lin a t| + |lin a (flipBit y t)| := by
    have hsub : lin a t - lin a (flipBit y t) = 2 * a y * sg t y := by
      rw [lin_flip]; ring
    calc 2 * |a y|
        = |2 * a y * sg t y| := by
          rw [abs_mul, abs_mul, sg_abs, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = |lin a t - lin a (flipBit y t)| := by rw [hsub]
      _ ≤ |lin a t| + |lin a (flipBit y t)| := abs_sub _ _
  have hexp := expect_le_expect (s := univ) (fun t _ => hpoint t)
  rw [Fintype.expect_const, expect_add_distrib, sym_expect y (fun t => |lin a t|)] at hexp
  linarith

lemma SignedBound.sum_sq {B : X × Y → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : SignedBound B δ) :
    ∑ x, ∑ y, B (x, y) ^ 2 ≤ δ ^ 2 := by
  have hsq (s : X → Bool) (t : Y → Bool) :
      lin (fun y => lin (fun x => B (x, y)) s) t ^ 2 ≤ δ ^ 2 := by
    have he : lin (fun y => lin (fun x => B (x, y)) s) t =
        ∑ x, ∑ y, B (x, y) * (sg s x * sg t y) := by
      simp only [lin, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
    rw [he, ← sq_abs, ← sq_abs δ, abs_of_nonneg hδ]
    exact pow_le_pow_left₀ (abs_nonneg _) (h s t) 2
  have hs (s : X → Bool) : ∑ y, lin (fun x => B (x, y)) s ^ 2 ≤ δ ^ 2 := by
    rw [← sign_second]
    exact expect_le univ_nonempty (fun t _ => hsq s t)
  have htotal : (𝔼 s : X → Bool, ∑ y, lin (fun x => B (x, y)) s ^ 2) ≤ δ ^ 2 :=
    expect_le univ_nonempty (fun s _ => hs s)
  rw [expect_sum_comm] at htotal
  simp_rw [sign_second] at htotal
  rwa [sum_comm] at htotal

omit [DecidableEq X] in
lemma SignedBound.sum_expect_lin {B : X × Y → ℝ} {δ : ℝ} (h : SignedBound B δ) :
    ∑ x, 𝔼 t : Y → Bool, |lin (fun y => B (x, y)) t| ≤ δ := by
  classical
  have h1 (t : Y → Bool) : ∑ x, |lin (fun y => B (x, y)) t| ≤ δ := by
    let s : X → Bool := fun x => decide (0 ≤ lin (fun y => B (x, y)) t)
    have he (x : X) :
        |lin (fun y => B (x, y)) t| = ∑ y, B (x, y) * (sg s x * sg t y) := by
      calc |lin (fun y => B (x, y)) t|
          = sg s x * lin (fun y => B (x, y)) t := by
            simp only [sg, s, decide_eq_true_eq]
            split
            · rename_i hp
              rw [one_mul, abs_of_nonneg hp]
            · rename_i hn
              rw [neg_one_mul, abs_of_neg (lt_of_not_ge hn)]
        _ = ∑ y, B (x, y) * (sg s x * sg t y) := by
            rw [lin, mul_sum]
            exact sum_congr rfl (fun _ _ => by ring)
    simp_rw [he]
    exact (le_abs_self _).trans (h s t)
  rw [← expect_sum_comm]
  exact expect_le univ_nonempty (fun t _ => h1 t)

omit [DecidableEq X] in
lemma SignedBound.sum_selector {B : X × Y → ℝ} {δ : ℝ} (h : SignedBound B δ) (f : X → Y) :
    ∑ x, |B (x, f x)| ≤ δ :=
  (sum_le_sum (fun x _ => abs_le_expect_lin (fun y => B (x, y)) (f x))).trans h.sum_expect_lin

omit [Fintype X] [Fintype Y] [Fintype K] [DecidableEq X] [DecidableEq Y] [DecidableEq K] in
lemma sum_sq_le_sq_sum_abs {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, |f i|) ^ 2 := by
  calc ∑ i ∈ s, f i ^ 2
      = ∑ i ∈ s, |f i| * |f i| := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [← sq, sq_abs]
    _ ≤ ∑ i ∈ s, |f i| * (∑ j ∈ s, |f j|) :=
        sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
          (single_le_sum (fun j _ => abs_nonneg (f j)) hi) (abs_nonneg (f i)))
    _ = (∑ i ∈ s, |f i|) ^ 2 := by rw [← sum_mul, sq]

def rowMax (E : X × Y → ℝ) (x : X) : ℝ :=
  if h : (univ : Finset Y).Nonempty then univ.sup' h (fun y => |E (x, y)|) else 0

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
lemma rowMax_eq_sup' (hY : (univ : Finset Y).Nonempty) (E : X × Y → ℝ) (x : X) :
    rowMax E x = univ.sup' hY (fun y => |E (x, y)|) := by
  simp [rowMax, hY]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
lemma exists_rowMax_attained (hY : (univ : Finset Y).Nonempty) (E : X × Y → ℝ) (x : X) :
    ∃ y : Y, |E (x, y)| = rowMax E x := by
  obtain ⟨y, _, hy⟩ := exists_mem_eq_sup' hY (fun y => |E (x, y)|)
  exact ⟨y, by rw [rowMax_eq_sup' hY, hy]⟩

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
lemma abs_le_rowMax (E : X × Y → ℝ) (x : X) (y : Y) :
    |E (x, y)| ≤ rowMax E x := by
  have hY : (univ : Finset Y).Nonempty := ⟨y, mem_univ y⟩
  rw [rowMax_eq_sup' hY]
  exact le_sup' (fun y => |E (x, y)|) (mem_univ y)

def maskMat (U : Finset X) (V : Finset Y) (C : X × Y → ℝ) (p : X × Y) : ℝ :=
  if p.1 ∈ U ∧ p.2 ∈ V then C p else 0

end Helpers

section SixBounds

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Predicate identifying the matching entries `((z.1, k), (z.2, k))`. -/
def isMatching (z : I × J) (p : (I × K) × (J × K)) : Prop :=
  p.1.1 = z.1 ∧ p.2.1 = z.2 ∧ p.1.2 = p.2.2

instance (z : I × J) (p : (I × K) × (J × K)) : Decidable (isMatching z p) := by
  unfold isMatching; infer_instance

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma isMatching_iff (z : I × J) (x : I × K) (y : J × K) :
    isMatching z (x, y) ↔ ∃ k : K, x = left z k ∧ y = right z k := by
  constructor
  · rintro ⟨hx, hy, hk⟩
    exact ⟨x.2, Prod.ext hx rfl, Prod.ext hy hk.symm⟩
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma not_isMatching_left_anchor (z : I × J) (k₀ : K) {y : J × K} (hy : y ≠ right z k₀) :
    ¬ isMatching z (left z k₀, y) := by
  rintro ⟨_, h1, h2⟩
  exact hy (Prod.ext h1 h2.symm)

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma not_isMatching_right_anchor (z : I × J) (k₀ : K) {x : I × K} (hx : x ≠ left z k₀) :
    ¬ isMatching z (x, right z k₀) := by
  rintro ⟨h1, _, h2⟩
  exact hx (Prod.ext h1 h2)

/-- Zero out all matching entries `((z.1, k), (z.2, k))`. -/
def offMatching (z : I × J) (C : (I × K) × (J × K) → ℝ) (p : (I × K) × (J × K)) : ℝ :=
  if isMatching z p then 0 else C p

/-- Off-matching entries avoiding both anchor endpoints `left z k₀` and `right z k₀`. -/
def isInterior (z : I × J) (k₀ : K) (p : (I × K) × (J × K)) : Prop :=
  p.1 ≠ left z k₀ ∧ p.2 ≠ right z k₀ ∧ ¬ isMatching z p

instance (z : I × J) (k₀ : K) (p : (I × K) × (J × K)) : Decidable (isInterior z k₀ p) := by
  unfold isInterior; infer_instance

def interiorMat (z : I × J) (k₀ : K) (C : (I × K) × (J × K) → ℝ)
    (p : (I × K) × (J × K)) : ℝ :=
  if isInterior z k₀ p then C p else 0

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma Isolated.transpose {z : I × J} {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    Isolated z.swap (C ∘ Prod.swap) := by
  intro k b a hb ha hy hx h0
  have h' := h k a b ha hb hx hy (fun l hl => (h0 l hl).symm)
  have hm : mixed (C ∘ Prod.swap) b a = mixed C a b := by
    unfold mixed
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    ring
  rwa [hm]

/-- The anchor's left strip (row `left z k₀`, off the anchor) has `ℓ₁ < d`. -/
theorem Isolated.left_strip_l1 {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ y ∈ univ.erase (right z k₀), |C (left z k₀, y)| < C (left z k₀, right z k₀) := by
  let x₀ := left z k₀
  let y₀ := right z k₀
  let a : I × K → ℝ := spike x₀
  let b' : J × K → ℝ := fun y => if y = y₀ then 0 else if 0 ≤ C (x₀, y) then -1 else 1
  have ha : ternary a := by
    intro x; unfold a spike; split <;> simp
  have hb' : ternary b' := by
    intro y; unfold b'; split
    · simp
    · split <;> simp
  have hby₀ : b' y₀ = 0 := by simp [b']
  have hb : ternary (b' + spike y₀) := hb'.add_spike y₀ hby₀
  have hpos := h k₀ a (b' + spike y₀) ha hb (by simp [a, x₀, spike]) (by simp [b', y₀, spike])
    (fun l hl => Or.inl (by simp [a, x₀, spike, left, hl]))
  rw [mixed_add_right, mixed_spike] at hpos
  have hmix : mixed C a b' = - ∑ y ∈ univ.erase y₀, |C (x₀, y)| := by
    have h1 : mixed C a b' = ∑ y : J × K, b' y * C (x₀, y) := by
      simp [mixed, a, spike, ite_mul]
    rw [h1, ← add_sum_erase _ _ (mem_univ y₀), hby₀, zero_mul, zero_add, ← sum_neg_distrib]
    refine sum_congr rfl (fun y hy => ?_)
    have hne : y ≠ y₀ := ne_of_mem_erase hy
    simp only [b', if_neg hne]
    split
    · rename_i hge
      rw [neg_one_mul, abs_of_nonneg hge]
    · rename_i hlt
      rw [one_mul, abs_of_neg (lt_of_not_ge hlt), neg_neg]
  rw [hmix] at hpos
  linarith

/-- The anchor's right strip (column `right z k₀`, off the anchor) has `ℓ₁ < d`. -/
theorem Isolated.right_strip_l1 {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ x ∈ univ.erase (left z k₀), |C (x, right z k₀)| < C (left z k₀, right z k₀) := by
  simpa [left, right, Function.comp_apply] using h.transpose.left_strip_l1 k₀

/-- Surviving left endpoints under coin vector `c`: delete anchor endpoint `left z k₀`,
keep `left z l` iff `c l = true`, keep all unmatched left endpoints. -/
def keepLeft (z : I × J) (k₀ : K) (c : K → Bool) : Finset (I × K) :=
  univ.filter (fun x => x ≠ left z k₀ ∧ (x.1 = z.1 → c x.2 = true))

/-- Surviving right endpoints under coin vector `c`: delete anchor endpoint `right z k₀`,
keep `right z l` iff `c l = false`, keep all unmatched right endpoints. -/
def keepRight (z : I × J) (k₀ : K) (c : K → Bool) : Finset (J × K) :=
  univ.filter (fun y => y ≠ right z k₀ ∧ (y.1 = z.2 → c y.2 = false))

/-- Every surviving rectangle satisfies `SignedBound` with constant `d = C (left z k₀, right z k₀)`. -/
theorem Isolated.keep_signed_bound {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) (c : K → Bool) :
    SignedBound (maskMat (keepLeft z k₀ c) (keepRight z k₀ c) C)
      (C (left z k₀, right z k₀)) := by
  intro s t
  have heq :
      (∑ x, ∑ y, maskMat (keepLeft z k₀ c) (keepRight z k₀ c) C (x, y) * (sg s x * sg t y)) =
        mixed C (signing (keepLeft z k₀ c) s) (signing (keepRight z k₀ c) t) := by
    unfold mixed
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    by_cases hx : x ∈ keepLeft z k₀ c <;> by_cases hy : y ∈ keepRight z k₀ c
    · simp only [maskMat, signing, hx, hy, and_self, ↓reduceIte]; ring
    · simp [maskMat, signing, hx, hy]
    · simp [maskMat, signing, hx, hy]
    · simp [maskMat, signing, hx, hy]
  rw [heq]
  refine (h.bound k₀ (signing (keepLeft z k₀ c) s) (signing (keepRight z k₀ c) t)
    (ternary_signing _ _) (ternary_signing _ _)
    (by simp [signing, keepLeft]) (by simp [signing, keepRight]) ?_).le
  intro l
  cases hcl : c l
  · exact Or.inl (by simp [signing, keepLeft, left, hcl])
  · exact Or.inr (by simp [signing, keepRight, right, hcl])

/-- Every interior off-matching entry survives the random deletion with probability `≥ 1/4`. -/
lemma interior_survive_prob (z : I × J) (k₀ : K) {x : I × K} {y : J × K}
    (h : isInterior z k₀ (x, y)) :
    (1 / 4 : ℝ) ≤
      𝔼 c : K → Bool, if x ∈ keepLeft z k₀ c ∧ y ∈ keepRight z k₀ c then (1 : ℝ) else 0 := by
  rcases h with ⟨hx₀, hy₀, hnm⟩
  by_cases hx : x.1 = z.1 <;> by_cases hy : y.1 = z.2
  · have hne : x.2 ≠ y.2 := fun he => hnm ⟨hx, hy, he⟩
    have hev (c : K → Bool) :
        (x ∈ keepLeft z k₀ c ∧ y ∈ keepRight z k₀ c) ↔ (c x.2 = true ∧ c y.2 = false) := by
      simp [keepLeft, keepRight, hx₀, hy₀, hx, hy]
    simp_rw [hev, expect_coin_pair hne]
    linarith
  · have hev (c : K → Bool) :
        (x ∈ keepLeft z k₀ c ∧ y ∈ keepRight z k₀ c) ↔ c x.2 = true := by
      simp [keepLeft, keepRight, hx₀, hy₀, hx, hy]
    simp_rw [hev, expect_coin_true]
    linarith
  · have hev (c : K → Bool) :
        (x ∈ keepLeft z k₀ c ∧ y ∈ keepRight z k₀ c) ↔ c y.2 = false := by
      simp [keepLeft, keepRight, hx₀, hy₀, hx, hy]
    simp_rw [hev, expect_coin_false]
    linarith
  · have hev (c : K → Bool) :
        (x ∈ keepLeft z k₀ c ∧ y ∈ keepRight z k₀ c) ↔ True := by
      simp [keepLeft, keepRight, hx₀, hy₀, hx, hy]
    simp_rw [hev, if_true, Fintype.expect_const]
    linarith

/-- Squared sum over all interior off-matching entries is at most `4 d²`. -/
theorem Isolated.interior_sum_sq {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ p : (I × K) × (J × K), interiorMat z k₀ C p ^ 2 ≤ 4 * C (left z k₀, right z k₀) ^ 2 := by
  have hd : 0 ≤ C (left z k₀, right z k₀) := (h.positive k₀).le
  have hexp :
      (𝔼 c : K → Bool,
        ∑ x, ∑ y, maskMat (keepLeft z k₀ c) (keepRight z k₀ c) C (x, y) ^ 2) ≤
        C (left z k₀, right z k₀) ^ 2 :=
    expect_le univ_nonempty (fun c _ => (h.keep_signed_bound k₀ c).sum_sq hd)
  have hcomm :
      (𝔼 c : K → Bool,
        ∑ x, ∑ y, maskMat (keepLeft z k₀ c) (keepRight z k₀ c) C (x, y) ^ 2) =
      ∑ x, ∑ y,
        (𝔼 c : K → Bool, if x ∈ keepLeft z k₀ c ∧ y ∈ keepRight z k₀ c then (1 : ℝ) else 0) *
          C (x, y) ^ 2 := by
    rw [expect_sum_comm]
    refine sum_congr rfl (fun x _ => ?_)
    rw [expect_sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    rw [expect_mul]
    refine expect_congr rfl (fun c _ => ?_)
    unfold maskMat
    split <;> simp
  rw [hcomm] at hexp
  have hlow :
      (1 / 4 : ℝ) * ∑ p : (I × K) × (J × K), interiorMat z k₀ C p ^ 2 ≤
      ∑ x, ∑ y,
        (𝔼 c : K → Bool, if x ∈ keepLeft z k₀ c ∧ y ∈ keepRight z k₀ c then (1 : ℝ) else 0) *
          C (x, y) ^ 2 := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun y _ => ?_)
    by_cases hint : isInterior z k₀ (x, y)
    · simp only [interiorMat, if_pos hint]
      exact mul_le_mul_of_nonneg_right (interior_survive_prob z k₀ hint) (sq_nonneg _)
    · simp only [interiorMat, if_neg hint, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (expect_nonneg (fun c _ => by split <;> norm_num)) (sq_nonneg _)
  linarith

/-- For any row-to-column selector `f`, the `ℓ₁` sum of selected interior entries is at most `4 d`. -/
theorem Isolated.interior_sum_selector {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) (f : I × K → J × K) :
    ∑ x : I × K, |interiorMat z k₀ C (x, f x)| ≤ 4 * C (left z k₀, right z k₀) := by
  have hexp :
      (𝔼 c : K → Bool,
        ∑ x, |maskMat (keepLeft z k₀ c) (keepRight z k₀ c) C (x, f x)|) ≤
        C (left z k₀, right z k₀) :=
    expect_le univ_nonempty (fun c _ => (h.keep_signed_bound k₀ c).sum_selector f)
  have hcomm :
      (𝔼 c : K → Bool,
        ∑ x, |maskMat (keepLeft z k₀ c) (keepRight z k₀ c) C (x, f x)|) =
      ∑ x,
        (𝔼 c : K → Bool, if x ∈ keepLeft z k₀ c ∧ f x ∈ keepRight z k₀ c then (1 : ℝ) else 0) *
          |C (x, f x)| := by
    rw [expect_sum_comm]
    refine sum_congr rfl (fun x _ => ?_)
    rw [expect_mul]
    refine expect_congr rfl (fun c _ => ?_)
    unfold maskMat
    split <;> simp
  rw [hcomm] at hexp
  have hlow :
      (1 / 4 : ℝ) * ∑ x : I × K, |interiorMat z k₀ C (x, f x)| ≤
      ∑ x,
        (𝔼 c : K → Bool, if x ∈ keepLeft z k₀ c ∧ f x ∈ keepRight z k₀ c then (1 : ℝ) else 0) *
          |C (x, f x)| := by
    rw [mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    by_cases hint : isInterior z k₀ (x, f x)
    · simp only [interiorMat, if_pos hint]
      exact mul_le_mul_of_nonneg_right (interior_survive_prob z k₀ hint) (abs_nonneg _)
    · simp only [interiorMat, if_neg hint, abs_zero, mul_zero]
      exact mul_nonneg (expect_nonneg (fun c _ => by split <;> norm_num)) (abs_nonneg _)
  linarith

/-- Squared sum of all off-matching entries is at most `6 d²` for any anchor `k₀`. -/
theorem Isolated.offMatching_sum_sq_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ p : (I × K) × (J × K), offMatching z C p ^ 2 ≤ 6 * C (left z k₀, right z k₀) ^ 2 := by
  let x₀ := left z k₀
  let y₀ := right z k₀
  let d := C (x₀, y₀)
  have hsplit :
      (∑ p : (I × K) × (J × K), offMatching z C p ^ 2) =
        (∑ y ∈ univ.erase y₀, C (x₀, y) ^ 2) +
        (∑ x ∈ univ.erase x₀, C (x, y₀) ^ 2) +
        ∑ p : (I × K) × (J × K), interiorMat z k₀ C p ^ 2 := by
    have hL :
        (∑ y ∈ univ.erase y₀, C (x₀, y) ^ 2) =
          ∑ p : (I × K) × (J × K), if p.1 = x₀ ∧ p.2 ≠ y₀ then C p ^ 2 else 0 := by
      rw [Fintype.sum_prod_type, sum_eq_single x₀]
      · rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext y; simp
      · intro x _ hx
        exact sum_eq_zero (fun y _ => if_neg (fun h => hx h.1))
      · simp
    have hR :
        (∑ x ∈ univ.erase x₀, C (x, y₀) ^ 2) =
          ∑ p : (I × K) × (J × K), if p.1 ≠ x₀ ∧ p.2 = y₀ then C p ^ 2 else 0 := by
      rw [Fintype.sum_prod_type, sum_comm, sum_eq_single y₀]
      · rw [← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext x; simp
      · intro y _ hy
        exact sum_eq_zero (fun x _ => if_neg (fun h => hy h.2))
      · simp
    rw [hL, hR, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun ⟨x, y⟩ _ => ?_)
    dsimp only [x₀, y₀]
    by_cases hx : x = left z k₀
    · subst hx
      by_cases hy : y = right z k₀
      · subst hy
        have hm : isMatching z (left z k₀, right z k₀) := ⟨rfl, rfl, rfl⟩
        simp [offMatching, interiorMat, isInterior, hm]
      · have hnm : ¬ isMatching z (left z k₀, y) := not_isMatching_left_anchor z k₀ hy
        simp [offMatching, interiorMat, isInterior, hy, hnm]
    · by_cases hy : y = right z k₀
      · subst hy
        have hnm : ¬ isMatching z (x, right z k₀) := not_isMatching_right_anchor z k₀ hx
        simp [offMatching, interiorMat, isInterior, hx, hnm]
      · by_cases hm : isMatching z (x, y)
        · simp [offMatching, interiorMat, isInterior, hx, hy, hm]
        · simp [offMatching, interiorMat, isInterior, hx, hy, hm]
  have h1 : ∑ y ∈ univ.erase y₀, C (x₀, y) ^ 2 ≤ d ^ 2 := by
    calc ∑ y ∈ univ.erase y₀, C (x₀, y) ^ 2
        ≤ (∑ y ∈ univ.erase y₀, |C (x₀, y)|) ^ 2 := sum_sq_le_sq_sum_abs _ _
      _ ≤ d ^ 2 := pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _))
          (h.left_strip_l1 k₀).le 2
  have h2 : ∑ x ∈ univ.erase x₀, C (x, y₀) ^ 2 ≤ d ^ 2 := by
    calc ∑ x ∈ univ.erase x₀, C (x, y₀) ^ 2
        ≤ (∑ x ∈ univ.erase x₀, |C (x, y₀)|) ^ 2 := sum_sq_le_sq_sum_abs _ _
      _ ≤ d ^ 2 := pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _))
          (h.right_strip_l1 k₀).le 2
  have h3 := h.interior_sum_sq k₀
  linarith

/-- For any selector `f`, `∑ x, |offMatching z C (x, f x)| ≤ 6 d` for any anchor `k₀`. -/
theorem Isolated.offMatching_sum_selector_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) (f : I × K → J × K) :
    ∑ x : I × K, |offMatching z C (x, f x)| ≤ 6 * C (left z k₀, right z k₀) := by
  let x₀ := left z k₀
  let y₀ := right z k₀
  rw [← add_sum_erase _ _ (mem_univ x₀)]
  have hx₀ : |offMatching z C (x₀, f x₀)| ≤ ∑ y ∈ univ.erase y₀, |C (x₀, y)| := by
    by_cases hf : f x₀ = y₀
    · rw [hf]
      have hm : isMatching z (x₀, y₀) := ⟨rfl, rfl, rfl⟩
      simp only [offMatching, if_pos hm, abs_zero]
      exact sum_nonneg (fun _ _ => abs_nonneg _)
    · have hnm : ¬ isMatching z (x₀, f x₀) := not_isMatching_left_anchor z k₀ hf
      simp only [offMatching, if_neg hnm]
      exact single_le_sum (fun y _ => abs_nonneg (C (x₀, y))) (mem_erase.mpr ⟨hf, mem_univ _⟩)
  have hrest :
      (∑ x ∈ univ.erase x₀, |offMatching z C (x, f x)|) ≤
        (∑ x ∈ univ.erase x₀, |C (x, y₀)|) +
        ∑ x ∈ univ.erase x₀, |interiorMat z k₀ C (x, f x)| := by
    rw [← sum_add_distrib]
    refine sum_le_sum (fun x hx => ?_)
    have hne : x ≠ x₀ := ne_of_mem_erase hx
    by_cases hf : f x = y₀
    · rw [hf]
      have hnm : ¬ isMatching z (x, y₀) := not_isMatching_right_anchor z k₀ hne
      simp only [offMatching, if_neg hnm]
      linarith [abs_nonneg (interiorMat z k₀ C (x, y₀))]
    · by_cases hm : isMatching z (x, f x)
      · simp only [offMatching, if_pos hm, abs_zero]
        exact add_nonneg (abs_nonneg _) (abs_nonneg _)
      · have hint : isInterior z k₀ (x, f x) := ⟨hne, hf, hm⟩
        simp only [offMatching, if_neg hm, interiorMat, if_pos hint]
        linarith [abs_nonneg (C (x, y₀))]
  have hint_le :
      (∑ x ∈ univ.erase x₀, |interiorMat z k₀ C (x, f x)|) ≤
        ∑ x : I × K, |interiorMat z k₀ C (x, f x)| :=
    sum_le_univ_sum_of_nonneg (fun x => abs_nonneg _)
  have hL := (h.left_strip_l1 k₀).le
  have hR := (h.right_strip_l1 k₀).le
  have hI := h.interior_sum_selector k₀ f
  linarith

/-- Sum of row max abs of off-matching entries is at most `6 d` for any anchor `k₀`. -/
theorem Isolated.offMatching_sum_rowMax_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ x : I × K, rowMax (offMatching z C) x ≤ 6 * C (left z k₀, right z k₀) := by
  have hY : (univ : Finset (J × K)).Nonempty := ⟨right z k₀, mem_univ _⟩
  choose f hf using fun x : I × K => exists_rowMax_attained hY (offMatching z C) x
  have heq : (∑ x : I × K, rowMax (offMatching z C) x) =
      ∑ x : I × K, |offMatching z C (x, f x)| :=
    sum_congr rfl (fun x _ => (hf x).symm)
  rw [heq]
  exact h.offMatching_sum_selector_at k₀ f

/-- Sum of column max abs of off-matching entries is at most `6 d` for any anchor `k₀`. -/
theorem Isolated.offMatching_sum_colMax_at {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) (k₀ : K) :
    ∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y ≤ 6 * C (left z k₀, right z k₀) := by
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
  simpa [left, right, Function.comp_apply] using h.transpose.offMatching_sum_rowMax_at k₀

/-- The minimum matching anchor value `d = min_k C (left z k, right z k)`. -/
def minAnchor [Nonempty K] (z : I × J) (C : (I × K) × (J × K) → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun k => C (left z k, right z k))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma exists_minAnchor_index [Nonempty K] (z : I × J) (C : (I × K) × (J × K) → ℝ) :
    ∃ k₀ : K, C (left z k₀, right z k₀) = minAnchor z C := by
  obtain ⟨k₀, _, hk₀⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset K).Nonempty)
    (fun k => C (left z k, right z k))
  exact ⟨k₀, hk₀.symm⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma minAnchor_le [Nonempty K] (z : I × J) (C : (I × K) × (J × K) → ℝ) (k : K) :
    minAnchor z C ≤ C (left z k, right z k) :=
  inf'_le (fun k => C (left z k, right z k)) (mem_univ k)

lemma Isolated.minAnchor_pos [Nonempty K] {z : I × J} {C : (I × K) × (J × K) → ℝ}
    (h : Isolated z C) : 0 < minAnchor z C := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  rw [← hk₀]
  exact h.positive k₀

/-- Main `6 d²` theorem using the minimum matching anchor `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_sq_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ p : (I × K) × (J × K), offMatching z C p ^ 2 ≤ 6 * minAnchor z C ^ 2 := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  rw [← hk₀]
  exact h.offMatching_sum_sq_at k₀

/-- Main `6 d` row-max theorem using the minimum matching anchor `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_rowMax_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ x : I × K, rowMax (offMatching z C) x ≤ 6 * minAnchor z C := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  rw [← hk₀]
  exact h.offMatching_sum_rowMax_at k₀

/-- Main `6 d` column-max theorem using the minimum matching anchor `d = minAnchor z C`. -/
theorem Isolated.offMatching_sum_colMax_min [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y ≤ 6 * minAnchor z C := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  rw [← hk₀]
  exact h.offMatching_sum_colMax_at k₀

/-- Combined package: given `Isolated z C`, there exists a minimum matching anchor `k₀`
of positive size `d = C (left z k₀, right z k₀)` bounding the squared off-matching sum
by `6 d²` and both row-max and column-max off-matching sums by `6 d`. -/
theorem Isolated.exists_min_anchor_bounds [Nonempty K] {z : I × J}
    {C : (I × K) × (J × K) → ℝ} (h : Isolated z C) :
    ∃ k₀ : K,
      0 < C (left z k₀, right z k₀) ∧
      (∀ k : K, C (left z k₀, right z k₀) ≤ C (left z k, right z k)) ∧
      (∑ p : (I × K) × (J × K), offMatching z C p ^ 2 ≤ 6 * C (left z k₀, right z k₀) ^ 2) ∧
      (∑ x : I × K, rowMax (offMatching z C) x ≤ 6 * C (left z k₀, right z k₀)) ∧
      (∑ y : J × K, rowMax (offMatching z C ∘ Prod.swap) y ≤ 6 * C (left z k₀, right z k₀)) := by
  obtain ⟨k₀, hk₀⟩ := exists_minAnchor_index z C
  refine ⟨k₀, h.positive k₀, ?_, h.offMatching_sum_sq_at k₀,
    h.offMatching_sum_rowMax_at k₀, h.offMatching_sum_colMax_at k₀⟩
  intro k
  rw [hk₀]
  exact minAnchor_le z C k

/-- Direct corollary after pairing the checkerboard via `UniqueThreshold.isolated`. -/
theorem UniqueThreshold.paired_offMatching_bounds {L : Type*} [Fintype L] [Nonempty K]
    {e : K × Bool → L} (he : Function.Injective e)
    {z : I × J} {A : (I × L) × (J × L) → ℝ} (h : UniqueThreshold z A) :
    0 < minAnchor z (paired e A) ∧
    (∑ p : (I × K) × (J × K), offMatching z (paired e A) p ^ 2 ≤
      6 * minAnchor z (paired e A) ^ 2) ∧
    (∑ x : I × K, rowMax (offMatching z (paired e A)) x ≤
      6 * minAnchor z (paired e A)) ∧
    (∑ y : J × K, rowMax (offMatching z (paired e A) ∘ Prod.swap) y ≤
      6 * minAnchor z (paired e A)) := by
  have hi := h.isolated he
  exact ⟨hi.minAnchor_pos, hi.offMatching_sum_sq_min,
    hi.offMatching_sum_rowMax_min, hi.offMatching_sum_colMax_min⟩

end SixBounds

#print axioms Isolated.left_strip_l1
#print axioms Isolated.right_strip_l1
#print axioms Isolated.keep_signed_bound
#print axioms interior_survive_prob
#print axioms Isolated.interior_sum_sq
#print axioms Isolated.interior_sum_selector
#print axioms Isolated.offMatching_sum_sq_at
#print axioms Isolated.offMatching_sum_rowMax_at
#print axioms Isolated.offMatching_sum_colMax_at
#print axioms Isolated.offMatching_sum_sq_min
#print axioms Isolated.offMatching_sum_rowMax_min
#print axioms Isolated.offMatching_sum_colMax_min
#print axioms Isolated.exists_min_anchor_bounds
#print axioms UniqueThreshold.paired_offMatching_bounds

end Simultaneous
