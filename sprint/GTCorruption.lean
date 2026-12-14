import GT

/-!
Rectangle-to-adaptive real comparison transfer for a generic signed matrix
`w : α → β → ℝ`.

If every combinatorial rectangle `A × B` satisfies
`∑ a ∈ A, ∑ b ∈ B, w a b ≤ L * (#A * #B)^(7/12)` with `L ≥ 0`, then for any
depth-`h` adaptive weak real comparison tree with `Bool` leaves, the sum of
`w` over accepted pairs in `A × B` is at most `100^h * L * (#A * #B)^(7/12)`.

The inductive core uses the equivalent 12th-power polynomial cap
`0 ≤ s → s^12 ≤ (100^12)^h * L^12 * (#A * #B)^7` with integer cardinalities,
handling signed weights, empty sides, singletons, and arbitrary ties.
-/
noncomputable section
namespace GTCorruption
open Finset QueryTree

variable {α β : Type} {h : ℕ}

/-- Sum of a signed matrix `w` over the combinatorial rectangle `A × B`. -/
def rectSum (w : α → β → ℝ) (A : Finset α) (B : Finset β) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, w a b

/-- Sum of `w` over pairs `(a, b) ∈ A × B` accepted (`true`) by `tree`. -/
def acceptSum (w : α → β → ℝ) (tree : Tree α β Bool h)
    (A : Finset α) (B : Finset β) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, if tree.run a b then w a b else 0

/-- 12th-power polynomial form of `s ≤ 100^h * L * (a * b)^(7/12)`. -/
def cap (L : ℝ) (h a b : ℕ) (s : ℝ) : Prop :=
  0 ≤ s → s ^ 12 ≤ (100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7

theorem acceptSum_eq_sum_filter (w : α → β → ℝ) (tree : Tree α β Bool h)
    (A : Finset α) (B : Finset β) :
    acceptSum w tree A B =
      ∑ z ∈ (A ×ˢ B).filter (fun z => tree.run z.1 z.2), w z.1 z.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  rfl

theorem cap_zero (L : ℝ) (h a b : ℕ) : cap L h a b 0 := by
  intro _
  have hrhs : (0 : ℝ) ≤ (100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7 := by positivity
  simpa using hrhs

theorem cap_mono {L : ℝ} {h₁ h₂ a₁ a₂ b₁ b₂ : ℕ} {s : ℝ}
    (hh : h₁ ≤ h₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : cap L h₁ a₁ b₁ s) :
    cap L h₂ a₂ b₂ s := by
  intro hs
  have hpow : (100 ^ 12 : ℝ) ^ h₁ ≤ (100 ^ 12 : ℝ) ^ h₂ :=
    pow_le_pow_right₀ (by norm_num) hh
  have hab : ((a₁ : ℝ) * b₁) ^ 7 ≤ ((a₂ : ℝ) * b₂) ^ 7 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 7
    exact mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb) (by positivity) (by positivity)
  calc
    s ^ 12 ≤ (100 ^ 12 : ℝ) ^ h₁ * L ^ 12 * ((a₁ : ℝ) * b₁) ^ 7 := hc hs
    _ ≤ (100 ^ 12 : ℝ) ^ h₂ * L ^ 12 * ((a₁ : ℝ) * b₁) ^ 7 := by
      gcongr
    _ ≤ (100 ^ 12 : ℝ) ^ h₂ * L ^ 12 * ((a₂ : ℝ) * b₂) ^ 7 := by
      gcongr

theorem cap_iff_le {L : ℝ} (hL : 0 ≤ L) (h a b : ℕ) (s : ℝ) :
    cap L h a b s ↔ s ≤ (100 : ℝ) ^ h * L * ((a : ℝ) * b) ^ (7 / 12 : ℝ) := by
  set R : ℝ := (100 : ℝ) ^ h * L * ((a : ℝ) * b) ^ (7 / 12 : ℝ)
  have hR0 : 0 ≤ R := by positivity
  have hR12 : R ^ 12 = (100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7 := by
    have hab : (0 : ℝ) ≤ (a : ℝ) * b := by positivity
    have hrpow : (((a : ℝ) * b) ^ (7 / 12 : ℝ)) ^ (12 : ℕ) = ((a : ℝ) * b) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast (((a : ℝ) * b) ^ (7 / 12 : ℝ)) 12,
          ← Real.rpow_mul hab, show (7 / 12 : ℝ) * (12 : ℕ) = (7 : ℕ) by norm_num,
          Real.rpow_natCast]
    have h100 : ((100 : ℝ) ^ h) ^ 12 = (100 ^ 12 : ℝ) ^ h := by
      rw [← pow_mul, mul_comm h 12, pow_mul]
    simp only [R, mul_pow, hrpow, h100]
  constructor
  · intro hc
    by_cases hs : 0 ≤ s
    · exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) hR0 (by rw [hR12]; exact hc hs)
    · linarith
  · intro hle hs
    rw [← hR12]
    exact pow_le_pow_left₀ hs hle 12

private theorem cap_cross {L : ℝ} {h a b i j : ℕ} {s e : ℝ}
    (bad : ¬ cap L (h + 1) a b s) (child : cap L h i j e)
    (ia : i ≤ a) (jb : j ≤ b) : 100 * e < s := by
  simp only [cap, Classical.not_imp, not_le] at bad
  obtain ⟨hs0, hsgt⟩ := bad
  have hrhs0 : (0 : ℝ) ≤ (100 ^ 12 : ℝ) ^ (h + 1) * L ^ 12 * ((a : ℝ) * b) ^ 7 := by positivity
  have hspos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with rfl | hlt
    · simp at hsgt
      linarith
    · exact hlt
  by_cases he : 0 ≤ e
  · have hchild := child he
    have hij : ((i : ℝ) * j) ^ 7 ≤ ((a : ℝ) * b) ^ 7 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 7
      exact mul_le_mul (by exact_mod_cast ia) (by exact_mod_cast jb) (by positivity) (by positivity)
    have hpow : (100 * e) ^ 12 < s ^ 12 := by
      calc
        (100 * e) ^ 12 = (100 ^ 12 : ℝ) * e ^ 12 := by ring
        _ ≤ (100 ^ 12 : ℝ) * ((100 ^ 12 : ℝ) ^ h * L ^ 12 * ((i : ℝ) * j) ^ 7) := by
          gcongr
        _ = (100 ^ 12 : ℝ) ^ (h + 1) * L ^ 12 * ((i : ℝ) * j) ^ 7 := by
          rw [pow_succ]; ring
        _ ≤ (100 ^ 12 : ℝ) ^ (h + 1) * L ^ 12 * ((a : ℝ) * b) ^ 7 := by
          gcongr
        _ < s ^ 12 := hsgt
    by_contra! hge
    have hge_pow : s ^ 12 ≤ (100 * e) ^ 12 := pow_le_pow_left₀ hs0 hge 12
    linarith
  · linarith

private theorem cap_same {L : ℝ} {h a b i j : ℕ} {s e : ℝ}
    (bad : ¬ cap L h a b s) (child : cap L h i j e)
    (ia : 3 * i ≤ 2 * a) (jb : j ≤ b) :
    100 * e * ((a : ℝ) * b) ≤ 49 * s * ((i : ℝ) * b + a * j) := by
  simp only [cap, Classical.not_imp, not_le] at bad
  obtain ⟨hs0, hsgt⟩ := bad
  by_cases he : 0 ≤ e
  · have hchild := child he
    have hrel : e ^ 12 * ((a : ℝ) * b) ^ 7 ≤ s ^ 12 * ((i : ℝ) * j) ^ 7 := by
      calc
        e ^ 12 * ((a : ℝ) * b) ^ 7
          ≤ ((100 ^ 12 : ℝ) ^ h * L ^ 12 * ((i : ℝ) * j) ^ 7) * ((a : ℝ) * b) ^ 7 :=
            mul_le_mul_of_nonneg_right hchild (by positivity)
        _ = ((100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7) * ((i : ℝ) * j) ^ 7 := by ring
        _ ≤ s ^ 12 * ((i : ℝ) * j) ^ 7 :=
            mul_le_mul_of_nonneg_right hsgt.le (by positivity)
    have hia : (3 : ℝ) * i ≤ 2 * a := by exact_mod_cast ia
    have hjb : (j : ℝ) ≤ b := by exact_mod_cast jb
    have harea : 3 * ((i : ℝ) * j) ≤ 2 * ((a : ℝ) * b) := by nlinarith
    have hamgm : 4 * ((i : ℝ) * j) * ((a : ℝ) * b) ≤ ((i : ℝ) * b + a * j) ^ 2 := by
      nlinarith [sq_nonneg ((i : ℝ) * b - a * j)]
    have hconst : (100 : ℝ) ^ 24 * 2 ^ 2 ≤ 3 ^ 2 * 49 ^ 24 * 4 ^ 12 := by norm_num
    apply le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3 ^ 2)
    calc
      (3 : ℝ) ^ 2 * (100 * e * ((a : ℝ) * b)) ^ 24
        = 3 ^ 2 * 100 ^ 24 * ((a : ℝ) * b) ^ 10 * (e ^ 12 * ((a : ℝ) * b) ^ 7) ^ 2 := by ring
      _ ≤ 3 ^ 2 * 100 ^ 24 * ((a : ℝ) * b) ^ 10 * (s ^ 12 * ((i : ℝ) * j) ^ 7) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrel 2) (by positivity)
      _ = 100 ^ 24 * s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 10 * (3 * ((i : ℝ) * j)) ^ 2 := by ring
      _ ≤ 100 ^ 24 * s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 10 * (2 * ((a : ℝ) * b)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harea 2) (by positivity)
      _ = (100 ^ 24 * 2 ^ 2) * (s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 12) := by ring
      _ ≤ (3 ^ 2 * 49 ^ 24 * 4 ^ 12) * (s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 12) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 3 ^ 2 * 49 ^ 24 * s ^ 24 * (4 * ((i : ℝ) * j) * ((a : ℝ) * b)) ^ 12 := by ring
      _ ≤ 3 ^ 2 * 49 ^ 24 * s ^ 24 * (((i : ℝ) * b + a * j) ^ 2) ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hamgm 12) (by positivity)
      _ = 3 ^ 2 * (49 * s * ((i : ℝ) * b + a * j)) ^ 24 := by ring
  · have h1 : 100 * e * ((a : ℝ) * b) ≤ 0 := by nlinarith [show (0 : ℝ) ≤ (a : ℝ) * b by positivity]
    have h2 : 0 ≤ 49 * s * ((i : ℝ) * b + a * j) := by positivity
    linarith

theorem cap_combine {L : ℝ} {h a b a₀ a₁ b₀ b₁ : ℕ} {u v w z s : ℝ}
    (ha : a₀ + a₁ = a) (hb : b₀ + b₁ = b)
    (hpos : 0 < a * b) (h0 : 3 * a₀ ≤ 2 * a) (h1 : 3 * a₁ ≤ 2 * a)
    (hs : u + v + w + z = s)
    (hu : cap L (h + 1) a₀ b₀ u) (hv : cap L h a₀ b₁ v)
    (hw : cap L h a₁ b₀ w) (hz : cap L (h + 1) a₁ b₁ z) :
    cap L (h + 1) a b s := by
  by_contra bad
  have hlow := cap_same bad hu h0 (by omega)
  have hhigh := cap_same bad hz h1 (by omega)
  have hv' := cap_cross bad hv (by omega) (by omega)
  have hw' := cap_cross bad hw (by omega) (by omega)
  have haR : (a₀ : ℝ) + a₁ = a := by exact_mod_cast ha
  have hbR : (b₀ : ℝ) + b₁ = b := by exact_mod_cast hb
  have hab_pos : (0 : ℝ) < (a : ℝ) * b := by
    have : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by exact_mod_cast hpos
    simpa [Nat.cast_mul] using this
  have hdiag_mul : 100 * (u + z) * ((a : ℝ) * b) ≤ 98 * s * ((a : ℝ) * b) := by
    calc
      100 * (u + z) * ((a : ℝ) * b)
        = 100 * u * ((a : ℝ) * b) + 100 * z * ((a : ℝ) * b) := by ring
      _ ≤ 49 * s * ((a₀ : ℝ) * b + a * b₀) + 49 * s * ((a₁ : ℝ) * b + a * b₁) :=
          add_le_add hlow hhigh
      _ = 49 * s * (((a₀ : ℝ) + a₁) * b + a * ((b₀ : ℝ) + b₁)) := by ring
      _ = 98 * s * ((a : ℝ) * b) := by rw [haR, hbR]; ring
  have hdiag : 100 * (u + z) ≤ 98 * s := le_of_mul_le_mul_right hdiag_mul hab_pos
  linarith

private theorem acceptSum_parts [DecidableEq α] [DecidableEq β]
    (w : α → β → ℝ) (tree : Tree α β Bool h)
    {A A₀ A₁ : Finset α} {B B₀ B₁ : Finset β}
    (da : Disjoint A₀ A₁) (ua : A₀ ∪ A₁ = A)
    (db : Disjoint B₀ B₁) (ub : B₀ ∪ B₁ = B) :
    acceptSum w tree A₀ B₀ + acceptSum w tree A₀ B₁ +
      acceptSum w tree A₁ B₀ + acceptSum w tree A₁ B₁ =
      acceptSum w tree A B := by
  unfold acceptSum
  rw [← ua, ← ub, Finset.sum_union da]
  simp only [Finset.sum_union db, Finset.sum_add_distrib]
  ring

private theorem acceptSum_leaf (w : α → β → ℝ) {L : ℝ}
    (hrect : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B))
    (res : Bool) (A : Finset α) (B : Finset β) :
    cap L 0 #A #B (acceptSum w (Tree.leaf res) A B) := by
  cases res
  · simp only [acceptSum, Tree.run, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
    exact cap_zero L 0 #A #B
  · simpa only [acceptSum, rectSum, Tree.run, ↓reduceIte] using hrect A B

private theorem acceptSum_singleton (w : α → β → ℝ) {L : ℝ}
    (hrect : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B))
    (tree : Tree α β Bool h) (a₀ : α) (B : Finset β) :
    cap L h #({a₀} : Finset α) #B (acceptSum w tree {a₀} B) := by
  let B' := B.filter (fun b => tree.run a₀ b)
  have hsum : acceptSum w tree {a₀} B = rectSum w {a₀} B' := by
    simp [acceptSum, rectSum, B', Finset.sum_filter]
  rw [hsum]
  exact cap_mono (Nat.zero_le h) le_rfl (card_filter_le _ _) (hrect {a₀} B')

/-- Main 12th-power cap transfer from rectangles to depth-`h` adaptive weak real comparison trees. -/
theorem acceptSum_cap (w : α → β → ℝ) {L : ℝ}
    (hrect : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B))
    (tree : Tree α β Bool h) (A : Finset α) (B : Finset β) :
    cap L h #A #B (acceptSum w tree A B) := by
  classical
  induction tree generalizing A B with
  | leaf res => exact acceptSum_leaf w hrect res A B
  | @ask h f g yes no hy hn =>
    generalize hsize : #A = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m ih =>
      subst m
      by_cases hB : B = ∅
      · subst hB
        simp only [acceptSum, sum_empty, sum_const_zero]
        exact cap_zero L (h + 1) #A 0
      by_cases hA : 2 ≤ #A
      · obtain ⟨A₀, A₁, cut, da, ua, h0, h1, low, high⟩ := MedianSplit.split A f hA
        let B₀ := B.filter (fun b => g b ≤ cut)
        let B₁ := B \ B₀
        have db : Disjoint B₀ B₁ := disjoint_sdiff
        have ub : B₀ ∪ B₁ = B := union_sdiff_of_subset (filter_subset _ _)
        have ca : #A₀ + #A₁ = #A := (card_union_of_disjoint da).symm.trans (congrArg card ua)
        have cb : #B₀ + #B₁ = #B := (card_union_of_disjoint db).symm.trans (congrArg card ub)
        have hpos : 0 < #A * #B := Nat.mul_pos (by omega) (card_pos.mpr (nonempty_iff_ne_empty.mpr hB))
        have hno : acceptSum w (Tree.ask f g yes no) A₀ B₁ = acceptSum w no A₀ B₁ := by
          unfold acceptSum
          refine sum_congr rfl fun a haa => sum_congr rfl fun b hbb => ?_
          have ht : ¬ g b ≤ f a := fun hba =>
            (mem_sdiff.mp hbb).2 (mem_filter.mpr ⟨sdiff_subset hbb, hba.trans (low a haa)⟩)
          simp only [Tree.run, if_neg ht]
        have hyes : acceptSum w (Tree.ask f g yes no) A₁ B₀ = acceptSum w yes A₁ B₀ := by
          unfold acceptSum
          refine sum_congr rfl fun a haa => sum_congr rfl fun b hbb => ?_
          have ht : g b ≤ f a := (mem_filter.mp hbb).2.trans (high a haa)
          simp only [Tree.run, if_pos ht]
        exact cap_combine ca cb hpos h0 h1 (acceptSum_parts w _ da ua db ub)
          (ih #A₀ (by omega) A₀ B₀ rfl)
          (hno ▸ hn A₀ B₁)
          (hyes ▸ hy A₁ B₀)
          (ih #A₁ (by omega) A₁ B₁ rfl)
      · have hle1 : #A = 0 ∨ #A = 1 := by omega
        rcases hle1 with hA0 | hA1
        · have hAe : A = ∅ := card_eq_zero.mp hA0
          subst hAe
          simp only [acceptSum, sum_empty]
          exact cap_zero L (h + 1) 0 #B
        · obtain ⟨a₀, rfl⟩ := card_eq_one.mp hA1
          exact acceptSum_singleton w hrect (Tree.ask f g yes no) a₀ B

/-- Main `(7/12 : ℝ)` rectangle-to-comparison-tree bound with integer cardinalities. -/
theorem acceptSum_le (w : α → β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hrect : ∀ A : Finset α, ∀ B : Finset β,
      rectSum w A B ≤ L * ((#A : ℝ) * #B) ^ (7 / 12 : ℝ))
    (tree : Tree α β Bool h) (A : Finset α) (B : Finset β) :
    acceptSum w tree A B ≤ (100 : ℝ) ^ h * L * ((#A : ℝ) * #B) ^ (7 / 12 : ℝ) := by
  have hrect_cap : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B) := by
    intro A B
    rw [cap_iff_le hL]
    simpa only [pow_zero, one_mul] using hrect A B
  exact (cap_iff_le hL h #A #B _).mp (acceptSum_cap w hrect_cap tree A B)

/-- Marginal-density form over finite nonempty types. -/
theorem acceptSum_density_le [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (w : α → β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hrect : ∀ A : Finset α, ∀ B : Finset β,
      rectSum w A B ≤ L * (((#A : ℝ) / Fintype.card α) * ((#B : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ))
    (tree : Tree α β Bool h) (A : Finset α) (B : Finset β) :
    acceptSum w tree A B ≤
      (100 : ℝ) ^ h * L * (((#A : ℝ) / Fintype.card α) * ((#B : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ) := by
  set D : ℝ := ((Fintype.card α : ℝ) * Fintype.card β) ^ (7 / 12 : ℝ)
  have hDpos : 0 < D := by
    have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
    have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
    exact Real.rpow_pos_of_pos (mul_pos hα hβ) _
  have hrewrite : ∀ (X : Finset α) (Y : Finset β),
      (((X.card : ℝ) / Fintype.card α) * ((Y.card : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ) =
        ((X.card : ℝ) * Y.card) ^ (7 / 12 : ℝ) / D := by
    intro X Y
    have heq : ((X.card : ℝ) / Fintype.card α) * ((Y.card : ℝ) / Fintype.card β) =
        ((X.card : ℝ) * Y.card) / ((Fintype.card α : ℝ) * Fintype.card β) := by ring
    rw [heq, Real.div_rpow (by positivity) (by positivity)]
  have hL' : 0 ≤ L / D := div_nonneg hL hDpos.le
  have hrect' : ∀ X : Finset α, ∀ Y : Finset β,
      rectSum w X Y ≤ (L / D) * ((#X : ℝ) * #Y) ^ (7 / 12 : ℝ) := by
    intro X Y
    have h1 := hrect X Y
    rw [hrewrite X Y] at h1
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using h1
  have hres := acceptSum_le w hL' hrect' tree A B
  rw [hrewrite A B]
  calc
    acceptSum w tree A B ≤ (100 : ℝ) ^ h * (L / D) * ((#A : ℝ) * #B) ^ (7 / 12 : ℝ) := hres
    _ = (100 : ℝ) ^ h * L * (((#A : ℝ) * #B) ^ (7 / 12 : ℝ) / D) := by ring

/-- Full-matrix (`univ × univ`) specialization of `acceptSum_density_le`. -/
theorem acceptSum_univ_le [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (w : α → β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hrect : ∀ A : Finset α, ∀ B : Finset β,
      rectSum w A B ≤ L * (((#A : ℝ) / Fintype.card α) * ((#B : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ))
    (tree : Tree α β Bool h) :
    acceptSum w tree univ univ ≤ (100 : ℝ) ^ h * L := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := α)
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := β)
  have h := acceptSum_density_le w hL hrect tree univ univ
  simpa only [card_univ, div_self hα, div_self hβ, mul_one, Real.one_rpow] using h

end GTCorruption
end
