import Six

/-!
Unpaired two-designated-anchor reduction for real mixed thresholds with arbitrary
one-party summands under the local zero-or-one-witness promise (`UniqueThreshold`).

Directly formalizes the core reduction on the original (unpaired) mixed matrix `A`:
1. Original unpaired positivity (`UnpairedIsolated` from `UniqueThreshold`):
   for distinct inner indices `i ≠ j` and ternary vectors taking `+1` at `i`, `-1` at `j`,
   and disjoint on all other designated pairs, `0 < mixed A u v`, and in particular
   `0 < Δ(i, j) = A(x_i, y_i) + A(x_j, y_j) - A(x_i, y_j) - A(x_j, y_i)`.
2. Signed interior bound: for ternary `a, b` omitting `{x_i, x_j, y_i, y_j}` and disjoint
   at all designated pairs, `|mixed A a b| < Δ(i, j)`.
3. Two-designated-anchor rectangle and random-retention bounds: omitting both anchor rows
   and columns and retaining one random endpoint per remaining designated pair yields
   `SignedBoundLt` with bound `Δ(i, j)` and survival probability `≥ 1/4` on every
   two-anchor interior off-matching entry.
4. At most three bad diagonals relative to `minΔ / 4` (for `≤` and hence `<`) among the
   remaining designated entries `l ∉ {i₀, j₀}` at a minimizing pair `(i₀, j₀)`.
5. Squared interior bound: `< 4 * minΔ²` unscaled and `< 64` after scaling by `4 / minΔ`.
-/

noncomputable section
namespace Simultaneous
open Finset
open scoped BigOperators

section Helpers

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Positive binary part of a real-valued vector (1 where the entry is 1, else 0). -/
def posPart (u : X → ℝ) (x : X) : ℝ := if u x = 1 then 1 else 0

/-- Negative binary part of a real-valued vector (1 where the entry is -1, else 0). -/
def negPart (u : X → ℝ) (x : X) : ℝ := if u x = -1 then 1 else 0

omit [Fintype X] in
lemma binary_posPart (u : X → ℝ) : binary (posPart u) := by
  intro x
  unfold posPart
  split <;> simp

omit [Fintype X] in
lemma binary_negPart (u : X → ℝ) : binary (negPart u) := by
  intro x
  unfold negPart
  split <;> simp

omit [Fintype X] in
lemma posPart_eq_one_iff (u : X → ℝ) (x : X) : posPart u x = 1 ↔ u x = 1 := by
  unfold posPart
  split_ifs with h <;> simp [h]

omit [Fintype X] in
lemma negPart_eq_one_iff (u : X → ℝ) (x : X) : negPart u x = 1 ↔ u x = -1 := by
  unfold negPart
  split_ifs with h <;> simp [h]

omit [Fintype X] in
lemma ternary.posPart_sub_negPart {u : X → ℝ} (hu : ternary u) :
    posPart u - negPart u = u := by
  funext x
  rw [Pi.sub_apply]
  unfold posPart negPart
  rcases hu x with h | h | h <;> norm_num [h]

omit [Fintype X] in
lemma expect_lt_of_lt {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ} {c : ℝ}
    (h : ∀ x ∈ s, f x < c) : (𝔼 x ∈ s, f x) < c := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum : (∑ x ∈ s, f x) < ∑ _x ∈ s, c := Finset.sum_lt_sum_of_nonempty hs h
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [Finset.expect_eq_sum_div_card]
  exact (div_lt_iff₀ hcard).mpr (by linarith)

/-- Strict signed bilinear bound on a matrix `B`. -/
def SignedBoundLt (B : X × Y → ℝ) (δ : ℝ) : Prop :=
  ∀ (s : X → Bool) (t : Y → Bool),
    |∑ x, ∑ y, B (x, y) * (sg s x * sg t y)| < δ

lemma SignedBoundLt.toSignedBound {B : X × Y → ℝ} {δ : ℝ} (h : SignedBoundLt B δ) :
    SignedBound B δ :=
  fun s t => (h s t).le

lemma SignedBoundLt.sum_sq_lt [DecidableEq X] [DecidableEq Y]
    {B : X × Y → ℝ} {δ : ℝ} (h : SignedBoundLt B δ) :
    ∑ x, ∑ y, B (x, y) ^ 2 < δ ^ 2 := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt (h (fun _ => false) (fun _ => false))
  have hsq (s : X → Bool) (t : Y → Bool) :
      lin (fun y => lin (fun x => B (x, y)) s) t ^ 2 < δ ^ 2 := by
    have he : lin (fun y => lin (fun x => B (x, y)) s) t =
        ∑ x, ∑ y, B (x, y) * (sg s x * sg t y) := by
      simp only [lin, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
    rw [he, ← sq_abs, ← sq_abs δ, abs_of_pos hδ]
    exact pow_lt_pow_left₀ (h s t) (abs_nonneg _) (by decide)
  have hs (s : X → Bool) : ∑ y, lin (fun x => B (x, y)) s ^ 2 < δ ^ 2 := by
    rw [← sign_second]
    exact expect_lt_of_lt univ_nonempty (fun t _ => hsq s t)
  have htotal : (𝔼 s : X → Bool, ∑ y, lin (fun x => B (x, y)) s ^ 2) < δ ^ 2 :=
    expect_lt_of_lt univ_nonempty (fun s _ => hs s)
  rw [expect_sum_comm] at htotal
  simp_rw [sign_second] at htotal
  rwa [sum_comm] at htotal

end Helpers

section UnpairedReduction

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- Two-anchor difference `Δ(i, j) = A[e_{x_i} - e_{x_j}, e_{y_i} - e_{y_j}]`
on the original unpaired matrix `A`. -/
def unpairedDelta (z : I × J) (A : (I × L) × (J × L) → ℝ) (i j : L) : ℝ :=
  A (left z i, right z i) + A (left z j, right z j) -
  A (left z i, right z j) - A (left z j, right z i)

omit [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L] in
lemma unpairedDelta_symm (z : I × J) (A : (I × L) × (J × L) → ℝ) (i j : L) :
    unpairedDelta z A i j = unpairedDelta z A j i := by
  unfold unpairedDelta; ring

lemma unpairedDelta_eq_mixed (z : I × J) (A : (I × L) × (J × L) → ℝ) (i j : L) :
    unpairedDelta z A i j =
      mixed A (spike (left z i) - spike (left z j))
        (spike (right z i) - spike (right z j)) := by
  simp only [sub_eq_add_neg, mixed_add_left, mixed_add_right,
    mixed_neg_left, mixed_neg_right, mixed_spike, unpairedDelta]
  ring

/-- Original unpaired two-designated-anchor positivity on `A`. -/
def UnpairedIsolated (z : I × J) (A : (I × L) × (J × L) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ u v, ternary u → ternary v →
    u (left z i) = 1 → v (right z i) = 1 →
    u (left z j) = -1 → v (right z j) = -1 →
    (∀ l, l ≠ i → l ≠ j → u (left z l) = 0 ∨ v (right z l) = 0) →
    0 < mixed A u v

omit [DecidableEq I] [DecidableEq J] in
/-- Genuine local `UniqueThreshold` with arbitrary one-party functions `U, V` implies
original unpaired two-designated-anchor positivity on `A`. -/
theorem UniqueThreshold.unpairedIsolated {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UniqueThreshold z A) : UnpairedIsolated z A := by
  obtain ⟨U, V, hUV⟩ := h
  intro i j hij u v hu hv hui hvi huj hvj hdisj
  let fp := posPart u
  let fm := negPart u
  let gp := posPart v
  let gm := negPart v
  have hpp : ∀ l : L, fp (left z l) = 1 ∧ gp (right z l) = 1 ↔ l = i := by
    intro l
    constructor
    · rintro ⟨hl1, hl2⟩
      rw [posPart_eq_one_iff] at hl1 hl2
      by_contra hli
      by_cases hlj : l = j
      · subst hlj; linarith
      · rcases hdisj l hli hlj with h0 | h0 <;> linarith
    · rintro rfl
      exact ⟨(posPart_eq_one_iff u _).mpr hui, (posPart_eq_one_iff v _).mpr hvi⟩
  have hmm : ∀ l : L, fm (left z l) = 1 ∧ gm (right z l) = 1 ↔ l = j := by
    intro l
    constructor
    · rintro ⟨hl1, hl2⟩
      rw [negPart_eq_one_iff] at hl1 hl2
      by_contra hlj
      by_cases hli : l = i
      · subst hli; linarith
      · rcases hdisj l hli hlj with h0 | h0 <;> linarith
    · rintro rfl
      exact ⟨(negPart_eq_one_iff u _).mpr huj, (negPart_eq_one_iff v _).mpr hvj⟩
  have hpm : ∀ l : L, ¬ (fp (left z l) = 1 ∧ gm (right z l) = 1) := by
    intro l ⟨hl1, hl2⟩
    rw [posPart_eq_one_iff] at hl1
    rw [negPart_eq_one_iff] at hl2
    by_cases hli : l = i
    · subst hli; linarith
    · by_cases hlj : l = j
      · subst hlj; linarith
      · rcases hdisj l hli hlj with h0 | h0 <;> linarith
  have hmp : ∀ l : L, ¬ (fm (left z l) = 1 ∧ gp (right z l) = 1) := by
    intro l ⟨hl1, hl2⟩
    rw [negPart_eq_one_iff] at hl1
    rw [posPart_eq_one_iff] at hl2
    by_cases hli : l = i
    · subst hli; linarith
    · by_cases hlj : l = j
      · subst hlj; linarith
      · rcases hdisj l hli hlj with h0 | h0 <;> linarith
  have h1 : 0 < freeScore A U V fp gp := by
    have ho : OneOrNone z fp gp := by
      intro a b ha1 ha2 hb1 hb2
      exact ((hpp a).mp ⟨ha1, ha2⟩).trans ((hpp b).mp ⟨hb1, hb2⟩).symm
    exact (hUV fp gp (binary_posPart u) (binary_posPart v) ho).mpr ⟨i, (hpp i).mpr rfl⟩
  have h2 : 0 < freeScore A U V fm gm := by
    have ho : OneOrNone z fm gm := by
      intro a b ha1 ha2 hb1 hb2
      exact ((hmm a).mp ⟨ha1, ha2⟩).trans ((hmm b).mp ⟨hb1, hb2⟩).symm
    exact (hUV fm gm (binary_negPart u) (binary_negPart v) ho).mpr ⟨j, (hmm j).mpr rfl⟩
  have h3 : freeScore A U V fp gm ≤ 0 := by
    have ho : OneOrNone z fp gm := fun a _ ha1 ha2 _ _ => False.elim (hpm a ⟨ha1, ha2⟩)
    rw [← not_lt, hUV fp gm (binary_posPart u) (binary_negPart v) ho]
    rintro ⟨l, hl⟩
    exact hpm l hl
  have h4 : freeScore A U V fm gp ≤ 0 := by
    have ho : OneOrNone z fm gp := fun a _ ha1 ha2 _ _ => False.elim (hmp a ⟨ha1, ha2⟩)
    rw [← not_lt, hUV fm gp (binary_negPart u) (binary_posPart v) ho]
    rintro ⟨l, hl⟩
    exact hmp l hl
  have hdiff := free_difference A U V fp fm gp gm
  rw [hu.posPart_sub_negPart, hv.posPart_sub_negPart] at hdiff
  linarith only [h1, h2, h3, h4, hdiff]

/-- Adding a two-anchor difference `e_{x_i} - e_{x_j}` to a ternary vector vanishing on
`{x_i, x_j}` stays ternary. -/
lemma ternary.add_anchor_diff {X : Type*} [DecidableEq X] {f : X → ℝ} (hf : ternary f)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) (h1 : f x₁ = 0) (h2 : f x₂ = 0) :
    ternary (spike x₁ - spike x₂ + f) := by
  intro x
  by_cases hx1 : x = x₁
  · subst hx1; simp [spike, hne, h1]
  · by_cases hx2 : x = x₂
    · subst hx2; simp [spike, hne.symm, h2]
    · simpa [spike, hx1, hx2] using hf x

/-- Augmented positivity: for `i ≠ j` and ternary `a, b` vanishing on the four anchor
endpoints and disjoint at all designated pairs,
`0 < mixed A (e_{x_i} - e_{x_j} + a) (e_{y_i} - e_{y_j} + b)`. -/
theorem UnpairedIsolated.augment {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i j : L} (hij : i ≠ j)
    (a : I × L → ℝ) (b : J × L → ℝ) (ha : ternary a) (hb : ternary b)
    (hai : a (left z i) = 0) (haj : a (left z j) = 0)
    (hbi : b (right z i) = 0) (hbj : b (right z j) = 0)
    (h0 : ∀ l, a (left z l) = 0 ∨ b (right z l) = 0) :
    0 < mixed A (spike (left z i) - spike (left z j) + a)
      (spike (right z i) - spike (right z j) + b) := by
  have hxi : left z i ≠ left z j := fun he => hij (left_inj z he)
  have hyi : right z i ≠ right z j := fun he => hij (right_inj z he)
  refine h i j hij _ _
    (ha.add_anchor_diff hxi hai haj)
    (hb.add_anchor_diff hyi hbi hbj)
    (by simp [spike, hxi, hai])
    (by simp [spike, hyi, hbi])
    (by simp [spike, hxi.symm, haj])
    (by simp [spike, hyi.symm, hbj]) ?_
  intro l hli hlj
  have hxl1 : left z l ≠ left z i := fun he => hli (left_inj z he)
  have hxl2 : left z l ≠ left z j := fun he => hlj (left_inj z he)
  have hyl1 : right z l ≠ right z i := fun he => hli (right_inj z he)
  have hyl2 : right z l ≠ right z j := fun he => hlj (right_inj z he)
  simpa [spike, hxl1, hxl2, hyl1, hyl2] using h0 l

/-- Original unpaired positivity for `Δ(i, j)`: for `i ≠ j`, `0 < Δ(i, j)`. -/
theorem UnpairedIsolated.delta_pos {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i j : L} (hij : i ≠ j) :
    0 < unpairedDelta z A i j := by
  have hpos := h.augment hij 0 0 (by simp [ternary]) (by simp [ternary])
    rfl rfl rfl rfl (by simp)
  simpa [unpairedDelta_eq_mixed] using hpos

/-- Signed interior bound: for `i ≠ j` and ternary `a, b` vanishing on the four anchor
endpoints and disjoint at all designated pairs, `|mixed A a b| < Δ(i, j)`. -/
theorem UnpairedIsolated.bound {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i j : L} (hij : i ≠ j)
    (a : I × L → ℝ) (b : J × L → ℝ) (ha : ternary a) (hb : ternary b)
    (hai : a (left z i) = 0) (haj : a (left z j) = 0)
    (hbi : b (right z i) = 0) (hbj : b (right z j) = 0)
    (h0 : ∀ l, a (left z l) = 0 ∨ b (right z l) = 0) :
    |mixed A a b| < unpairedDelta z A i j := by
  have h1 := h.augment hij a b ha hb hai haj hbi hbj h0
  have h2 := h.augment hij (-a) b ha.neg hb (by simp [hai]) (by simp [haj]) hbi hbj (by simpa)
  have h3 := h.augment hij a (-b) ha hb.neg hai haj (by simp [hbi]) (by simp [hbj]) (by simpa)
  have h4 := h.augment hij (-a) (-b) ha.neg hb.neg
    (by simp [hai]) (by simp [haj]) (by simp [hbi]) (by simp [hbj]) (by simpa)
  simp only [mixed_add_left, mixed_add_right, mixed_neg_left, mixed_neg_right,
    ← unpairedDelta_eq_mixed] at h1 h2 h3 h4
  exact abs_lt.mpr ⟨by linarith only [h1, h4], by linarith only [h2, h3]⟩

/-- Two-designated-anchor signed rectangle bound: any rectangle `U × V` avoiding
`{x_i, x_j}`, `{y_i, y_j}`, and every designated pair `(x_l, y_l)` satisfies
`SignedBoundLt (maskMat U V A) (Δ(i, j))`. -/
theorem UnpairedIsolated.rect_signed_bound_lt {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i j : L} (hij : i ≠ j)
    (U : Finset (I × L)) (V : Finset (J × L))
    (hui : left z i ∉ U) (huj : left z j ∉ U)
    (hvi : right z i ∉ V) (hvj : right z j ∉ V)
    (hdisj : ∀ l, left z l ∉ U ∨ right z l ∉ V) :
    SignedBoundLt (maskMat U V A) (unpairedDelta z A i j) := by
  intro s t
  have heq :
      (∑ x, ∑ y, maskMat U V A (x, y) * (sg s x * sg t y)) =
        mixed A (signing U s) (signing V t) := by
    unfold mixed
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ V
    · simp only [maskMat, signing, hx, hy, and_self, ↓reduceIte]; ring
    · simp [maskMat, signing, hx, hy]
    · simp [maskMat, signing, hx, hy]
    · simp [maskMat, signing, hx, hy]
  rw [heq]
  refine h.bound hij (signing U s) (signing V t) (ternary_signing U s) (ternary_signing V t)
    (by simp [signing, hui]) (by simp [signing, huj])
    (by simp [signing, hvi]) (by simp [signing, hvj]) ?_
  intro l
  rcases hdisj l with hl | hl
  · exact Or.inl (by simp [signing, hl])
  · exact Or.inr (by simp [signing, hl])

/-- Unsigned rectangle bound on disjoint subsets `S, T ⊆ L \ {i₀, j₀}` of designated pairs. -/
theorem UnpairedIsolated.designated_rect_bound {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i₀ j₀ : L} (hne : i₀ ≠ j₀)
    {S T : Finset L} (hdisj : Disjoint S T)
    (hiS : i₀ ∉ S) (hjS : j₀ ∉ S) (hiT : i₀ ∉ T) (hjT : j₀ ∉ T) :
    |∑ p ∈ S, ∑ q ∈ T, A (left z p, right z q)| < unpairedDelta z A i₀ j₀ := by
  let a : I × L → ℝ := fun x => if x.1 = z.1 ∧ x.2 ∈ S then 1 else 0
  let b : J × L → ℝ := fun y => if y.1 = z.2 ∧ y.2 ∈ T then 1 else 0
  have ha : ternary a := by intro x; unfold a; split <;> simp
  have hb : ternary b := by intro y; unfold b; split <;> simp
  have hmix : mixed A a b = ∑ p ∈ S, ∑ q ∈ T, A (left z p, right z q) := by
    unfold mixed
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single z.1]
    · have hinner (p : L) :
          (∑ y : J × L, a (z.1, p) * b y * A ((z.1, p), y)) =
            if p ∈ S then ∑ q ∈ T, A (left z p, right z q) else 0 := by
        rw [Fintype.sum_prod_type, sum_eq_single z.2]
        · by_cases hp : p ∈ S
          · simp only [hp, if_true, a, b, true_and, one_mul, left, right, ite_mul, zero_mul]
            rw [← sum_filter]
            refine sum_congr ?_ (fun _ _ => rfl)
            ext q; simp
          · simp [a, hp]
        · intro j' _ hj'
          exact sum_eq_zero (fun q _ => by simp [b, hj'])
        · simp
      simp_rw [hinner]
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext p; simp
    · intro i' _ hi'
      exact sum_eq_zero (fun p _ => sum_eq_zero (fun y _ => by simp [a, hi']))
    · simp
  rw [← hmix]
  refine h.bound hne a b ha hb
    (by simp [a, left, hiS]) (by simp [a, left, hjS])
    (by simp [b, right, hiT]) (by simp [b, right, hjT]) ?_
  intro l
  by_cases hl : l ∈ S
  · exact Or.inr (by simp [b, right, Finset.disjoint_left.mp hdisj hl])
  · exact Or.inl (by simp [a, left, hl])

/-- Interior off-matching entries avoiding both anchor rows `{x_{i₀}, x_{j₀}}` and
both anchor columns `{y_{i₀}, y_{j₀}}`. -/
def isInterior2 (z : I × J) (i₀ j₀ : L) (p : (I × L) × (J × L)) : Prop :=
  p.1 ≠ left z i₀ ∧ p.1 ≠ left z j₀ ∧
  p.2 ≠ right z i₀ ∧ p.2 ≠ right z j₀ ∧
  ¬ isMatching z p

instance (z : I × J) (i₀ j₀ : L) (p : (I × L) × (J × L)) :
    Decidable (isInterior2 z i₀ j₀ p) := by
  unfold isInterior2; infer_instance

/-- Restriction of `A` to the two-anchor off-matching interior. -/
def interiorMat2 (z : I × J) (i₀ j₀ : L) (A : (I × L) × (J × L) → ℝ)
    (p : (I × L) × (J × L)) : ℝ :=
  if isInterior2 z i₀ j₀ p then A p else 0

/-- Surviving left endpoints under coin vector `c`: omit both anchor endpoints
`left z i₀, left z j₀`, keep `left z l` iff `c l = true`, keep all unmatched endpoints. -/
def keepLeft2 (z : I × J) (i₀ j₀ : L) (c : L → Bool) : Finset (I × L) :=
  univ.filter (fun x => x ≠ left z i₀ ∧ x ≠ left z j₀ ∧ (x.1 = z.1 → c x.2 = true))

/-- Surviving right endpoints under coin vector `c`: omit both anchor endpoints
`right z i₀, right z j₀`, keep `right z l` iff `c l = false`, keep all unmatched endpoints. -/
def keepRight2 (z : I × J) (i₀ j₀ : L) (c : L → Bool) : Finset (J × L) :=
  univ.filter (fun y => y ≠ right z i₀ ∧ y ≠ right z j₀ ∧ (y.1 = z.2 → c y.2 = false))

/-- Every surviving two-anchor rectangle satisfies `SignedBoundLt` with bound `Δ(i₀, j₀)`. -/
theorem UnpairedIsolated.keep2_signed_bound_lt {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i₀ j₀ : L} (hne : i₀ ≠ j₀) (c : L → Bool) :
    SignedBoundLt (maskMat (keepLeft2 z i₀ j₀ c) (keepRight2 z i₀ j₀ c) A)
      (unpairedDelta z A i₀ j₀) := by
  refine h.rect_signed_bound_lt hne _ _
    (by simp [keepLeft2]) (by simp [keepLeft2])
    (by simp [keepRight2]) (by simp [keepRight2]) ?_
  intro l
  cases hcl : c l
  · exact Or.inl (by simp [keepLeft2, left, hcl])
  · exact Or.inr (by simp [keepRight2, right, hcl])

/-- Non-strict `SignedBound` version for each surviving two-anchor rectangle. -/
theorem UnpairedIsolated.keep2_signed_bound {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i₀ j₀ : L} (hne : i₀ ≠ j₀) (c : L → Bool) :
    SignedBound (maskMat (keepLeft2 z i₀ j₀ c) (keepRight2 z i₀ j₀ c) A)
      (unpairedDelta z A i₀ j₀) :=
  (h.keep2_signed_bound_lt hne c).toSignedBound

/-- Every two-anchor interior off-matching entry survives with probability `≥ 1/4`. -/
lemma interior2_survive_prob (z : I × J) (i₀ j₀ : L) {x : I × L} {y : J × L}
    (h : isInterior2 z i₀ j₀ (x, y)) :
    (1 / 4 : ℝ) ≤
      𝔼 c : L → Bool, if x ∈ keepLeft2 z i₀ j₀ c ∧ y ∈ keepRight2 z i₀ j₀ c then (1 : ℝ) else 0 := by
  rcases h with ⟨hxi, hxj, hyi, hyj, hnm⟩
  by_cases hx : x.1 = z.1 <;> by_cases hy : y.1 = z.2
  · have hne : x.2 ≠ y.2 := fun he => hnm ⟨hx, hy, he⟩
    have hev (c : L → Bool) :
        (x ∈ keepLeft2 z i₀ j₀ c ∧ y ∈ keepRight2 z i₀ j₀ c) ↔ (c x.2 = true ∧ c y.2 = false) := by
      simp [keepLeft2, keepRight2, hxi, hxj, hyi, hyj, hx, hy]
    simp_rw [hev, expect_coin_pair hne]
    linarith
  · have hev (c : L → Bool) :
        (x ∈ keepLeft2 z i₀ j₀ c ∧ y ∈ keepRight2 z i₀ j₀ c) ↔ c x.2 = true := by
      simp [keepLeft2, keepRight2, hxi, hxj, hyi, hyj, hx, hy]
    simp_rw [hev, expect_coin_true]
    linarith
  · have hev (c : L → Bool) :
        (x ∈ keepLeft2 z i₀ j₀ c ∧ y ∈ keepRight2 z i₀ j₀ c) ↔ c y.2 = false := by
      simp [keepLeft2, keepRight2, hxi, hxj, hyi, hyj, hx, hy]
    simp_rw [hev, expect_coin_false]
    linarith
  · have hev (c : L → Bool) :
        (x ∈ keepLeft2 z i₀ j₀ c ∧ y ∈ keepRight2 z i₀ j₀ c) ↔ True := by
      simp [keepLeft2, keepRight2, hxi, hxj, hyi, hyj, hx, hy]
    simp_rw [hev, if_true, Fintype.expect_const]
    linarith

/-- Squared sum over all two-anchor interior off-matching entries is strictly less than
`4 * Δ(i₀, j₀)²`. -/
theorem UnpairedIsolated.interior2_sum_sq_lt {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i₀ j₀ : L} (hne : i₀ ≠ j₀) :
    ∑ p : (I × L) × (J × L), interiorMat2 z i₀ j₀ A p ^ 2 <
      4 * unpairedDelta z A i₀ j₀ ^ 2 := by
  have hexp :
      (𝔼 c : L → Bool,
        ∑ x, ∑ y, maskMat (keepLeft2 z i₀ j₀ c) (keepRight2 z i₀ j₀ c) A (x, y) ^ 2) <
        unpairedDelta z A i₀ j₀ ^ 2 :=
    expect_lt_of_lt univ_nonempty (fun c _ => (h.keep2_signed_bound_lt hne c).sum_sq_lt)
  have hcomm :
      (𝔼 c : L → Bool,
        ∑ x, ∑ y, maskMat (keepLeft2 z i₀ j₀ c) (keepRight2 z i₀ j₀ c) A (x, y) ^ 2) =
      ∑ x, ∑ y,
        (𝔼 c : L → Bool,
          if x ∈ keepLeft2 z i₀ j₀ c ∧ y ∈ keepRight2 z i₀ j₀ c then (1 : ℝ) else 0) *
          A (x, y) ^ 2 := by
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
      (1 / 4 : ℝ) * ∑ p : (I × L) × (J × L), interiorMat2 z i₀ j₀ A p ^ 2 ≤
      ∑ x, ∑ y,
        (𝔼 c : L → Bool,
          if x ∈ keepLeft2 z i₀ j₀ c ∧ y ∈ keepRight2 z i₀ j₀ c then (1 : ℝ) else 0) *
          A (x, y) ^ 2 := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum (fun x _ => ?_)
    rw [mul_sum]
    refine sum_le_sum (fun y _ => ?_)
    by_cases hint : isInterior2 z i₀ j₀ (x, y)
    · simp only [interiorMat2, if_pos hint]
      exact mul_le_mul_of_nonneg_right (interior2_survive_prob z i₀ j₀ hint) (sq_nonneg _)
    · simp only [interiorMat2, if_neg hint, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (expect_nonneg (fun c _ => by split <;> norm_num)) (sq_nonneg _)
  linarith

/-- At most three remaining designated entries `l ∉ {i₀, j₀}` satisfy
`A(x_l, y_l) ≤ Δ(i₀, j₀) / 4` when `(i₀, j₀)` minimizes `Δ`. -/
theorem UnpairedIsolated.bad_diagonals_le_three_at {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i₀ j₀ : L} (hne : i₀ ≠ j₀)
    (hmin : ∀ i j, i ≠ j → unpairedDelta z A i₀ j₀ ≤ unpairedDelta z A i j) :
    (univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
      A (left z l, right z l) ≤ unpairedDelta z A i₀ j₀ / 4)).card ≤ 3 := by
  set d := unpairedDelta z A i₀ j₀
  set B := univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
    A (left z l, right z l) ≤ d / 4)
  by_contra hgt
  have h4 : 4 ≤ B.card := by omega
  have hB1 : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨l₁, hl1⟩ := hB1
  have hB2 : (B.erase l₁).Nonempty := by
    rw [← card_pos, card_erase_of_mem hl1]; omega
  obtain ⟨l₂, hl2e⟩ := hB2
  have hl21 : l₂ ≠ l₁ := (mem_erase.mp hl2e).1
  have hl2 : l₂ ∈ B := (mem_erase.mp hl2e).2
  have hB3 : ((B.erase l₁).erase l₂).Nonempty := by
    rw [← card_pos, card_erase_of_mem hl2e, card_erase_of_mem hl1]; omega
  obtain ⟨l₃, hl3e⟩ := hB3
  have hl32 : l₃ ≠ l₂ := (mem_erase.mp hl3e).1
  have hl3e' : l₃ ∈ B.erase l₁ := (mem_erase.mp hl3e).2
  have hl31 : l₃ ≠ l₁ := (mem_erase.mp hl3e').1
  have hl3 : l₃ ∈ B := (mem_erase.mp hl3e').2
  have hB4 : (((B.erase l₁).erase l₂).erase l₃).Nonempty := by
    rw [← card_pos, card_erase_of_mem hl3e, card_erase_of_mem hl2e, card_erase_of_mem hl1]; omega
  obtain ⟨l₄, hl4e⟩ := hB4
  have hl43 : l₄ ≠ l₃ := (mem_erase.mp hl4e).1
  have hl4e2 : l₄ ∈ (B.erase l₁).erase l₂ := (mem_erase.mp hl4e).2
  have hl42 : l₄ ≠ l₂ := (mem_erase.mp hl4e2).1
  have hl4e1 : l₄ ∈ B.erase l₁ := (mem_erase.mp hl4e2).2
  have hl41 : l₄ ≠ l₁ := (mem_erase.mp hl4e1).1
  have hl4 : l₄ ∈ B := (mem_erase.mp hl4e1).2
  have hb1 := (mem_filter.mp hl1).2
  have hb2 := (mem_filter.mp hl2).2
  have hb3 := (mem_filter.mp hl3).2
  have hb4 := (mem_filter.mp hl4).2
  let S : Finset L := {l₁, l₂}
  let T : Finset L := {l₃, l₄}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, T, mem_insert, mem_singleton] at hxS hxT
    rcases hxS with rfl | rfl <;> rcases hxT with rfl | rfl
    · exact hl31 rfl
    · exact hl41 rfl
    · exact hl32 rfl
    · exact hl42 rfl
  have hiS : i₀ ∉ S := by
    simp only [S, mem_insert, mem_singleton, not_or]
    exact ⟨hb1.1.symm, hb2.1.symm⟩
  have hjS : j₀ ∉ S := by
    simp only [S, mem_insert, mem_singleton, not_or]
    exact ⟨hb1.2.1.symm, hb2.2.1.symm⟩
  have hiT : i₀ ∉ T := by
    simp only [T, mem_insert, mem_singleton, not_or]
    exact ⟨hb3.1.symm, hb4.1.symm⟩
  have hjT : j₀ ∉ T := by
    simp only [T, mem_insert, mem_singleton, not_or]
    exact ⟨hb3.2.1.symm, hb4.2.1.symm⟩
  have hrect1 := (abs_lt.mp (h.designated_rect_bound hne hST hiS hjS hiT hjT)).1
  have hrect2 := (abs_lt.mp (h.designated_rect_bound hne hST.symm hiT hjT hiS hjS)).1
  have hs1 : (∑ p ∈ S, ∑ q ∈ T, A (left z p, right z q)) =
      A (left z l₁, right z l₃) + A (left z l₁, right z l₄) +
      A (left z l₂, right z l₃) + A (left z l₂, right z l₄) := by
    simp only [S, T, sum_pair hl21.symm, sum_pair hl43.symm]
    ring
  have hs2 : (∑ q ∈ T, ∑ p ∈ S, A (left z q, right z p)) =
      A (left z l₃, right z l₁) + A (left z l₃, right z l₂) +
      A (left z l₄, right z l₁) + A (left z l₄, right z l₂) := by
    simp only [S, T, sum_pair hl21.symm, sum_pair hl43.symm]
    ring
  rw [hs1] at hrect1
  rw [hs2] at hrect2
  have hd13 : d ≤ A (left z l₁, right z l₁) + A (left z l₃, right z l₃) -
      A (left z l₁, right z l₃) - A (left z l₃, right z l₁) := hmin l₁ l₃ hl31.symm
  have hd14 : d ≤ A (left z l₁, right z l₁) + A (left z l₄, right z l₄) -
      A (left z l₁, right z l₄) - A (left z l₄, right z l₁) := hmin l₁ l₄ hl41.symm
  have hd23 : d ≤ A (left z l₂, right z l₂) + A (left z l₃, right z l₃) -
      A (left z l₂, right z l₃) - A (left z l₃, right z l₂) := hmin l₂ l₃ hl32.symm
  have hd24 : d ≤ A (left z l₂, right z l₂) + A (left z l₄, right z l₄) -
      A (left z l₂, right z l₄) - A (left z l₄, right z l₂) := hmin l₂ l₄ hl42.symm
  linarith [hb1.2.2, hb2.2.2, hb3.2.2, hb4.2.2, hd13, hd14, hd23, hd24, hrect1, hrect2]

/-- Strict `< Δ(i₀, j₀) / 4` corollary of `bad_diagonals_le_three_at`. -/
theorem UnpairedIsolated.bad_diagonals_lt_le_three_at {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i₀ j₀ : L} (hne : i₀ ≠ j₀)
    (hmin : ∀ i j, i ≠ j → unpairedDelta z A i₀ j₀ ≤ unpairedDelta z A i j) :
    (univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
      A (left z l, right z l) < unpairedDelta z A i₀ j₀ / 4)).card ≤ 3 := by
  refine (card_le_card ?_).trans (h.bad_diagonals_le_three_at hne hmin)
  intro l hl
  rcases mem_filter.mp hl with ⟨hlu, h1, h2, h3⟩
  exact mem_filter.mpr ⟨hlu, h1, h2, h3.le⟩

lemma offDiag_univ_nonempty (hL : 1 < Fintype.card L) :
    ((univ : Finset L).offDiag).Nonempty := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hL
  exact ⟨(i, j), mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hij⟩⟩

/-- Minimum off-diagonal `min_{i ≠ j} Δ(i, j)`. -/
def minDelta (z : I × J) (A : (I × L) × (J × L) → ℝ) (hL : 1 < Fintype.card L) : ℝ :=
  ((univ : Finset L).offDiag).inf' (offDiag_univ_nonempty hL)
    (fun p => unpairedDelta z A p.1 p.2)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma exists_minDelta_pair (z : I × J) (A : (I × L) × (J × L) → ℝ) (hL : 1 < Fintype.card L) :
    ∃ i₀ j₀ : L, i₀ ≠ j₀ ∧ unpairedDelta z A i₀ j₀ = minDelta z A hL := by
  obtain ⟨⟨i₀, j₀⟩, hmem, heq⟩ :=
    exists_mem_eq_inf' (offDiag_univ_nonempty hL) (fun p => unpairedDelta z A p.1 p.2)
  exact ⟨i₀, j₀, (mem_offDiag.mp hmem).2.2, heq.symm⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma minDelta_le (z : I × J) (A : (I × L) × (J × L) → ℝ) (hL : 1 < Fintype.card L)
    {i j : L} (hne : i ≠ j) :
    minDelta z A hL ≤ unpairedDelta z A i j := by
  have hmem : (i, j) ∈ (univ : Finset L).offDiag :=
    mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hne⟩
  exact inf'_le (fun p => unpairedDelta z A p.1 p.2) hmem

theorem UnpairedIsolated.minDelta_pos {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) (hL : 1 < Fintype.card L) :
    0 < minDelta z A hL := by
  obtain ⟨i₀, j₀, hne, heq⟩ := exists_minDelta_pair z A hL
  rw [← heq]
  exact h.delta_pos hne

/-- Scalar rescaling of a mixed matrix slice. -/
def scaleMat (c : ℝ) (A : (I × L) × (J × L) → ℝ) (p : (I × L) × (J × L)) : ℝ :=
  c * A p

omit [Fintype I] [Fintype J] [Fintype L] in
lemma interiorMat2_scaleMat (c : ℝ) (z : I × J) (i₀ j₀ : L) (A : (I × L) × (J × L) → ℝ)
    (p : (I × L) × (J × L)) :
    interiorMat2 z i₀ j₀ (scaleMat c A) p = c * interiorMat2 z i₀ j₀ A p := by
  unfold interiorMat2 scaleMat
  split <;> ring

/-- Scaled 64 squared interior bound: scaling `A` by `4 / Δ(i₀, j₀)` gives interior
off-matching squared Frobenius mass strictly less than `64`. -/
theorem UnpairedIsolated.scaled_interior2_sum_sq_lt_64 {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UnpairedIsolated z A) {i₀ j₀ : L} (hne : i₀ ≠ j₀) :
    ∑ p : (I × L) × (J × L),
      interiorMat2 z i₀ j₀ (scaleMat (4 / unpairedDelta z A i₀ j₀) A) p ^ 2 < 64 := by
  set d := unpairedDelta z A i₀ j₀
  have hd : 0 < d := h.delta_pos hne
  have hsq : ∑ p : (I × L) × (J × L), interiorMat2 z i₀ j₀ A p ^ 2 < 4 * d ^ 2 :=
    h.interior2_sum_sq_lt hne
  have hfactor :
      (∑ p : (I × L) × (J × L),
        interiorMat2 z i₀ j₀ (scaleMat (4 / d) A) p ^ 2) =
      (4 / d) ^ 2 * ∑ p : (I × L) × (J × L), interiorMat2 z i₀ j₀ A p ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl (fun p _ => ?_)
    rw [interiorMat2_scaleMat, mul_pow]
  rw [hfactor]
  have hpos : (0 : ℝ) < (4 / d) ^ 2 := sq_pos_of_pos (div_pos (by norm_num) hd)
  have hmul := mul_lt_mul_of_pos_left hsq hpos
  have h64 : (4 / d) ^ 2 * (4 * d ^ 2) = 64 := by
    field_simp [hd.ne']
    norm_num
  linarith

/-- Direct corollaries for `UniqueThreshold z A`: original unpaired positivity, signed
interior bound, two-designated-anchor bounds, at most three bad diagonals relative to
`minΔ / 4`, and the scaled `< 64` squared interior bound. -/
theorem UniqueThreshold.unpairedDelta_pos {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UniqueThreshold z A) {i j : L} (hij : i ≠ j) :
    0 < unpairedDelta z A i j :=
  h.unpairedIsolated.delta_pos hij

theorem UniqueThreshold.unpaired_signed_bound {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UniqueThreshold z A) {i j : L} (hij : i ≠ j)
    (a : I × L → ℝ) (b : J × L → ℝ) (ha : ternary a) (hb : ternary b)
    (hai : a (left z i) = 0) (haj : a (left z j) = 0)
    (hbi : b (right z i) = 0) (hbj : b (right z j) = 0)
    (h0 : ∀ l, a (left z l) = 0 ∨ b (right z l) = 0) :
    |mixed A a b| < unpairedDelta z A i j :=
  h.unpairedIsolated.bound hij a b ha hb hai haj hbi hbj h0

/-- Complete Section 6 unpaired reduction package directly from `UniqueThreshold z A`. -/
theorem UniqueThreshold.unpaired_reduction {z : I × J} {A : (I × L) × (J × L) → ℝ}
    (h : UniqueThreshold z A) (hL : 1 < Fintype.card L) :
    ∃ i₀ j₀ : L,
      i₀ ≠ j₀ ∧
      0 < minDelta z A hL ∧
      unpairedDelta z A i₀ j₀ = minDelta z A hL ∧
      (∀ i j, i ≠ j → minDelta z A hL ≤ unpairedDelta z A i j) ∧
      (∀ c : L → Bool,
        SignedBoundLt (maskMat (keepLeft2 z i₀ j₀ c) (keepRight2 z i₀ j₀ c) A)
          (minDelta z A hL)) ∧
      (∑ p : (I × L) × (J × L), interiorMat2 z i₀ j₀ A p ^ 2 <
        4 * minDelta z A hL ^ 2) ∧
      (∑ p : (I × L) × (J × L),
        interiorMat2 z i₀ j₀ (scaleMat (4 / minDelta z A hL) A) p ^ 2 < 64) ∧
      ((univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
        A (left z l, right z l) ≤ minDelta z A hL / 4)).card ≤ 3) ∧
      ((univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
        A (left z l, right z l) < minDelta z A hL / 4)).card ≤ 3) ∧
      ((univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
        scaleMat (4 / minDelta z A hL) A (left z l, right z l) < 1)).card ≤ 3) := by
  have hu := h.unpairedIsolated
  obtain ⟨i₀, j₀, hne, heq⟩ := exists_minDelta_pair z A hL
  have hpos : 0 < minDelta z A hL := hu.minDelta_pos hL
  have hmin : ∀ i j, i ≠ j → unpairedDelta z A i₀ j₀ ≤ unpairedDelta z A i j := by
    intro i j hij
    rw [heq]
    exact minDelta_le z A hL hij
  have hbad_le : (univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
      A (left z l, right z l) ≤ minDelta z A hL / 4)).card ≤ 3 := by
    rw [← heq]
    exact hu.bad_diagonals_le_three_at hne hmin
  have hbad_lt : (univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
      A (left z l, right z l) < minDelta z A hL / 4)).card ≤ 3 := by
    rw [← heq]
    exact hu.bad_diagonals_lt_le_three_at hne hmin
  have hbad_scaled : (univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
      scaleMat (4 / minDelta z A hL) A (left z l, right z l) < 1)).card ≤ 3 := by
    have hfilt :
        univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
          scaleMat (4 / minDelta z A hL) A (left z l, right z l) < 1) =
        univ.filter (fun l : L => l ≠ i₀ ∧ l ≠ j₀ ∧
          A (left z l, right z l) < minDelta z A hL / 4) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, scaleMat]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
      · have h4 : 4 * A (left z l, right z l) < minDelta z A hL := by
          have := mul_lt_mul_of_pos_right h3 hpos
          field_simp [hpos.ne'] at this
          linarith
        linarith
      · rw [div_mul_eq_mul_div, div_lt_one hpos]
        linarith
    rw [hfilt]
    exact hbad_lt
  refine ⟨i₀, j₀, hne, hpos, heq, fun i j hij => minDelta_le z A hL hij, ?_, ?_, ?_,
    hbad_le, hbad_lt, hbad_scaled⟩
  · intro c
    rw [← heq]
    exact hu.keep2_signed_bound_lt hne c
  · rw [← heq]
    exact hu.interior2_sum_sq_lt hne
  · rw [← heq]
    exact hu.scaled_interior2_sum_sq_lt_64 hne

end UnpairedReduction

#print axioms UniqueThreshold.unpairedIsolated
#print axioms UnpairedIsolated.augment
#print axioms UnpairedIsolated.delta_pos
#print axioms UnpairedIsolated.bound
#print axioms UnpairedIsolated.rect_signed_bound_lt
#print axioms UnpairedIsolated.designated_rect_bound
#print axioms UnpairedIsolated.keep2_signed_bound_lt
#print axioms UnpairedIsolated.keep2_signed_bound
#print axioms interior2_survive_prob
#print axioms UnpairedIsolated.interior2_sum_sq_lt
#print axioms UnpairedIsolated.bad_diagonals_le_three_at
#print axioms UnpairedIsolated.bad_diagonals_lt_le_three_at
#print axioms UnpairedIsolated.minDelta_pos
#print axioms UnpairedIsolated.scaled_interior2_sum_sq_lt_64
#print axioms UniqueThreshold.unpairedDelta_pos
#print axioms UniqueThreshold.unpaired_signed_bound
#print axioms UniqueThreshold.unpaired_reduction

end Simultaneous
