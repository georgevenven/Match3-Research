import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-Hits and `k`-Anchor Bounds for Signed Bilinear Thresholds

Let `X` and `Y` be arbitrary types of Boolean variable positions, and let
`B : BilinearForm X Y` be a signed integer bilinear form with matrix `A : X → Y → ℤ`,
linear terms `u : X → ℤ`, `v : Y → ℤ`, and bias `c : ℤ`. For finite supports
`S : Finset X`, `T : Finset Y`, its score is
`B.score S T = c + ∑ x ∈ S, u x + ∑ y ∈ T, v y + ∑ x ∈ S, ∑ y ∈ T, A x y`.

Suppose `hit : X → Y → Prop` is a partial matching (injective in both coordinates)
and `B` realizes `hit` as a strict threshold:
`0 < B.score S T ↔ ∃ x ∈ S, ∃ y ∈ T, hit x y`.

For any NO pair `(S, T)` and any finite set `P` of `k` distinct matched pairs
avoiding `S` on the left and `T` on the right:
* Adding all `k` left endpoints remains NO, yielding `∑ p_i ≤ -f(S, T)`.
* Adding all `k` right endpoints remains NO, yielding `∑ q_i ≤ -f(S, T)`.
* Every single-pair double insertion hits, yielding
  `k * f(S, T) + ∑ p_i + ∑ q_i + ∑ A(x_i, y_i) ≥ k`.
* Combining these gives the `k`-anchor inequality
  `(k - 2) * f(S, T) + ∑ A(x_i, y_i) ≥ k`,
  and in particular `(k - 2) * f(S, T) + ∑ A(x_i, y_i) > 0` for `k ≥ 1`.

Specializing to `k = 3` gives the three-hits lower bound
`-(A(x₀, y₀) + A(x₁, y₁) + A(x₂, y₂)) < f(S, T) ≤ 0`
(sharply, `3 - (A(x₀, y₀) + A(x₁, y₁) + A(x₂, y₂)) ≤ f(S, T) ≤ 0`).
Taking `S = T = ∅` shows that at most two diagonal coefficients can be nonpositive
(and in fact `k = 2` yields `A(x₀, y₀) + A(x₁, y₁) ≥ 2`, so at most one diagonal
coefficient can be nonpositive).
-/

namespace ThreeHits

universe u v

/-! ## 1. Signed Bilinear Forms and Finite-Sum Identities -/

/-- A signed integer bilinear form over variable position types `X` and `Y`. -/
structure BilinearForm (X : Type u) (Y : Type v) where
  A : X → Y → ℤ
  u : X → ℤ
  v : Y → ℤ
  c : ℤ

namespace BilinearForm

variable {X : Type u} {Y : Type v}

/-- Score of Boolean supports `(S, T)` under the bilinear form `B`. -/
def score (B : BilinearForm X Y) (S : Finset X) (T : Finset Y) : ℤ :=
  B.c + (∑ x ∈ S, B.u x) + (∑ y ∈ T, B.v y) + ∑ x ∈ S, ∑ y ∈ T, B.A x y

/-- Marginal gain of inserting a new left position `x` at right support `T`. -/
def leftGain (B : BilinearForm X Y) (T : Finset Y) (x : X) : ℤ :=
  B.u x + ∑ y ∈ T, B.A x y

/-- Marginal gain of inserting a new right position `y` at left support `S`. -/
def rightGain (B : BilinearForm X Y) (S : Finset X) (y : Y) : ℤ :=
  B.v y + ∑ x ∈ S, B.A x y

@[simp]
theorem score_empty_empty (B : BilinearForm X Y) :
    B.score ∅ ∅ = B.c := by
  simp [score]

theorem score_empty_right (B : BilinearForm X Y) (S : Finset X) :
    B.score S ∅ = B.c + ∑ x ∈ S, B.u x := by
  simp [score]

theorem score_empty_left (B : BilinearForm X Y) (T : Finset Y) :
    B.score ∅ T = B.c + ∑ y ∈ T, B.v y := by
  simp [score]

@[simp]
theorem leftGain_empty (B : BilinearForm X Y) (x : X) :
    B.leftGain ∅ x = B.u x := by
  simp [leftGain]

@[simp]
theorem rightGain_empty (B : BilinearForm X Y) (y : Y) :
    B.rightGain ∅ y = B.v y := by
  simp [rightGain]

theorem leftGain_union [DecidableEq Y] (B : BilinearForm X Y)
    (T R : Finset Y) (x : X) (hTR : Disjoint T R) :
    B.leftGain (T ∪ R) x = B.leftGain T x + ∑ y ∈ R, B.A x y := by
  simp only [leftGain, Finset.sum_union hTR]
  omega

theorem rightGain_union [DecidableEq X] (B : BilinearForm X Y)
    (S L : Finset X) (y : Y) (hSL : Disjoint S L) :
    B.rightGain (S ∪ L) y = B.rightGain S y + ∑ x ∈ L, B.A x y := by
  simp only [rightGain, Finset.sum_union hSL]
  omega

theorem leftGain_insert [DecidableEq Y] (B : BilinearForm X Y)
    (T : Finset Y) (y : Y) (x : X) (hy : y ∉ T) :
    B.leftGain (insert y T) x = B.leftGain T x + B.A x y := by
  simp only [leftGain, Finset.sum_insert hy]
  omega

theorem rightGain_insert [DecidableEq X] (B : BilinearForm X Y)
    (S : Finset X) (x : X) (y : Y) (hx : x ∉ S) :
    B.rightGain (insert x S) y = B.rightGain S y + B.A x y := by
  simp only [rightGain, Finset.sum_insert hx]
  omega

/-- Batch left insertion identity: adding a disjoint set `L` on the left adds the sum
of single-element left insertion gains (no left-left quadratic terms). -/
theorem score_union_left [DecidableEq X] (B : BilinearForm X Y)
    (S L : Finset X) (T : Finset Y) (hSL : Disjoint S L) :
    B.score (S ∪ L) T = B.score S T + ∑ x ∈ L, B.leftGain T x := by
  simp only [score, leftGain, Finset.sum_union hSL, Finset.sum_add_distrib]
  omega

/-- Batch right insertion identity: adding a disjoint set `R` on the right adds the sum
of single-element right insertion gains (no right-right quadratic terms). -/
theorem score_union_right [DecidableEq Y] (B : BilinearForm X Y)
    (S : Finset X) (T R : Finset Y) (hTR : Disjoint T R) :
    B.score S (T ∪ R) = B.score S T + ∑ y ∈ R, B.rightGain S y := by
  have hcomm : ∑ y ∈ R, ∑ x ∈ S, B.A x y = ∑ x ∈ S, ∑ y ∈ R, B.A x y := Finset.sum_comm
  simp only [score, rightGain, Finset.sum_union hTR, Finset.sum_add_distrib, hcomm]
  omega

/-- Simultaneous batch left and right insertion identity. -/
theorem score_union_union [DecidableEq X] [DecidableEq Y] (B : BilinearForm X Y)
    (S L : Finset X) (T R : Finset Y) (hSL : Disjoint S L) (hTR : Disjoint T R) :
    B.score (S ∪ L) (T ∪ R) =
      B.score S T + (∑ x ∈ L, B.leftGain T x) + (∑ y ∈ R, B.rightGain S y) +
        ∑ x ∈ L, ∑ y ∈ R, B.A x y := by
  rw [B.score_union_left S L (T ∪ R) hSL, B.score_union_right S T R hTR]
  have hL : ∑ x ∈ L, B.leftGain (T ∪ R) x =
      (∑ x ∈ L, B.leftGain T x) + ∑ x ∈ L, ∑ y ∈ R, B.A x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => B.leftGain_union T R x hTR
  omega

/-- Single left insertion identity. -/
theorem score_insert_left [DecidableEq X] (B : BilinearForm X Y)
    (S : Finset X) (T : Finset Y) (x : X) (hx : x ∉ S) :
    B.score (insert x S) T = B.score S T + B.leftGain T x := by
  simp only [score, leftGain, Finset.sum_insert hx]
  omega

/-- Single right insertion identity. -/
theorem score_insert_right [DecidableEq Y] (B : BilinearForm X Y)
    (S : Finset X) (T : Finset Y) (y : Y) (hy : y ∉ T) :
    B.score S (insert y T) = B.score S T + B.rightGain S y := by
  simp only [score, rightGain, Finset.sum_insert hy, Finset.sum_add_distrib]
  omega

/-- Single double insertion identity: inserting `(x, y)` disjoint from `(S, T)` adds
both marginal gains plus the bilinear interaction `A x y`. -/
theorem score_insert_insert [DecidableEq X] [DecidableEq Y] (B : BilinearForm X Y)
    (S : Finset X) (T : Finset Y) (x : X) (y : Y) (hx : x ∉ S) (hy : y ∉ T) :
    B.score (insert x S) (insert y T) =
      B.score S T + B.leftGain T x + B.rightGain S y + B.A x y := by
  rw [B.score_insert_left S (insert y T) x hx, B.score_insert_right S T y hy,
    B.leftGain_insert T y x hy]
  omega

/-- Discrete mixed second difference recovers `B.A x y`. -/
theorem score_second_diff [DecidableEq X] [DecidableEq Y] (B : BilinearForm X Y)
    (S : Finset X) (T : Finset Y) (x : X) (y : Y) (hx : x ∉ S) (hy : y ∉ T) :
    B.score (insert x S) (insert y T) - B.score (insert x S) T -
      B.score S (insert y T) + B.score S T = B.A x y := by
  rw [B.score_insert_insert S T x y hx hy, B.score_insert_left S T x hx,
    B.score_insert_right S T y hy]
  omega

end BilinearForm

/-! ## 2. Local Algebraic Core for Anchor Pairs -/

section LocalCore

variable {X : Type u} {Y : Type v}

theorem disjoint_image_fst_of_forall_notMem [DecidableEq X]
    (S : Finset X) (P : Finset (X × Y)) (hS : ∀ e ∈ P, e.1 ∉ S) :
    Disjoint S (P.image Prod.fst) := by
  rw [Finset.disjoint_left]
  intro x hxS hxImg
  rcases Finset.mem_image.mp hxImg with ⟨e, heP, rfl⟩
  exact hS e heP hxS

theorem disjoint_image_snd_of_forall_notMem [DecidableEq Y]
    (T : Finset Y) (P : Finset (X × Y)) (hT : ∀ e ∈ P, e.2 ∉ T) :
    Disjoint T (P.image Prod.snd) := by
  rw [Finset.disjoint_left]
  intro y hyT hyImg
  rcases Finset.mem_image.mp hyImg with ⟨e, heP, rfl⟩
  exact hT e heP hyT

/-- If adding all left endpoints of `P` to `S` keeps the score nonpositive, then the sum
of single left insertion gains is at most `-B.score S T`. -/
theorem sum_leftGain_le_neg_score_of_union_nonpos [DecidableEq X]
    (B : BilinearForm X Y) (S : Finset X) (T : Finset Y) (P : Finset (X × Y))
    (hfst : Set.InjOn Prod.fst (P : Set (X × Y)))
    (hS : ∀ e ∈ P, e.1 ∉ S)
    (hL : B.score (S ∪ P.image Prod.fst) T ≤ 0) :
    ∑ e ∈ P, B.leftGain T e.1 ≤ -B.score S T := by
  have hdisj : Disjoint S (P.image Prod.fst) :=
    disjoint_image_fst_of_forall_notMem S P hS
  have hscore := B.score_union_left S (P.image Prod.fst) T hdisj
  have hsum : ∑ x ∈ P.image Prod.fst, B.leftGain T x = ∑ e ∈ P, B.leftGain T e.1 :=
    Finset.sum_image hfst
  omega

/-- If adding all right endpoints of `P` to `T` keeps the score nonpositive, then the sum
of single right insertion gains is at most `-B.score S T`. -/
theorem sum_rightGain_le_neg_score_of_union_nonpos [DecidableEq Y]
    (B : BilinearForm X Y) (S : Finset X) (T : Finset Y) (P : Finset (X × Y))
    (hsnd : Set.InjOn Prod.snd (P : Set (X × Y)))
    (hT : ∀ e ∈ P, e.2 ∉ T)
    (hR : B.score S (T ∪ P.image Prod.snd) ≤ 0) :
    ∑ e ∈ P, B.rightGain S e.2 ≤ -B.score S T := by
  have hdisj : Disjoint T (P.image Prod.snd) :=
    disjoint_image_snd_of_forall_notMem T P hT
  have hscore := B.score_union_right S T (P.image Prod.snd) hdisj
  have hsum : ∑ y ∈ P.image Prod.snd, B.rightGain S y = ∑ e ∈ P, B.rightGain S e.2 :=
    Finset.sum_image hsnd
  omega

/-- If every single-pair double insertion from `P` has strictly positive score, then summing
over `P` gives `|P| * f(S, T) + ∑ p + ∑ q + ∑ A ≥ |P|`. -/
theorem sum_double_insert_ge_card_of_pos [DecidableEq X] [DecidableEq Y]
    (B : BilinearForm X Y) (S : Finset X) (T : Finset Y) (P : Finset (X × Y))
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T)
    (hD : ∀ e ∈ P, 0 < B.score (insert e.1 S) (insert e.2 T)) :
    (P.card : ℤ) ≤
      (P.card : ℤ) * B.score S T +
      (∑ e ∈ P, B.leftGain T e.1) +
      (∑ e ∈ P, B.rightGain S e.2) +
      (∑ e ∈ P, B.A e.1 e.2) := by
  have hterm : ∀ e ∈ P,
      (1 : ℤ) ≤ B.score S T + B.leftGain T e.1 + B.rightGain S e.2 + B.A e.1 e.2 := by
    intro e he
    have hpos := hD e he
    rw [B.score_insert_insert S T e.1 e.2 (hS e he) (hT e he)] at hpos
    omega
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact hsum

/-- Local algebraic `k`-anchor bound: combines batch left/right nonpositivity with
pair-wise double-insertion positivity. -/
theorem anchor_bound_ge_card_local [DecidableEq X] [DecidableEq Y]
    (B : BilinearForm X Y) (S : Finset X) (T : Finset Y) (P : Finset (X × Y))
    (hfst : Set.InjOn Prod.fst (P : Set (X × Y)))
    (hsnd : Set.InjOn Prod.snd (P : Set (X × Y)))
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T)
    (hL : B.score (S ∪ P.image Prod.fst) T ≤ 0)
    (hR : B.score S (T ∪ P.image Prod.snd) ≤ 0)
    (hD : ∀ e ∈ P, 0 < B.score (insert e.1 S) (insert e.2 T)) :
    (P.card : ℤ) ≤ ((P.card : ℤ) - 2) * B.score S T + ∑ e ∈ P, B.A e.1 e.2 := by
  have h1 := sum_leftGain_le_neg_score_of_union_nonpos B S T P hfst hS hL
  have h2 := sum_rightGain_le_neg_score_of_union_nonpos B S T P hsnd hT hR
  have h3 := sum_double_insert_ge_card_of_pos B S T P hS hT hD
  rw [sub_mul]
  omega

end LocalCore

/-! ## 3. Partial Matchings and Bilinear Threshold Realizations -/

section Matching

variable {X : Type u} {Y : Type v}

/-- A relation `hit : X → Y → Prop` is a partial matching if it is injective in both ways. -/
structure PartialMatching (hit : X → Y → Prop) : Prop where
  left_unique : ∀ ⦃x₁ x₂ y⦄, hit x₁ y → hit x₂ y → x₁ = x₂
  right_unique : ∀ ⦃x y₁ y₂⦄, hit x y₁ → hit x y₂ → y₁ = y₂

/-- Equality on a type is a partial matching. -/
theorem partialMatching_eq : PartialMatching (Eq : X → X → Prop) where
  left_unique _ _ _ h1 h2 := h1.trans h2.symm
  right_unique _ _ _ h1 h2 := h1.symm.trans h2

/-- The graph of an injective function is a partial matching. -/
theorem partialMatching_graph {f : X → Y} (hf : Function.Injective f) :
    PartialMatching (fun x y => f x = y) where
  left_unique _ _ _ h1 h2 := hf (h1.trans h2.symm)
  right_unique _ _ _ h1 h2 := h1.symm.trans h2

/-- `HasHit hit S T` holds iff some matched pair `(x, y)` lies in `S × T`. -/
def HasHit (hit : X → Y → Prop) (S : Finset X) (T : Finset Y) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, hit x y

/-- `B` realizes `hit` as a signed bilinear threshold over all finite Boolean supports. -/
def BilinearForm.Realizes (B : BilinearForm X Y) (hit : X → Y → Prop) : Prop :=
  ∀ S T, 0 < B.score S T ↔ HasHit hit S T

theorem not_hasHit_empty_left (hit : X → Y → Prop) (T : Finset Y) :
    ¬ HasHit hit ∅ T := by
  rintro ⟨x, hx, _⟩
  exact Finset.notMem_empty x hx

theorem not_hasHit_empty_right (hit : X → Y → Prop) (S : Finset X) :
    ¬ HasHit hit S ∅ := by
  rintro ⟨_, _, y, hy, _⟩
  exact Finset.notMem_empty y hy

theorem BilinearForm.Realizes.score_pos_of_hit {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hreal : B.Realizes hit) {S : Finset X} {T : Finset Y} {x : X} {y : Y}
    (hx : x ∈ S) (hy : y ∈ T) (hxy : hit x y) :
    0 < B.score S T :=
  (hreal S T).mpr ⟨x, hx, y, hy, hxy⟩

theorem BilinearForm.Realizes.score_nonpos_of_noHit {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hreal : B.Realizes hit) {S : Finset X} {T : Finset Y} (hno : ¬ HasHit hit S T) :
    B.score S T ≤ 0 := by
  by_contra h
  exact hno ((hreal S T).mp (by omega))

theorem BilinearForm.Realizes.c_nonpos {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hreal : B.Realizes hit) : B.c ≤ 0 := by
  simpa [BilinearForm.score_empty_empty] using
    hreal.score_nonpos_of_noHit (not_hasHit_empty_left hit ∅)

/-- On any set `P` of hit pairs under a partial matching, the left projection is injective. -/
theorem PartialMatching.fst_injOn_of_hit {hit : X → Y → Prop} (hpm : PartialMatching hit)
    {P : Finset (X × Y)} (hP : ∀ e ∈ P, hit e.1 e.2) :
    Set.InjOn Prod.fst (P : Set (X × Y)) := by
  intro e₁ he₁ e₂ he₂ hfst
  have hsnd : e₁.2 = e₂.2 := hpm.right_unique (hP e₁ he₁) (hfst ▸ hP e₂ he₂)
  exact Prod.ext hfst hsnd

/-- On any set `P` of hit pairs under a partial matching, the right projection is injective. -/
theorem PartialMatching.snd_injOn_of_hit {hit : X → Y → Prop} (hpm : PartialMatching hit)
    {P : Finset (X × Y)} (hP : ∀ e ∈ P, hit e.1 e.2) :
    Set.InjOn Prod.snd (P : Set (X × Y)) := by
  intro e₁ he₁ e₂ he₂ hsnd
  have hfst : e₁.1 = e₂.1 := hpm.left_unique (hP e₁ he₁) (hsnd ▸ hP e₂ he₂)
  exact Prod.ext hfst hsnd

/-- Distinct matched pairs automatically have distinct left endpoints. -/
theorem PartialMatching.fst_inj_of_pair_inj {ι : Type*} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) {x : ι → X} {y : ι → Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i))) :
    Function.Injective x := by
  intro i j hxy
  have hy : y i = y j := hpm.right_unique (hmatch i) (hxy ▸ hmatch j)
  exact hdist (Prod.ext hxy hy)

/-- Distinct matched pairs automatically have distinct right endpoints. -/
theorem PartialMatching.snd_inj_of_pair_inj {ι : Type*} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) {x : ι → X} {y : ι → Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i))) :
    Function.Injective y := by
  intro i j hy
  have hx : x i = x j := hpm.left_unique (hmatch i) (hy ▸ hmatch j)
  exact hdist (Prod.ext hx hy)

/-- Adding any left subset `L` whose matched partners all avoid `T` preserves NO. -/
theorem PartialMatching.not_hasHit_union_left [DecidableEq X] {hit : X → Y → Prop}
    (hpm : PartialMatching hit) {S L : Finset X} {T : Finset Y}
    (hno : ¬ HasHit hit S T) (hL : ∀ x ∈ L, ∃ y, hit x y ∧ y ∉ T) :
    ¬ HasHit hit (S ∪ L) T := by
  rintro ⟨x, hxSL, y, hyT, hxy⟩
  rcases Finset.mem_union.mp hxSL with hxS | hxL
  · exact hno ⟨x, hxS, y, hyT, hxy⟩
  · rcases hL x hxL with ⟨y', hxy', hy'T⟩
    have hy_eq : y = y' := hpm.right_unique hxy hxy'
    exact hy'T (hy_eq ▸ hyT)

/-- Adding any right subset `R` whose matched partners all avoid `S` preserves NO. -/
theorem PartialMatching.not_hasHit_union_right [DecidableEq Y] {hit : X → Y → Prop}
    (hpm : PartialMatching hit) {S : Finset X} {T R : Finset Y}
    (hno : ¬ HasHit hit S T) (hR : ∀ y ∈ R, ∃ x, hit x y ∧ x ∉ S) :
    ¬ HasHit hit S (T ∪ R) := by
  rintro ⟨x, hxS, y, hyTR, hxy⟩
  rcases Finset.mem_union.mp hyTR with hyT | hyR
  · exact hno ⟨x, hxS, y, hyT, hxy⟩
  · rcases hR y hyR with ⟨x', hx'y, hx'S⟩
    have hx_eq : x = x' := hpm.left_unique hxy hx'y
    exact hx'S (hx_eq ▸ hxS)

theorem PartialMatching.not_hasHit_union_image_fst [DecidableEq X] {hit : X → Y → Prop}
    (hpm : PartialMatching hit) {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hno : ¬ HasHit hit S T) (hP : ∀ e ∈ P, hit e.1 e.2) (hT : ∀ e ∈ P, e.2 ∉ T) :
    ¬ HasHit hit (S ∪ P.image Prod.fst) T := by
  apply hpm.not_hasHit_union_left hno
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨e, heP, rfl⟩
  exact ⟨e.2, hP e heP, hT e heP⟩

theorem PartialMatching.not_hasHit_union_image_snd [DecidableEq Y] {hit : X → Y → Prop}
    (hpm : PartialMatching hit) {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hno : ¬ HasHit hit S T) (hP : ∀ e ∈ P, hit e.1 e.2) (hS : ∀ e ∈ P, e.1 ∉ S) :
    ¬ HasHit hit S (T ∪ P.image Prod.snd) := by
  apply hpm.not_hasHit_union_right hno
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨e, heP, rfl⟩
  exact ⟨e.1, hP e heP, hS e heP⟩

end Matching

/-! ## 4. General `k`-Anchor Theorems (Index-Free `Finset` and `Fin k`) -/

section KAnchors

variable {X : Type u} {Y : Type v}

/-- Sum of single left insertion gains over a set of avoided hit pairs `P` is at most `-f(S, T)`. -/
theorem sum_leftGain_le_neg_score {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hno : ¬ HasHit hit S T)
    (hP : ∀ e ∈ P, hit e.1 e.2)
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T) :
    ∑ e ∈ P, B.leftGain T e.1 ≤ -B.score S T := by
  classical
  exact sum_leftGain_le_neg_score_of_union_nonpos B S T P
    (hpm.fst_injOn_of_hit hP) hS
    (hreal.score_nonpos_of_noHit (hpm.not_hasHit_union_image_fst hno hP hT))

/-- Sum of single right insertion gains over a set of avoided hit pairs `P` is at most `-f(S, T)`. -/
theorem sum_rightGain_le_neg_score {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hno : ¬ HasHit hit S T)
    (hP : ∀ e ∈ P, hit e.1 e.2)
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T) :
    ∑ e ∈ P, B.rightGain S e.2 ≤ -B.score S T := by
  classical
  exact sum_rightGain_le_neg_score_of_union_nonpos B S T P
    (hpm.snd_injOn_of_hit hP) hT
    (hreal.score_nonpos_of_noHit (hpm.not_hasHit_union_image_snd hno hP hS))

/-- Every double insertion from `P` hits, giving
`|P| * f(S, T) + ∑ p + ∑ q + ∑ A ≥ |P|`. -/
theorem sum_double_insert_ge_card {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hreal : B.Realizes hit)
    {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hP : ∀ e ∈ P, hit e.1 e.2)
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T) :
    (P.card : ℤ) ≤
      (P.card : ℤ) * B.score S T +
      (∑ e ∈ P, B.leftGain T e.1) +
      (∑ e ∈ P, B.rightGain S e.2) +
      (∑ e ∈ P, B.A e.1 e.2) := by
  classical
  refine sum_double_insert_ge_card_of_pos B S T P hS hT ?_
  intro e he
  exact hreal.score_pos_of_hit (Finset.mem_insert_self e.1 S)
    (Finset.mem_insert_self e.2 T) (hP e he)

theorem sum_double_insert_pos {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hreal : B.Realizes hit)
    {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hne : P.Nonempty)
    (hP : ∀ e ∈ P, hit e.1 e.2)
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T) :
    0 < (P.card : ℤ) * B.score S T +
      (∑ e ∈ P, B.leftGain T e.1) +
      (∑ e ∈ P, B.rightGain S e.2) +
      (∑ e ∈ P, B.A e.1 e.2) := by
  have hge := sum_double_insert_ge_card hreal hP hS hT
  have hpos : 0 < P.card := Finset.Nonempty.card_pos hne
  omega

/-- Master `k`-anchor inequality (sharp integer form):
`(|P| - 2) * f(S, T) + ∑_{(x, y) ∈ P} A(x, y) ≥ |P|`. -/
theorem anchor_bound_ge_card {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hno : ¬ HasHit hit S T)
    (hP : ∀ e ∈ P, hit e.1 e.2)
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T) :
    (P.card : ℤ) ≤ ((P.card : ℤ) - 2) * B.score S T + ∑ e ∈ P, B.A e.1 e.2 := by
  classical
  refine anchor_bound_ge_card_local B S T P
    (hpm.fst_injOn_of_hit hP) (hpm.snd_injOn_of_hit hP) hS hT
    (hreal.score_nonpos_of_noHit (hpm.not_hasHit_union_image_fst hno hP hT))
    (hreal.score_nonpos_of_noHit (hpm.not_hasHit_union_image_snd hno hP hS)) ?_
  intro e he
  exact hreal.score_pos_of_hit (Finset.mem_insert_self e.1 S)
    (Finset.mem_insert_self e.2 T) (hP e he)

/-- Strict `k`-anchor inequality for any nonempty anchor set `P`:
`(|P| - 2) * f(S, T) + ∑_{(x, y) ∈ P} A(x, y) > 0`. -/
theorem anchor_bound_pos {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {S : Finset X} {T : Finset Y} {P : Finset (X × Y)}
    (hne : P.Nonempty) (hno : ¬ HasHit hit S T)
    (hP : ∀ e ∈ P, hit e.1 e.2)
    (hS : ∀ e ∈ P, e.1 ∉ S) (hT : ∀ e ∈ P, e.2 ∉ T) :
    0 < ((P.card : ℤ) - 2) * B.score S T + ∑ e ∈ P, B.A e.1 e.2 := by
  have hge := anchor_bound_ge_card hpm hreal hno hP hS hT
  have hpos : 0 < P.card := Finset.Nonempty.card_pos hne
  omega

/-- `Fin k`-indexed version: sum of left insertion gains `≤ -f(S, T)`. -/
theorem fin_sum_leftGain_le_neg_score {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {k : ℕ} {x : Fin k → X} {y : Fin k → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    ∑ i : Fin k, B.leftGain T (x i) ≤ -B.score S T := by
  classical
  let P : Finset (X × Y) := Finset.univ.image (fun i : Fin k => (x i, y i))
  have hP : ∀ e ∈ P, hit e.1 e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hmatch i
  have hSP : ∀ e ∈ P, e.1 ∉ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hS i
  have hTP : ∀ e ∈ P, e.2 ∉ T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hT i
  have hle := sum_leftGain_le_neg_score hpm hreal hno hP hSP hTP
  have hsum : ∑ e ∈ P, B.leftGain T e.1 = ∑ i : Fin k, B.leftGain T (x i) :=
    Finset.sum_image (fun i _ j _ h => hdist h)
  omega

/-- `Fin k`-indexed version: sum of right insertion gains `≤ -f(S, T)`. -/
theorem fin_sum_rightGain_le_neg_score {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {k : ℕ} {x : Fin k → X} {y : Fin k → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    ∑ i : Fin k, B.rightGain S (y i) ≤ -B.score S T := by
  classical
  let P : Finset (X × Y) := Finset.univ.image (fun i : Fin k => (x i, y i))
  have hP : ∀ e ∈ P, hit e.1 e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hmatch i
  have hSP : ∀ e ∈ P, e.1 ∉ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hS i
  have hTP : ∀ e ∈ P, e.2 ∉ T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hT i
  have hle := sum_rightGain_le_neg_score hpm hreal hno hP hSP hTP
  have hsum : ∑ e ∈ P, B.rightGain S e.2 = ∑ i : Fin k, B.rightGain S (y i) :=
    Finset.sum_image (fun i _ j _ h => hdist h)
  omega

/-- `Fin k`-indexed version: summed double-insertion inequality `≥ k`. -/
theorem fin_sum_double_insert_ge {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hreal : B.Realizes hit)
    {k : ℕ} {x : Fin k → X} {y : Fin k → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    (k : ℤ) ≤
      (k : ℤ) * B.score S T +
      (∑ i : Fin k, B.leftGain T (x i)) +
      (∑ i : Fin k, B.rightGain S (y i)) +
      (∑ i : Fin k, B.A (x i) (y i)) := by
  classical
  let P : Finset (X × Y) := Finset.univ.image (fun i : Fin k => (x i, y i))
  have hP : ∀ e ∈ P, hit e.1 e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hmatch i
  have hSP : ∀ e ∈ P, e.1 ∉ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hS i
  have hTP : ∀ e ∈ P, e.2 ∉ T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hT i
  have hge := sum_double_insert_ge_card hreal hP hSP hTP
  have hcard : P.card = k := by
    rw [Finset.card_image_of_injective _ hdist, Finset.card_fin]
  have hsumL : ∑ e ∈ P, B.leftGain T e.1 = ∑ i : Fin k, B.leftGain T (x i) :=
    Finset.sum_image (fun i _ j _ h => hdist h)
  have hsumR : ∑ e ∈ P, B.rightGain S e.2 = ∑ i : Fin k, B.rightGain S (y i) :=
    Finset.sum_image (fun i _ j _ h => hdist h)
  have hsumA : ∑ e ∈ P, B.A e.1 e.2 = ∑ i : Fin k, B.A (x i) (y i) :=
    Finset.sum_image (fun i _ j _ h => hdist h)
  rw [hcard, hsumL, hsumR, hsumA] at hge
  exact hge

/-- `Fin k`-indexed `k`-anchor theorem (sharp integer form):
`(k - 2) * f(S, T) + ∑_{i : Fin k} A(x i, y i) ≥ k`. -/
theorem fin_k_anchor_ge {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {k : ℕ} {x : Fin k → X} {y : Fin k → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    (k : ℤ) ≤ ((k : ℤ) - 2) * B.score S T + ∑ i : Fin k, B.A (x i) (y i) := by
  classical
  let P : Finset (X × Y) := Finset.univ.image (fun i : Fin k => (x i, y i))
  have hP : ∀ e ∈ P, hit e.1 e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hmatch i
  have hSP : ∀ e ∈ P, e.1 ∉ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hS i
  have hTP : ∀ e ∈ P, e.2 ∉ T := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hT i
  have hge := anchor_bound_ge_card hpm hreal hno hP hSP hTP
  have hcard : P.card = k := by
    rw [Finset.card_image_of_injective _ hdist, Finset.card_fin]
  have hsumA : ∑ e ∈ P, B.A e.1 e.2 = ∑ i : Fin k, B.A (x i) (y i) :=
    Finset.sum_image (fun i _ j _ h => hdist h)
  rw [hcard, hsumA] at hge
  exact hge

/-- `Fin k`-indexed `k`-anchor theorem (strict form for `k > 0`):
`(k - 2) * f(S, T) + ∑_{i : Fin k} A(x i, y i) > 0`. -/
theorem fin_k_anchor_pos {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {k : ℕ} (hk : 0 < k) {x : Fin k → X} {y : Fin k → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    0 < ((k : ℤ) - 2) * B.score S T + ∑ i : Fin k, B.A (x i) (y i) := by
  have hge := fin_k_anchor_ge hpm hreal hmatch hdist hno hS hT
  omega

/-- Two-sided `k`-anchor bounds for `k > 0`:
`-∑ A(x_i, y_i) < (k - 2) * f(S, T)` and `f(S, T) ≤ 0`. -/
theorem fin_k_anchor_bounds {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {k : ℕ} (hk : 0 < k) {x : Fin k → X} {y : Fin k → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    -(∑ i : Fin k, B.A (x i) (y i)) < ((k : ℤ) - 2) * B.score S T ∧ B.score S T ≤ 0 := by
  have hpos := fin_k_anchor_pos hpm hreal hk hmatch hdist hno hS hT
  have hle := hreal.score_nonpos_of_noHit hno
  exact ⟨by omega, hle⟩

end KAnchors

/-! ## 5. Three-Hits Specialization (`k = 3`) and Diagonal Sign Bounds -/

section ThreeHitsSpecial

variable {X : Type u} {Y : Type v}

/-- `Fin 3` left-gain bound: `p₀ + p₁ + p₂ ≤ -f(S, T)`. -/
theorem three_hits_fin_sum_leftGain_le {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x : Fin 3 → X} {y : Fin 3 → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    B.leftGain T (x 0) + B.leftGain T (x 1) + B.leftGain T (x 2) ≤ -B.score S T := by
  have h := fin_sum_leftGain_le_neg_score hpm hreal hmatch hdist hno hS hT
  simpa [Fin.sum_univ_three] using h

/-- `Fin 3` right-gain bound: `q₀ + q₁ + q₂ ≤ -f(S, T)`. -/
theorem three_hits_fin_sum_rightGain_le {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x : Fin 3 → X} {y : Fin 3 → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    B.rightGain S (y 0) + B.rightGain S (y 1) + B.rightGain S (y 2) ≤ -B.score S T := by
  have h := fin_sum_rightGain_le_neg_score hpm hreal hmatch hdist hno hS hT
  simpa [Fin.sum_univ_three] using h

/-- `Fin 3` double-insertion sum bound: `3f + ∑ p + ∑ q + ∑ A_{ii} ≥ 3 > 0`. -/
theorem three_hits_fin_double_insert_pos {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hreal : B.Realizes hit)
    {x : Fin 3 → X} {y : Fin 3 → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    0 < 3 * B.score S T +
      (B.leftGain T (x 0) + B.leftGain T (x 1) + B.leftGain T (x 2)) +
      (B.rightGain S (y 0) + B.rightGain S (y 1) + B.rightGain S (y 2)) +
      (B.A (x 0) (y 0) + B.A (x 1) (y 1) + B.A (x 2) (y 2)) := by
  have h := fin_sum_double_insert_ge hreal hmatch hdist hS hT
  simp only [Fin.sum_univ_three, Nat.cast_ofNat] at h
  omega

/-- `Fin 3` three-hits theorem (sharp integer form):
`3 - (A₀₀ + A₁₁ + A₂₂) ≤ f(S, T) ≤ 0`. -/
theorem three_hits_fin_bounds_sharp {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x : Fin 3 → X} {y : Fin 3 → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    3 - (B.A (x 0) (y 0) + B.A (x 1) (y 1) + B.A (x 2) (y 2)) ≤ B.score S T ∧
      B.score S T ≤ 0 := by
  have hge := fin_k_anchor_ge hpm hreal hmatch hdist hno hS hT
  have hle := hreal.score_nonpos_of_noHit hno
  simp only [Fin.sum_univ_three, Nat.cast_ofNat] at hge
  exact ⟨by omega, hle⟩

/-- `Fin 3` three-hits score + diagonal sum bound: `0 < f(S, T) + (A₀₀ + A₁₁ + A₂₂)`. -/
theorem three_hits_fin_score_add_diag_pos {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x : Fin 3 → X} {y : Fin 3 → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    0 < B.score S T + (B.A (x 0) (y 0) + B.A (x 1) (y 1) + B.A (x 2) (y 2)) := by
  have ⟨hlo, _⟩ := three_hits_fin_bounds_sharp hpm hreal hmatch hdist hno hS hT
  omega

/-- `Fin 3` three-hits theorem: `-(A₀₀ + A₁₁ + A₂₂) < f(S, T) ≤ 0`. -/
theorem three_hits_fin_bounds {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x : Fin 3 → X} {y : Fin 3 → Y} {S : Finset X} {T : Finset Y}
    (hmatch : ∀ i, hit (x i) (y i))
    (hdist : Function.Injective (fun i => (x i, y i)))
    (hno : ¬ HasHit hit S T)
    (hS : ∀ i, x i ∉ S) (hT : ∀ i, y i ∉ T) :
    -(B.A (x 0) (y 0) + B.A (x 1) (y 1) + B.A (x 2) (y 2)) < B.score S T ∧
      B.score S T ≤ 0 := by
  have ⟨hlo, hhi⟩ := three_hits_fin_bounds_sharp hpm hreal hmatch hdist hno hS hT
  exact ⟨by omega, hhi⟩

/-- Explicit three-pair sharp theorem: for three distinct matched pairs `(x₀, y₀)`, `(x₁, y₁)`,
`(x₂, y₂)` and any NO pair `(S, T)` avoiding all six endpoints,
`3 - (A₀₀ + A₁₁ + A₂₂) ≤ f(S, T) ≤ 0`. -/
theorem three_hits_bounds_sharp {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y} {S : Finset X} {T : Finset Y}
    (h0 : hit x₀ y₀) (h1 : hit x₁ y₁) (h2 : hit x₂ y₂)
    (h01 : (x₀, y₀) ≠ (x₁, y₁)) (h02 : (x₀, y₀) ≠ (x₂, y₂)) (h12 : (x₁, y₁) ≠ (x₂, y₂))
    (hno : ¬ HasHit hit S T)
    (hS : x₀ ∉ S ∧ x₁ ∉ S ∧ x₂ ∉ S) (hT : y₀ ∉ T ∧ y₁ ∉ T ∧ y₂ ∉ T) :
    3 - (B.A x₀ y₀ + B.A x₁ y₁ + B.A x₂ y₂) ≤ B.score S T ∧ B.score S T ≤ 0 := by
  classical
  let P : Finset (X × Y) := {(x₀, y₀), (x₁, y₁), (x₂, y₂)}
  have h1_not : (x₁, y₁) ∉ ({(x₂, y₂)} : Finset (X × Y)) := by
    simpa [Finset.mem_singleton] using h12
  have h0_not : (x₀, y₀) ∉ ({(x₁, y₁), (x₂, y₂)} : Finset (X × Y)) := by
    simp [Finset.mem_insert, Finset.mem_singleton, h01, h02]
  have hP : ∀ e ∈ P, hit e.1 e.2 := by
    intro e he
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  have hSP : ∀ e ∈ P, e.1 ∉ S := by
    intro e he
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hS.1
    · exact hS.2.1
    · exact hS.2.2
  have hTP : ∀ e ∈ P, e.2 ∉ T := by
    intro e he
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hT.1
    · exact hT.2.1
    · exact hT.2.2
  have hge := anchor_bound_ge_card hpm hreal hno hP hSP hTP
  have hcard : P.card = 3 := by
    simp only [P, Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h1_not,
      Finset.card_singleton]
  have hsumA : ∑ e ∈ P, B.A e.1 e.2 = B.A x₀ y₀ + B.A x₁ y₁ + B.A x₂ y₂ := by
    simp only [P, Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton]
    omega
  rw [hcard, hsumA] at hge
  have hle := hreal.score_nonpos_of_noHit hno
  exact ⟨by omega, hle⟩

/-- Explicit three-pair theorem: `-(A₀₀ + A₁₁ + A₂₂) < f(S, T) ≤ 0`. -/
theorem three_hits_bounds {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y} {S : Finset X} {T : Finset Y}
    (h0 : hit x₀ y₀) (h1 : hit x₁ y₁) (h2 : hit x₂ y₂)
    (h01 : (x₀, y₀) ≠ (x₁, y₁)) (h02 : (x₀, y₀) ≠ (x₂, y₂)) (h12 : (x₁, y₁) ≠ (x₂, y₂))
    (hno : ¬ HasHit hit S T)
    (hS : x₀ ∉ S ∧ x₁ ∉ S ∧ x₂ ∉ S) (hT : y₀ ∉ T ∧ y₁ ∉ T ∧ y₂ ∉ T) :
    -(B.A x₀ y₀ + B.A x₁ y₁ + B.A x₂ y₂) < B.score S T ∧ B.score S T ≤ 0 := by
  have ⟨hlo, hhi⟩ := three_hits_bounds_sharp hpm hreal h0 h1 h2 h01 h02 h12 hno hS hT
  exact ⟨by omega, hhi⟩

/-- Corollary of three-hits at `S = T = ∅`: the sum of any three distinct diagonal
coefficients is at least `3` (and strictly positive). -/
theorem three_diag_sum_ge_three {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y}
    (h0 : hit x₀ y₀) (h1 : hit x₁ y₁) (h2 : hit x₂ y₂)
    (h01 : (x₀, y₀) ≠ (x₁, y₁)) (h02 : (x₀, y₀) ≠ (x₂, y₂)) (h12 : (x₁, y₁) ≠ (x₂, y₂)) :
    3 ≤ B.A x₀ y₀ + B.A x₁ y₁ + B.A x₂ y₂ := by
  have ⟨hlo, hhi⟩ := three_hits_bounds_sharp hpm hreal h0 h1 h2 h01 h02 h12
    (not_hasHit_empty_left hit ∅)
    ⟨Finset.notMem_empty _, Finset.notMem_empty _, Finset.notMem_empty _⟩
    ⟨Finset.notMem_empty _, Finset.notMem_empty _, Finset.notMem_empty _⟩
  omega

/-- No three distinct matched pairs can all have nonpositive diagonal coefficients. -/
theorem not_three_nonpos_diag {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y}
    (h0 : hit x₀ y₀) (h1 : hit x₁ y₁) (h2 : hit x₂ y₂)
    (h01 : (x₀, y₀) ≠ (x₁, y₁)) (h02 : (x₀, y₀) ≠ (x₂, y₂)) (h12 : (x₁, y₁) ≠ (x₂, y₂)) :
    ¬ (B.A x₀ y₀ ≤ 0 ∧ B.A x₁ y₁ ≤ 0 ∧ B.A x₂ y₂ ≤ 0) := by
  have h := three_diag_sum_ge_three hpm hreal h0 h1 h2 h01 h02 h12
  omega

/-- Sharper `k = 2` corollary: for any two distinct matched pairs, `A₀₀ + A₁₁ ≥ 2`
(the base score `f(S, T)` cancels identically at `k = 2`). -/
theorem two_diag_sum_ge_two {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x₀ x₁ : X} {y₀ y₁ : Y}
    (h0 : hit x₀ y₀) (h1 : hit x₁ y₁) (h01 : (x₀, y₀) ≠ (x₁, y₁)) :
    2 ≤ B.A x₀ y₀ + B.A x₁ y₁ := by
  classical
  let P : Finset (X × Y) := {(x₀, y₀), (x₁, y₁)}
  have h0_not : (x₀, y₀) ∉ ({(x₁, y₁)} : Finset (X × Y)) := by
    simpa [Finset.mem_singleton] using h01
  have hP : ∀ e ∈ P, hit e.1 e.2 := by
    intro e he
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h0
    · exact h1
  have hge := anchor_bound_ge_card hpm hreal (S := ∅) (T := ∅)
    (not_hasHit_empty_left hit ∅) hP
    (fun _ _ => Finset.notMem_empty _) (fun _ _ => Finset.notMem_empty _)
  have hcard : P.card = 2 := by
    simp only [P, Finset.card_insert_of_notMem h0_not, Finset.card_singleton]
  have hsumA : ∑ e ∈ P, B.A e.1 e.2 = B.A x₀ y₀ + B.A x₁ y₁ := by
    simp only [P, Finset.sum_insert h0_not, Finset.sum_singleton]
  rw [hcard, hsumA] at hge
  omega

/-- Stronger pairwise sign bound: no two distinct matched pairs can both have nonpositive
diagonal coefficients. -/
theorem not_two_nonpos_diag {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {x₀ x₁ : X} {y₀ y₁ : Y}
    (h0 : hit x₀ y₀) (h1 : hit x₁ y₁) (h01 : (x₀, y₀) ≠ (x₁, y₁)) :
    ¬ (B.A x₀ y₀ ≤ 0 ∧ B.A x₁ y₁ ≤ 0) := by
  have h := two_diag_sum_ge_two hpm hreal h0 h1 h01
  omega

/-- For any set `P` of at least `2` matched pairs, taking the empty base `S = T = ∅`
gives `|P| ≤ ∑_{(x, y) ∈ P} A(x, y)`. -/
theorem diag_sum_ge_card_of_two_le {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {P : Finset (X × Y)} (hP : ∀ e ∈ P, hit e.1 e.2) (hcard : 2 ≤ P.card) :
    (P.card : ℤ) ≤ ∑ e ∈ P, B.A e.1 e.2 := by
  have hge := anchor_bound_ge_card hpm hreal (S := ∅) (T := ∅)
    (not_hasHit_empty_left hit ∅) hP
    (fun _ _ => Finset.notMem_empty _) (fun _ _ => Finset.notMem_empty _)
  have hc : B.score ∅ ∅ ≤ 0 := hreal.score_nonpos_of_noHit (not_hasHit_empty_left hit ∅)
  have h2 : (0 : ℤ) ≤ (P.card : ℤ) - 2 := by omega
  have hneg : 0 ≤ -B.score ∅ ∅ := by omega
  have hprod : 0 ≤ ((P.card : ℤ) - 2) * (-B.score ∅ ∅) := Int.mul_nonneg h2 hneg
  rw [Int.mul_neg] at hprod
  omega

/-- Any finite set of matched pairs whose diagonal coefficients are all nonpositive has
cardinality at most `1`. -/
theorem card_nonpos_diag_le_one {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {P : Finset (X × Y)} (hP : ∀ e ∈ P, hit e.1 e.2)
    (hA : ∀ e ∈ P, B.A e.1 e.2 ≤ 0) :
    P.card ≤ 1 := by
  by_contra hlt
  have hge := diag_sum_ge_card_of_two_le hpm hreal hP (by omega)
  have hsum : ∑ e ∈ P, B.A e.1 e.2 ≤ 0 := Finset.sum_nonpos hA
  omega

/-- Among any finite set of matched pairs, at most one diagonal coefficient is nonpositive. -/
theorem card_filter_nonpos_diag_le_one {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    (P : Finset (X × Y)) (hP : ∀ e ∈ P, hit e.1 e.2) :
    (P.filter (fun e => B.A e.1 e.2 ≤ 0)).card ≤ 1 := by
  refine card_nonpos_diag_le_one hpm hreal ?_ ?_
  · intro e he
    exact hP e (Finset.mem_filter.mp he).1
  · intro e he
    exact (Finset.mem_filter.mp he).2

/-- Any finite set of matched pairs whose diagonal coefficients are all nonpositive has
cardinality at most `2` (direct corollary; in fact `≤ 1` by `card_nonpos_diag_le_one`). -/
theorem card_nonpos_diag_le_two {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    {P : Finset (X × Y)} (hP : ∀ e ∈ P, hit e.1 e.2)
    (hA : ∀ e ∈ P, B.A e.1 e.2 ≤ 0) :
    P.card ≤ 2 :=
  Nat.le_trans (card_nonpos_diag_le_one hpm hreal hP hA) (by omega)

/-- Among any finite set of matched pairs, at most two diagonal coefficients are nonpositive. -/
theorem card_filter_nonpos_diag_le_two {B : BilinearForm X Y} {hit : X → Y → Prop}
    (hpm : PartialMatching hit) (hreal : B.Realizes hit)
    (P : Finset (X × Y)) (hP : ∀ e ∈ P, hit e.1 e.2) :
    (P.filter (fun e => B.A e.1 e.2 ≤ 0)).card ≤ 2 :=
  Nat.le_trans (card_filter_nonpos_diag_le_one hpm hreal P hP) (by omega)

end ThreeHitsSpecial

/-! ## 6. Axiom Audit -/

#print axioms BilinearForm.score_union_left
#print axioms BilinearForm.score_union_right
#print axioms BilinearForm.score_union_union
#print axioms BilinearForm.score_insert_left
#print axioms BilinearForm.score_insert_right
#print axioms BilinearForm.score_insert_insert
#print axioms BilinearForm.score_second_diff
#print axioms anchor_bound_ge_card_local
#print axioms anchor_bound_ge_card
#print axioms anchor_bound_pos
#print axioms fin_k_anchor_ge
#print axioms fin_k_anchor_pos
#print axioms fin_k_anchor_bounds
#print axioms three_hits_fin_sum_leftGain_le
#print axioms three_hits_fin_sum_rightGain_le
#print axioms three_hits_fin_double_insert_pos
#print axioms three_hits_fin_score_add_diag_pos
#print axioms three_hits_fin_bounds_sharp
#print axioms three_hits_fin_bounds
#print axioms three_hits_bounds_sharp
#print axioms three_hits_bounds
#print axioms three_diag_sum_ge_three
#print axioms not_three_nonpos_diag
#print axioms two_diag_sum_ge_two
#print axioms not_two_nonpos_diag
#print axioms diag_sum_ge_card_of_two_le
#print axioms card_nonpos_diag_le_one
#print axioms card_filter_nonpos_diag_le_one
#print axioms card_nonpos_diag_le_two
#print axioms card_filter_nonpos_diag_le_two

end ThreeHits
