import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Dissociated Column Subsets and Signed Profile Transfer

Certifies the core dissociated-set argument from `sprint/signed_profiles.md`:
given `0/1`-valued column vectors `v : Y → R → ℕ` on a finite coordinate type `R`
and a finite set `S : Finset Y`, there is a dissociated subset `B ⊆ S` with
`2 ^ #B ≤ (#B + 1) ^ Fintype.card R` such that every `y ∈ S \ B` admits disjoint
`P, Q ⊆ B` satisfying `v y + ∑ x ∈ Q, v x = ∑ x ∈ P, v x`.

When a constant-`1` coordinate is present, the signed coefficients sum to `1`
(`1 + #Q = #P`). Moreover, the same disjoint pair `(P, Q)` transfers the signed
combination simultaneously to every function `x ↦ ∑ r, v x r • c r` with
coefficients `c : R → G` in any abelian group `G`.
-/

namespace SignedColumns
open Finset

/-- A finite set `B` is dissociated for `v : Y → R → ℕ` if distinct subsets of `B`
have distinct coordinatewise sums. -/
def Dissociated {Y R : Type*} (v : Y → R → ℕ) (B : Finset Y) : Prop :=
  ∀ ⦃T₁ T₂ : Finset Y⦄, T₁ ⊆ B → T₂ ⊆ B →
    (∀ r, ∑ x ∈ T₁, v x r = ∑ x ∈ T₂, v x r) → T₁ = T₂

/-- The `{-1, 0, 1}`-valued sign indicator supported on `P` (`+1`) and `Q` (`-1`). -/
def sign {Y : Type*} [DecidableEq Y] (P Q : Finset Y) (x : Y) : ℤ :=
  if x ∈ P then 1 else if x ∈ Q then -1 else 0

/-- Evaluation of a leaf-coefficient function `c : R → G` on column `x` via `v x`. -/
def leafEval {Y R G : Type*} [Fintype R] [AddCommMonoid G]
    (v : Y → R → ℕ) (c : R → G) (x : Y) : G :=
  ∑ r : R, v x r • c r

theorem dissociated_empty {Y R : Type*} (v : Y → R → ℕ) : Dissociated v (∅ : Finset Y) := by
  intro T₁ T₂ h₁ h₂ _
  rw [subset_empty.mp h₁, subset_empty.mp h₂]

private lemma sum_le_card_of_le_one {Y : Type*} {T : Finset Y} {f : Y → ℕ}
    (hf : ∀ x ∈ T, f x ≤ 1) : ∑ x ∈ T, f x ≤ #T := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h₁ : f a ≤ 1 := hf a (mem_insert_self a s)
    have h₂ : ∑ x ∈ s, f x ≤ #s := ih fun x hx => hf x (mem_insert_of_mem hx)
    omega

private lemma sum_nsmul_right {Y G : Type*} [AddCommMonoid G]
    (T : Finset Y) (f : Y → ℕ) (a : G) :
    (∑ x ∈ T, f x) • a = ∑ x ∈ T, f x • a := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, add_nsmul, ih]

/-- Counting bound for a dissociated set of `0/1` vectors: `2 ^ #B ≤ (#B + 1) ^ |R|`. -/
theorem card_bound {Y R : Type*} [Fintype R]
    {v : Y → R → ℕ} {B : Finset Y}
    (hv : ∀ y ∈ B, ∀ r, v y r ≤ 1) (hd : Dissociated v B) :
    2 ^ #B ≤ (#B + 1) ^ Fintype.card R := by
  classical
  let φ : {T : Finset Y // T ∈ B.powerset} → (R → Fin (#B + 1)) := fun T r =>
    ⟨∑ x ∈ T.1, v x r, Nat.lt_succ_of_le (by
      have hsub : T.1 ⊆ B := mem_powerset.mp T.2
      exact (sum_le_card_of_le_one fun x hx => hv x (hsub hx) r).trans (card_le_card hsub))⟩
  have hφ : Function.Injective φ := by
    intro T₁ T₂ h
    apply Subtype.ext
    apply hd (mem_powerset.mp T₁.2) (mem_powerset.mp T₂.2)
    intro r
    exact congrArg Fin.val (congrFun h r)
  have hle := Fintype.card_le_of_injective φ hφ
  simpa [Fintype.card_coe, card_powerset, Fintype.card_fun, Fintype.card_fin] using hle

private lemma disjoint_relation_of_eq {Y R : Type*} [DecidableEq Y]
    {v : Y → R → ℕ} {B A C : Finset Y} {y : Y}
    (hA : A ⊆ B) (hC : C ⊆ B)
    (heq : ∀ r, v y r + ∑ x ∈ A, v x r = ∑ x ∈ C, v x r) :
    ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
      ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r := by
  refine ⟨C \ A, A \ C, sdiff_subset.trans hC, sdiff_subset.trans hA, ?_, ?_⟩
  · rw [disjoint_left]
    intro x hx₁ hx₂
    exact (mem_sdiff.mp hx₁).2 (mem_sdiff.mp hx₂).1
  · intro r
    have h₁ : ∑ x ∈ A, v x r = ∑ x ∈ A \ C, v x r + ∑ x ∈ A ∩ C, v x r := by
      rw [← sum_union (disjoint_sdiff_inter A C), sdiff_union_inter]
    have h₂ : ∑ x ∈ C, v x r = ∑ x ∈ C \ A, v x r + ∑ x ∈ A ∩ C, v x r := by
      rw [inter_comm A C, ← sum_union (disjoint_sdiff_inter C A), sdiff_union_inter]
    have h₃ := heq r
    rw [h₁, h₂, ← Nat.add_assoc] at h₃
    exact Nat.add_right_cancel h₃

/-- If `B` is dissociated and adjoining `y` breaks dissociation, then `v y` is a
disjoint signed sum of vectors in `B`. -/
theorem relation_of_not_dissociated {Y R : Type*} [DecidableEq Y]
    {v : Y → R → ℕ} {B : Finset Y} {y : Y}
    (hd : Dissociated v B) (hnd : ¬ Dissociated v (insert y B)) :
    ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
      ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r := by
  unfold Dissociated at hnd
  push_neg at hnd
  obtain ⟨T₁, T₂, hT₁, hT₂, hsum, hne⟩ := hnd
  have sub_erase : ∀ {T : Finset Y}, T ⊆ insert y B → T.erase y ⊆ B := by
    intro T hT x hx
    rcases mem_insert.mp (hT (mem_of_mem_erase hx)) with rfl | hxB
    · exact absurd hx (notMem_erase _ _)
    · exact hxB
  have sub_of_notMem : ∀ {T : Finset Y}, T ⊆ insert y B → y ∉ T → T ⊆ B := by
    intro T hT hyT x hx
    rcases mem_insert.mp (hT hx) with rfl | hxB
    · exact absurd hx hyT
    · exact hxB
  by_cases hy₁ : y ∈ T₁ <;> by_cases hy₂ : y ∈ T₂
  · exfalso
    have hsum' : ∀ r, ∑ x ∈ T₁.erase y, v x r = ∑ x ∈ T₂.erase y, v x r := by
      intro r
      have h₁ := add_sum_erase T₁ (fun x => v x r) hy₁
      have h₂ := add_sum_erase T₂ (fun x => v x r) hy₂
      exact Nat.add_left_cancel (by rw [h₁, h₂, hsum r])
    have heq := hd (sub_erase hT₁) (sub_erase hT₂) hsum'
    apply hne
    rw [← insert_erase hy₁, ← insert_erase hy₂, heq]
  · refine disjoint_relation_of_eq (sub_erase hT₁) (sub_of_notMem hT₂ hy₂) fun r => ?_
    rw [add_sum_erase T₁ (fun x => v x r) hy₁, hsum r]
  · refine disjoint_relation_of_eq (sub_erase hT₂) (sub_of_notMem hT₁ hy₁) fun r => ?_
    rw [add_sum_erase T₂ (fun x => v x r) hy₂, ← hsum r]
  · exact absurd (hd (sub_of_notMem hT₁ hy₁) (sub_of_notMem hT₂ hy₂) hsum) hne

/-- Core theorem: every `S : Finset Y` with `0/1` profiles `v : Y → R → ℕ` contains a
dissociated subset `B ⊆ S` with `2 ^ #B ≤ (#B + 1) ^ |R|` such that every `y ∈ S \ B`
has disjoint `P, Q ⊆ B` with `v y + ∑_Q v = ∑_P v`. -/
theorem exists_dissociated {Y R : Type*} [Fintype R]
    (v : Y → R → ℕ) (S : Finset Y) (hv : ∀ y ∈ S, ∀ r, v y r ≤ 1) :
    ∃ B ⊆ S, Dissociated v B ∧
      2 ^ #B ≤ (#B + 1) ^ Fintype.card R ∧
      ∀ y ∈ S, y ∉ B → ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
        ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r := by
  classical
  let ℱ : Finset (Finset Y) := S.powerset.filter (Dissociated v)
  have hne : ℱ.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S), dissociated_empty v⟩⟩
  obtain ⟨B, hBℱ, hmax⟩ := exists_max_image ℱ Finset.card hne
  have hBS : B ⊆ S := mem_powerset.mp (mem_filter.mp hBℱ).1
  have hBd : Dissociated v B := (mem_filter.mp hBℱ).2
  refine ⟨B, hBS, hBd, card_bound (fun y hy => hv y (hBS hy)) hBd, ?_⟩
  intro y hyS hyB
  have hnd : ¬ Dissociated v (insert y B) := by
    intro hd'
    have hmem : insert y B ∈ ℱ :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hyS, hBS⟩), hd'⟩
    have hle := hmax (insert y B) hmem
    rw [card_insert_of_notMem hyB] at hle
    exact Nat.not_succ_le_self #B hle
  exact relation_of_not_dissociated hBd hnd

/-- Constant-`1` coordinate forces `1 + #Q = #P`. -/
theorem card_pos_eq_succ_neg {Y R : Type*}
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y} {r₀ : R}
    (hy : v y r₀ = 1) (hP : ∀ x ∈ P, v x r₀ = 1) (hQ : ∀ x ∈ Q, v x r₀ = 1)
    (hrel : v y r₀ + ∑ x ∈ Q, v x r₀ = ∑ x ∈ P, v x r₀) :
    1 + #Q = #P := by
  have hsumP : ∑ x ∈ P, v x r₀ = #P := by
    rw [sum_congr rfl fun x hx => hP x hx]
    simp
  have hsumQ : ∑ x ∈ Q, v x r₀ = #Q := by
    rw [sum_congr rfl fun x hx => hQ x hx]
    simp
  rw [hy, hsumQ, hsumP] at hrel
  exact hrel

theorem sign_mem_union {Y : Type*} [DecidableEq Y] {P Q : Finset Y}
    (hdisj : Disjoint P Q) {x : Y} (hx : x ∈ P ∪ Q) :
    sign P Q x = 1 ∨ sign P Q x = -1 := by
  rcases mem_union.mp hx with hxP | hxQ
  · left
    simp [sign, hxP]
  · right
    have hxP : x ∉ P := disjoint_right.mp hdisj hxQ
    simp [sign, hxP, hxQ]

theorem sum_sign_union {Y : Type*} [DecidableEq Y] {P Q : Finset Y}
    (hdisj : Disjoint P Q) :
    ∑ x ∈ P ∪ Q, sign P Q x = (#P : ℤ) - #Q := by
  rw [sum_union hdisj]
  have hP : ∑ x ∈ P, sign P Q x = (#P : ℤ) := by
    calc
      ∑ x ∈ P, sign P Q x = ∑ _x ∈ P, (1 : ℤ) :=
        sum_congr rfl fun x hx => by simp [sign, hx]
      _ = (#P : ℤ) := by simp
  have hQ : ∑ x ∈ Q, sign P Q x = -(#Q : ℤ) := by
    calc
      ∑ x ∈ Q, sign P Q x = ∑ _x ∈ Q, (-1 : ℤ) :=
        sum_congr rfl fun x hx => by simp [sign, disjoint_right.mp hdisj hx, hx]
      _ = -(#Q : ℤ) := by simp
  rw [hP, hQ, sub_eq_add_neg]

theorem sum_sign_superset {Y : Type*} [DecidableEq Y] {B P Q : Finset Y}
    (hP : P ⊆ B) (hQ : Q ⊆ B) :
    ∑ x ∈ B, sign P Q x = ∑ x ∈ P ∪ Q, sign P Q x := by
  symm
  apply sum_subset (union_subset hP hQ)
  intro x _ hx
  have hxP : x ∉ P := fun h => hx (mem_union_left Q h)
  have hxQ : x ∉ Q := fun h => hx (mem_union_right P h)
  simp [sign, hxP, hxQ]

/-- Sum of signs equals `1` in `ℤ` whenever a constant-`1` coordinate is present. -/
theorem sum_sign_eq_one {Y R : Type*} [DecidableEq Y]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y} {r₀ : R}
    (hdisj : Disjoint P Q)
    (hy : v y r₀ = 1) (hP : ∀ x ∈ P, v x r₀ = 1) (hQ : ∀ x ∈ Q, v x r₀ = 1)
    (hrel : v y r₀ + ∑ x ∈ Q, v x r₀ = ∑ x ∈ P, v x r₀) :
    ∑ x ∈ P ∪ Q, sign P Q x = 1 := by
  rw [sum_sign_union hdisj]
  have hcard := card_pos_eq_succ_neg hy hP hQ hrel
  have hz : (1 : ℤ) + (#Q : ℤ) = (#P : ℤ) := by exact_mod_cast hcard
  exact sub_eq_iff_eq_add.mpr (by rw [← hz, add_comm])

/-- For `0/1` indicators `v x r ≤ 1`, `leafEval v c x` matches the conditional sum over active leaves. -/
theorem leafEval_eq_sum_ite {Y R G : Type*} [Fintype R] [AddCommMonoid G]
    {v : Y → R → ℕ} {x : Y} (hv : ∀ r, v x r ≤ 1) (c : R → G) :
    leafEval v c x = ∑ r : R, if v x r = 1 then c r else 0 := by
  unfold leafEval
  apply sum_congr rfl
  intro r _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hv r) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Additive transfer of the column relation to `leafEval v c` in any `AddCommMonoid`. -/
theorem leafEval_relation {Y R G : Type*} [Fintype R] [AddCommMonoid G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) :
    leafEval v c y + ∑ x ∈ Q, leafEval v c x = ∑ x ∈ P, leafEval v c x := by
  unfold leafEval
  rw [sum_comm (s := Q) (t := univ), ← sum_add_distrib]
  calc
    ∑ r : R, (v y r • c r + ∑ x ∈ Q, v x r • c r)
        = ∑ r : R, (v y r + ∑ x ∈ Q, v x r) • c r := by
            apply sum_congr rfl
            intro r _
            rw [add_nsmul, sum_nsmul_right]
    _ = ∑ r : R, (∑ x ∈ P, v x r) • c r := by
            apply sum_congr rfl
            intro r _
            rw [hrel r]
    _ = ∑ r : R, ∑ x ∈ P, v x r • c r := by
            apply sum_congr rfl
            intro r _
            rw [sum_nsmul_right]
    _ = ∑ x ∈ P, ∑ r : R, v x r • c r := sum_comm

/-- Difference transfer in any abelian group `G`. -/
theorem leafEval_eq_sub {Y R G : Type*} [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) :
    leafEval v c y = (∑ x ∈ P, leafEval v c x) - ∑ x ∈ Q, leafEval v c x :=
  eq_sub_of_add_eq (leafEval_relation hrel c)

theorem sum_sign_zsmul {Y G : Type*} [DecidableEq Y] [AddCommGroup G]
    {P Q : Finset Y} (hdisj : Disjoint P Q) (f : Y → G) :
    ∑ x ∈ P ∪ Q, sign P Q x • f x = (∑ x ∈ P, f x) - ∑ x ∈ Q, f x := by
  rw [sum_union hdisj]
  have hP : ∑ x ∈ P, sign P Q x • f x = ∑ x ∈ P, f x :=
    sum_congr rfl fun x hx => by simp [sign, hx]
  have hQ : ∑ x ∈ Q, sign P Q x • f x = -∑ x ∈ Q, f x := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => by simp [sign, disjoint_right.mp hdisj hx, hx]
  rw [hP, hQ, sub_eq_add_neg]

/-- Signed-sum transfer to all leaf-coefficient functions in any abelian group `G`. -/
theorem leafEval_eq_signed_sum {Y R G : Type*} [DecidableEq Y] [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hdisj : Disjoint P Q)
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) :
    leafEval v c y = ∑ x ∈ P ∪ Q, sign P Q x • leafEval v c x := by
  rw [sum_sign_zsmul hdisj, leafEval_eq_sub hrel]

/-- Transfer for any `f : Y → G` agreeing with `leafEval v c` on `insert y (P ∪ Q)`. -/
theorem transfer_of_leaf_rep {Y R G : Type*} [DecidableEq Y] [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hdisj : Disjoint P Q)
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    {f : Y → G} {c : R → G}
    (hy : f y = leafEval v c y) (hPQ : ∀ x ∈ P ∪ Q, f x = leafEval v c x) :
    f y = ∑ x ∈ P ∪ Q, sign P Q x • f x := by
  rw [hy, leafEval_eq_signed_sum hdisj hrel c]
  exact sum_congr rfl fun x hx => by rw [hPQ x hx]

/-- Vanishing consequence: if a leaf-coefficient function vanishes on `P` and `Q`, it vanishes at `y`. -/
theorem leafEval_eq_zero_of_eq_zero {Y R G : Type*} [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) (hP : ∀ x ∈ P, leafEval v c x = 0) (hQ : ∀ x ∈ Q, leafEval v c x = 0) :
    leafEval v c y = 0 := by
  rw [leafEval_eq_sub hrel, sum_eq_zero hP, sum_eq_zero hQ, sub_self]

/-- Full bundled theorem: with a constant-`1` coordinate `r₀`, there is `B ⊆ S` with
`2 ^ #B ≤ (#B + 1) ^ |R|` such that every `y ∈ S \ B` has disjoint `P, Q ⊆ B` whose
signs sum to `1` and simultaneously transfer every abelian-group leaf-coefficient function. -/
theorem exists_signed_combination.{u} {Y R : Type*} [DecidableEq Y] [Fintype R]
    (v : Y → R → ℕ) (S : Finset Y) (hv : ∀ y ∈ S, ∀ r, v y r ≤ 1)
    (r₀ : R) (hr₀ : ∀ y ∈ S, v y r₀ = 1) :
    ∃ B ⊆ S, 2 ^ #B ≤ (#B + 1) ^ Fintype.card R ∧
      ∀ y ∈ S, y ∉ B → ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
        (∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r) ∧
        1 + #Q = #P ∧
        ∑ x ∈ P ∪ Q, sign P Q x = 1 ∧
        ∀ {G : Type u} [AddCommGroup G] (c : R → G),
          leafEval v c y = ∑ x ∈ P ∪ Q, sign P Q x • leafEval v c x := by
  obtain ⟨B, hBS, _, hcard, hrep⟩ := exists_dissociated v S hv
  refine ⟨B, hBS, hcard, fun y hyS hyB => ?_⟩
  obtain ⟨P, Q, hP, hQ, hdisj, hrel⟩ := hrep y hyS hyB
  have hy₀ : v y r₀ = 1 := hr₀ y hyS
  have hP₀ : ∀ x ∈ P, v x r₀ = 1 := fun x hx => hr₀ x (hBS (hP hx))
  have hQ₀ : ∀ x ∈ Q, v x r₀ = 1 := fun x hx => hr₀ x (hBS (hQ hx))
  exact ⟨P, Q, hP, hQ, hdisj, hrel,
    card_pos_eq_succ_neg hy₀ hP₀ hQ₀ (hrel r₀),
    sum_sign_eq_one hdisj hy₀ hP₀ hQ₀ (hrel r₀),
    fun c => leafEval_eq_signed_sum hdisj hrel c⟩

end SignedColumns
