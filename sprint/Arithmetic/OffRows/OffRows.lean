import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Powerset

/-!
# Off-matching row bound from matched-pair-free absolute-sum / score bounds

Given `S : Finset X`, `T : Finset Y`, `A : X → Y → ℤ`, `u : X → ℤ`, `L : ℤ`,
and a relation `rel : X → Y → Prop` where each row `x ∈ S` has at most one
matched column in `T`:

1. If `-L ≤ score b A u U V ≤ 0` for all `U ⊆ S`, `V ⊆ T` containing no
   matched pair, where `score b A u U V = b V + ∑ x ∈ U, (u x + ∑ y ∈ V, A x y)`,
   then `∑ x ∈ U, |u x + ∑ y ∈ V, A x y| ≤ L` for all such `U, V`.
2. Under the absolute-sum bound `∑ x ∈ U, |u x + ∑ y ∈ V, A x y| ≤ L` for all
   matched-pair-free `U ⊆ S`, `V ⊆ T`, at most `4 * L` rows `x ∈ S` admit a
   nonmatched entry `y ∈ T` with `A x y ≠ 0`.
-/

noncomputable section

namespace Arithmetic.OffRows

open Finset
open scoped Classical

/-- The affine score `b V + ∑ x ∈ U, (u x + ∑ y ∈ V, A x y)`. -/
def score {X Y : Type*} (b : Finset Y → ℤ) (A : X → Y → ℤ) (u : X → ℤ)
    (U : Finset X) (V : Finset Y) : ℤ :=
  b V + ∑ x ∈ U, (u x + ∑ y ∈ V, A x y)

/-- Rows in `S` that have at least one nonzero nonmatched entry in `T`. -/
def offRows {X Y : Type*} (S : Finset X) (T : Finset Y)
    (A : X → Y → ℤ) (rel : X → Y → Prop) : Finset X :=
  S.filter (fun x => ∃ y ∈ T, ¬ rel x y ∧ A x y ≠ 0)

@[simp] theorem mem_offRows {X Y : Type*} {S : Finset X} {T : Finset Y}
    {A : X → Y → ℤ} {rel : X → Y → Prop} {x : X} :
    x ∈ offRows S T A rel ↔ x ∈ S ∧ ∃ y ∈ T, ¬ rel x y ∧ A x y ≠ 0 :=
  Finset.mem_filter

/-- Pointwise derivation of the absolute-sum bound on `(U, V)` from two-sided
score bounds on all subsets `U' ⊆ U`, by splitting `U` into nonnegative and
negative rows and subtracting. -/
theorem sum_abs_le_of_score_bounds_on {X Y : Type*}
    (b : Finset Y → ℤ) (A : X → Y → ℤ) (u : X → ℤ) (L : ℤ)
    (U : Finset X) (V : Finset Y)
    (hscore : ∀ U' ⊆ U, -L ≤ score b A u U' V ∧ score b A u U' V ≤ 0) :
    ∑ x ∈ U, |u x + ∑ y ∈ V, A x y| ≤ L := by
  let f : X → ℤ := fun x => u x + ∑ y ∈ V, A x y
  let Upos : Finset X := U.filter (fun x => 0 ≤ f x)
  let Uneg : Finset X := U.filter (fun x => ¬ 0 ≤ f x)
  have hpos : b V + ∑ x ∈ Upos, f x ≤ 0 :=
    (hscore Upos (Finset.filter_subset _ U)).2
  have hneg : -L ≤ b V + ∑ x ∈ Uneg, f x :=
    (hscore Uneg (Finset.filter_subset _ U)).1
  have hsum : ∑ x ∈ U, |f x| = (∑ x ∈ Upos, f x) - ∑ x ∈ Uneg, f x := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun x => 0 ≤ f x) (fun x => |f x|)]
    have h1 : ∑ x ∈ Upos, |f x| = ∑ x ∈ Upos, f x :=
      Finset.sum_congr rfl fun x hx => abs_of_nonneg (Finset.mem_filter.mp hx).2
    have h2 : ∑ x ∈ Uneg, |f x| = - ∑ x ∈ Uneg, f x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx =>
        abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hx).2)
    rw [h1, h2, sub_eq_add_neg]
  change ∑ x ∈ U, |f x| ≤ L
  omega

/-- Derivation of the matched-pair-free absolute-sum hypothesis from two-sided
score bounds `-L ≤ score b A u U V ≤ 0` on all matched-pair-free `U ⊆ S`, `V ⊆ T`. -/
theorem sum_abs_le_of_score_bounds {X Y : Type*}
    (S : Finset X) (T : Finset Y)
    (b : Finset Y → ℤ) (A : X → Y → ℤ) (u : X → ℤ) (L : ℤ)
    (rel : X → Y → Prop)
    (hscore : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) →
      -L ≤ score b A u U V ∧ score b A u U V ≤ 0)
    {U : Finset X} {V : Finset Y}
    (hU : U ⊆ S) (hV : V ⊆ T) (hno : ∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) :
    ∑ x ∈ U, |u x + ∑ y ∈ V, A x y| ≤ L := by
  refine sum_abs_le_of_score_bounds_on b A u L U V fun U' hU' => ?_
  exact hscore U' (hU'.trans hU) V hV fun x hx y hy => hno x (hU' hx) y hy

/-- Pairing subsets of `insert a s` by toggling `a ∉ s`. -/
theorem sum_powerset_insert {Y : Type*} (s : Finset Y) {a : Y} (ha : a ∉ s)
    (g : Finset Y → ℤ) :
    ∑ V ∈ (insert a s).powerset, g V = ∑ W ∈ s.powerset, (g W + g (insert a W)) := by
  rw [Finset.powerset_insert]
  have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro V hVs hVi
    rcases Finset.mem_image.mp hVi with ⟨W, _, rfl⟩
    exact Finset.notMem_of_mem_powerset_of_notMem hVs ha (Finset.mem_insert_self a W)
  have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset Y)) := by
    intro W₁ hW₁ W₂ hW₂ hEq
    have ha₁ : a ∉ W₁ := Finset.notMem_of_mem_powerset_of_notMem hW₁ ha
    have ha₂ : a ∉ W₂ := Finset.notMem_of_mem_powerset_of_notMem hW₂ ha
    have hErase := congrArg (fun W => W.erase a) hEq
    simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using hErase
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

/-- For a row `x` with at most one matched column in `T` and a nonmatched column
`y₀ ∈ T`, summing `|u x + ∑ y ∈ V, A x y|` over all `V ⊆ T` avoiding the mate of
`x` is at least `2 ^ T.card * |A x y₀| / 4`. -/
theorem row_powerset_abs_lower_bound {X Y : Type*}
    (T : Finset Y) (A : X → Y → ℤ) (u : X → ℤ) (rel : X → Y → Prop)
    (x : X) (y₀ : Y)
    (huniq : ∀ y₁ ∈ T, ∀ y₂ ∈ T, rel x y₁ → rel x y₂ → y₁ = y₂)
    (hy₀T : y₀ ∈ T) (hy₀rel : ¬ rel x y₀) :
    (2 ^ T.card : ℤ) * |A x y₀| ≤
      4 * ∑ V ∈ T.powerset.filter (fun V => ∀ y ∈ V, ¬ rel x y),
        |u x + ∑ y ∈ V, A x y| := by
  let Tx : Finset Y := T.filter (fun y => ¬ rel x y)
  have hfilt : T.powerset.filter (fun V => ∀ y ∈ V, ¬ rel x y) = Tx.powerset := by
    ext V
    simp only [Tx, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
    exact ⟨fun ⟨h1, h2⟩ y hy => ⟨h1 hy, h2 y hy⟩,
      fun h => ⟨fun y hy => (h hy).1, fun y hy => (h hy).2⟩⟩
  rw [hfilt]
  have hy₀Tx : y₀ ∈ Tx := Finset.mem_filter.mpr ⟨hy₀T, hy₀rel⟩
  let Tx' : Finset Y := Tx.erase y₀
  have hy₀Tx' : y₀ ∉ Tx' := Finset.notMem_erase y₀ Tx
  have hins : insert y₀ Tx' = Tx := Finset.insert_erase hy₀Tx
  have hmate : (T.filter (fun y => rel x y)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro y₁ hy₁ y₂ hy₂
    exact huniq y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
  have hsplit : (T.filter (fun y => rel x y)).card + Tx.card = T.card := by
    have hd : Disjoint (T.filter (fun y => rel x y)) Tx := by
      exact Finset.disjoint_left.mpr fun _ h k =>
        (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext y
    by_cases h : rel x y <;> simp [Tx,h]
  have herase : Tx'.card + 1 = Tx.card := Finset.card_erase_add_one hy₀Tx
  have hcard_le : T.card ≤ Tx'.card + 2 := by omega
  have hpow_nat : 2 ^ T.card ≤ 4 * 2 ^ Tx'.card := by
    calc 2 ^ T.card ≤ 2 ^ (Tx'.card + 2) := Nat.pow_le_pow_right (by decide) hcard_le
    _ = 4 * 2 ^ Tx'.card := by rw [pow_add]; omega
  have hpow_int : (2 ^ T.card : ℤ) ≤ 4 * (2 ^ Tx'.card : ℤ) := by
    exact_mod_cast hpow_nat
  have hsum_lb :
      (2 ^ Tx'.card : ℤ) * |A x y₀| ≤
        ∑ V ∈ Tx.powerset, |u x + ∑ y ∈ V, A x y| := by
    rw [← hins, sum_powerset_insert Tx' hy₀Tx']
    calc
      (2 ^ Tx'.card : ℤ) * |A x y₀|
          = ∑ _W ∈ Tx'.powerset, |A x y₀| := by
            simp [Finset.sum_const, Finset.card_powerset]
      _ ≤ ∑ W ∈ Tx'.powerset,
            (|u x + ∑ y ∈ W, A x y| + |u x + ∑ y ∈ insert y₀ W, A x y|) := by
            refine Finset.sum_le_sum fun W hW => ?_
            have hy₀W : y₀ ∉ W := Finset.notMem_of_mem_powerset_of_notMem hW hy₀Tx'
            rw [Finset.sum_insert hy₀W]
            set a : ℤ := u x + ∑ y ∈ W, A x y
            set b : ℤ := A x y₀
            have hadd : u x + (b + ∑ y ∈ W, A x y) = a + b := by omega
            rw [hadd]
            calc |b| = |(a + b) + (-a)| := by congr 1; omega
            _ ≤ |a + b| + |-a| := abs_add_le (a + b) (-a)
            _ = |a| + |a + b| := by rw [abs_neg, add_comm]
  calc
    (2 ^ T.card : ℤ) * |A x y₀|
        ≤ (4 * (2 ^ Tx'.card : ℤ)) * |A x y₀| :=
          mul_le_mul_of_nonneg_right hpow_int (abs_nonneg _)
    _ = 4 * ((2 ^ Tx'.card : ℤ) * |A x y₀|) := by rw [mul_assoc]
    _ ≤ 4 * ∑ V ∈ Tx.powerset, |u x + ∑ y ∈ V, A x y| :=
          mul_le_mul_of_nonneg_left hsum_lb (by decide)

/-- Any finite set `R ⊆ S` of rows each having a nonzero nonmatched entry in `T`
has cardinality at most `4 * L` under the matched-pair-free absolute-sum bound. -/
theorem card_le_of_sum_abs {X Y : Type*}
    (S : Finset X) (T : Finset Y)
    (A : X → Y → ℤ) (u : X → ℤ) (L : ℤ)
    (rel : X → Y → Prop)
    (hrel : ∀ x ∈ S, ∀ y₁ ∈ T, ∀ y₂ ∈ T, rel x y₁ → rel x y₂ → y₁ = y₂)
    (hbound : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) →
      ∑ x ∈ U, |u x + ∑ y ∈ V, A x y| ≤ L)
    (R : Finset X)
    (hR : ∀ x ∈ R, x ∈ S ∧ ∃ y ∈ T, ¬ rel x y ∧ A x y ≠ 0) :
    (R.card : ℤ) ≤ 4 * L := by
  have hupper :
      ∑ V ∈ T.powerset, ∑ x ∈ R,
        (if ∀ y ∈ V, ¬ rel x y then |u x + ∑ y ∈ V, A x y| else 0)
        ≤ (2 ^ T.card : ℤ) * L := by
    calc
      ∑ V ∈ T.powerset, ∑ x ∈ R,
          (if ∀ y ∈ V, ¬ rel x y then |u x + ∑ y ∈ V, A x y| else 0)
          = ∑ V ∈ T.powerset, ∑ x ∈ R.filter (fun x => ∀ y ∈ V, ¬ rel x y),
              |u x + ∑ y ∈ V, A x y| := by
            refine Finset.sum_congr rfl fun V _ => ?_
            rw [Finset.sum_filter]
      _ ≤ ∑ _V ∈ T.powerset, L := by
            refine Finset.sum_le_sum fun V hV => ?_
            refine hbound (R.filter fun x => ∀ y ∈ V, ¬ rel x y) ?_
              V (Finset.mem_powerset.mp hV) ?_
            · intro x hx
              exact (hR x (Finset.mem_filter.mp hx).1).1
            · intro x hx
              exact (Finset.mem_filter.mp hx).2
      _ = (2 ^ T.card : ℤ) * L := by
            simp [Finset.sum_const, Finset.card_powerset]
  have hlower :
      (R.card : ℤ) * (2 ^ T.card : ℤ) ≤
        4 * ∑ V ∈ T.powerset, ∑ x ∈ R,
          (if ∀ y ∈ V, ¬ rel x y then |u x + ∑ y ∈ V, A x y| else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      (R.card : ℤ) * (2 ^ T.card : ℤ)
          = ∑ _x ∈ R, (2 ^ T.card : ℤ) := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ R, 4 * ∑ V ∈ T.powerset,
            (if ∀ y ∈ V, ¬ rel x y then |u x + ∑ y ∈ V, A x y| else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rcases hR x hx with ⟨hxS, y₀, hy₀T, hy₀rel, hy₀ne⟩
            rw [← Finset.sum_filter]
            have h1 : (1 : ℤ) ≤ |A x y₀| := by
              have hpos : 0 < |A x y₀| := abs_pos.mpr hy₀ne
              omega
            have hpow_nn : (0 : ℤ) ≤ (2 ^ T.card : ℤ) := pow_nonneg (by decide) _
            calc
              (2 ^ T.card : ℤ)
                  = (2 ^ T.card : ℤ) * 1 := (mul_one _).symm
              _ ≤ (2 ^ T.card : ℤ) * |A x y₀| := mul_le_mul_of_nonneg_left h1 hpow_nn
              _ ≤ 4 * ∑ V ∈ T.powerset.filter (fun V => ∀ y ∈ V, ¬ rel x y),
                    |u x + ∑ y ∈ V, A x y| :=
                  row_powerset_abs_lower_bound T A u rel x y₀ (hrel x hxS) hy₀T hy₀rel
  have hmul : (R.card : ℤ) * (2 ^ T.card : ℤ) ≤ (4 * L) * (2 ^ T.card : ℤ) := by
    calc
      (R.card : ℤ) * (2 ^ T.card : ℤ)
          ≤ 4 * ∑ V ∈ T.powerset, ∑ x ∈ R,
              (if ∀ y ∈ V, ¬ rel x y then |u x + ∑ y ∈ V, A x y| else 0) := hlower
      _ ≤ 4 * ((2 ^ T.card : ℤ) * L) := mul_le_mul_of_nonneg_left hupper (by decide)
      _ = (4 * L) * (2 ^ T.card : ℤ) := by
            rw [mul_comm ((2 ^ T.card : ℤ)) L, ← mul_assoc]
  have hpow_pos : (0 : ℤ) < (2 ^ T.card : ℤ) := pow_pos (by decide) _
  exact le_of_mul_le_mul_right hmul hpow_pos

/-- At most `4 * L` rows in `S` have a nonzero nonmatched entry in `T` under
the matched-pair-free absolute-sum bound. -/
theorem offRows_card_le_of_sum_abs {X Y : Type*}
    (S : Finset X) (T : Finset Y)
    (A : X → Y → ℤ) (u : X → ℤ) (L : ℤ)
    (rel : X → Y → Prop)
    (hrel : ∀ x ∈ S, ∀ y₁ ∈ T, ∀ y₂ ∈ T, rel x y₁ → rel x y₂ → y₁ = y₂)
    (hbound : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) →
      ∑ x ∈ U, |u x + ∑ y ∈ V, A x y| ≤ L) :
    ((offRows S T A rel).card : ℤ) ≤ 4 * L :=
  card_le_of_sum_abs S T A u L rel hrel hbound (offRows S T A rel)
    (fun _ hx => mem_offRows.mp hx)

/-- `ℕ`-valued corollary of `offRows_card_le_of_sum_abs` for `L : ℕ`. -/
theorem offRows_card_le_of_sum_abs_nat {X Y : Type*}
    (S : Finset X) (T : Finset Y)
    (A : X → Y → ℤ) (u : X → ℤ) (L : ℕ)
    (rel : X → Y → Prop)
    (hrel : ∀ x ∈ S, ∀ y₁ ∈ T, ∀ y₂ ∈ T, rel x y₁ → rel x y₂ → y₁ = y₂)
    (hbound : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) →
      ∑ x ∈ U, |u x + ∑ y ∈ V, A x y| ≤ (L : ℤ)) :
    (offRows S T A rel).card ≤ 4 * L := by
  have h := offRows_card_le_of_sum_abs S T A u (L : ℤ) rel hrel hbound
  exact_mod_cast h

/-- Any finite set `R ⊆ S` of rows each having a nonzero nonmatched entry in `T`
has cardinality at most `4 * L` under the two-sided score bound `-L ≤ score ≤ 0`. -/
theorem card_le_of_score_bounds {X Y : Type*}
    (S : Finset X) (T : Finset Y)
    (b : Finset Y → ℤ) (A : X → Y → ℤ) (u : X → ℤ) (L : ℤ)
    (rel : X → Y → Prop)
    (hrel : ∀ x ∈ S, ∀ y₁ ∈ T, ∀ y₂ ∈ T, rel x y₁ → rel x y₂ → y₁ = y₂)
    (hscore : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) →
      -L ≤ score b A u U V ∧ score b A u U V ≤ 0)
    (R : Finset X)
    (hR : ∀ x ∈ R, x ∈ S ∧ ∃ y ∈ T, ¬ rel x y ∧ A x y ≠ 0) :
    (R.card : ℤ) ≤ 4 * L :=
  card_le_of_sum_abs S T A u L rel hrel
    (fun _ hU _ hV hno => sum_abs_le_of_score_bounds S T b A u L rel hscore hU hV hno)
    R hR

/-- At most `4 * L` rows in `S` have a nonzero nonmatched entry in `T` under
the two-sided score bound `-L ≤ score b A u U V ≤ 0`. -/
theorem offRows_card_le_of_score_bounds {X Y : Type*}
    (S : Finset X) (T : Finset Y)
    (b : Finset Y → ℤ) (A : X → Y → ℤ) (u : X → ℤ) (L : ℤ)
    (rel : X → Y → Prop)
    (hrel : ∀ x ∈ S, ∀ y₁ ∈ T, ∀ y₂ ∈ T, rel x y₁ → rel x y₂ → y₁ = y₂)
    (hscore : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) →
      -L ≤ score b A u U V ∧ score b A u U V ≤ 0) :
    ((offRows S T A rel).card : ℤ) ≤ 4 * L :=
  card_le_of_score_bounds S T b A u L rel hrel hscore (offRows S T A rel)
    (fun _ hx => mem_offRows.mp hx)

/-- `ℕ`-valued corollary of `offRows_card_le_of_score_bounds` for `L : ℕ`. -/
theorem offRows_card_le_of_score_bounds_nat {X Y : Type*}
    (S : Finset X) (T : Finset Y)
    (b : Finset Y → ℤ) (A : X → Y → ℤ) (u : X → ℤ) (L : ℕ)
    (rel : X → Y → Prop)
    (hrel : ∀ x ∈ S, ∀ y₁ ∈ T, ∀ y₂ ∈ T, rel x y₁ → rel x y₂ → y₁ = y₂)
    (hscore : ∀ U ⊆ S, ∀ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬ rel x y) →
      -(L : ℤ) ≤ score b A u U V ∧ score b A u U V ≤ 0) :
    (offRows S T A rel).card ≤ 4 * L := by
  have h := offRows_card_le_of_score_bounds S T b A u (L : ℤ) rel hrel hscore
  exact_mod_cast h

#print axioms sum_abs_le_of_score_bounds_on
#print axioms sum_abs_le_of_score_bounds
#print axioms row_powerset_abs_lower_bound
#print axioms card_le_of_sum_abs
#print axioms offRows_card_le_of_sum_abs
#print axioms offRows_card_le_of_sum_abs_nat
#print axioms card_le_of_score_bounds
#print axioms offRows_card_le_of_score_bounds
#print axioms offRows_card_le_of_score_bounds_nat

end Arithmetic.OffRows
