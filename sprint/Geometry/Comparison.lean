import Fiber
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Exact sparse factorizations for rounded normalized reads

The cut argument only uses order on the attained values. No lower bound
on the distance between two real partial sums is assumed.
-/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical
variable {F X Y : Type} [Field F]

lemma bit_zero (p : Prop) (hp : ¬p) : bit F p = 0 := by simp [bit, hp]
lemma bit_and (p q : Prop) : bit F (p ∧ q) = bit F p * bit F q := by
  by_cases h : p <;> simp [h, bit]

/-- One label per endpoint, with arbitrary eligibility predicates. -/
theorem Factors.block {I : Type} [Fintype I] (f : X → I) (g : Y → I)
    (P : X → Prop) (Q : Y → Prop) :
    Factors (fun x y => bit F (f x = g y ∧ P x ∧ Q y)) 1 1 := by
  let u (x : X) (i : I) := bit F (i = f x ∧ P x)
  let v (y : Y) (i : I) := bit F (i = g y ∧ Q y)
  refine ⟨I, inferInstance, u, v, ?_, ?_, ?_⟩
  · intro x
    apply le_trans (b := #{f x})
    · apply card_le_card
      intro i hi
      have h := (mem_filter.mp hi).2
      by_contra e
      exact h (by simp [u, bit, show i ≠ f x by simpa using e])
    · simp
  · intro y
    apply le_trans (b := #{g y})
    · apply card_le_card
      intro i hi
      have h := (mem_filter.mp hi).2
      by_contra e
      exact h (by simp [v, bit, show i ≠ g y by simpa using e])
    · simp
  · intro x y
    rw [sum_eq_single (f x)]
    · by_cases h : f x = g y <;> by_cases k : P x <;> simp [u, v, bit, h, k]
    · intro i _ hi
      simp [u, bit, hi]
    · simp

/-- An ordered comparison is the disjoint union of its first differing bits. -/
theorem Factors.less {k : ℕ} (f : X → ℕ) (g : Y → ℕ)
    (hf : ∀ x, f x < 2^k) (hg : ∀ y, g y < 2^k) :
    Factors (fun x y => bit F (f x < g y)) k k := by
  induction k generalizing f g with
  | zero =>
    have hn (x : X) (y : Y) : ¬ f x < g y := by have h := hg y; simp at h; omega
    simpa only [bit_zero _ (hn _ _)] using (Factors.zero (F := F) (X := X) (Y := Y) (a := 0) (b := 0))
  | succ k ih =>
    let f' (x : X) : Fin (2^k) := ⟨f x / 2, by have h := hf x; rw [pow_succ] at h; omega⟩
    let g' (y : Y) : Fin (2^k) := ⟨g y / 2, by have h := hg y; rw [pow_succ] at h; omega⟩
    have ha := ih (fun x => (f' x).val) (fun y => (g' y).val)
      (fun x => (f' x).isLt) (fun y => (g' y).isLt)
    have hb := Factors.block (F := F) f' g' (fun x => f x % 2 = 0) (fun y => g y % 2 = 1)
    have he (x : X) (y : Y) :
        bit F ((f' x).val < (g' y).val) +
        bit F (f' x = g' y ∧ f x % 2 = 0 ∧ g y % 2 = 1) = bit F (f x < g y) := by
      simp only [Fin.ext_iff, f', g', bit]
      split_ifs <;> first | omega | simp
    simpa only [he] using ha.add hb

/-- Nested neighborhoods suffice. This avoids committing to a convention
for ties at either end of a cell. -/
theorem Factors.nested [Fintype X] {n : ℕ} (hX : Fintype.card X ≤ 2^n)
    (E : X → Y → Prop)
    (h : ∀ x x' y y', E x y → E x' y' → E x y' ∨ E x' y) :
    Factors (fun x y => bit F (E x y)) (n+1) (n+1) := by
  let A (x : X) := univ.filter fun i => ∀ j, E i j → E x j
  let B (y : Y) := univ.filter fun i => ¬ E i y
  have iff' (x : X) (y : Y) : E x y ↔ #(B y) < #(A x) := by
    constructor
    · intro hxy
      refine card_lt_card ⟨?_, ?_⟩
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, fun j hj =>
          (h x i y j hxy hj).resolve_right (mem_filter.mp hi).2⟩
      · intro hs
        exact (mem_filter.mp (hs (show x ∈ A x from mem_filter.mpr ⟨mem_univ _, fun _ => id⟩))).2 hxy
    · intro he
      by_contra hn
      exact (not_le.mpr he) (card_le_card (fun i hi =>
        mem_filter.mpr ⟨mem_univ _, fun e => hn ((mem_filter.mp hi).2 _ e)⟩))
  have enough (s : Finset X) : #s < 2^(n+1) := by
    have hl := (card_le_univ s).trans hX
    rw [pow_succ]
    have hp : (0:ℕ) < 2^n := by positivity
    omega
  have hh := Factors.less (F := F) (k := n+1) (fun y => #(B y)) (fun x => #(A x))
    (fun y => enough _) (fun x => enough _)
  obtain ⟨I,fI,u,v,hu,hv,e⟩ := hh
  exact ⟨I, fI, v, u, hv, hu, fun x y => (bit_iff _ _ (iff' x y)).trans
    ((e y x).trans (sum_congr rfl fun _ _ => mul_comm _ _))⟩

/-- A real attention coordinate at a fixed possible receiver.
Unattained entries may be filled in using the same receiver. -/
structure Read (X Y : Type) where
  A : X → ℝ
  B : Y → ℝ
  C : X → ℝ
  D : Y → ℝ
  pos : ∀ x y, 0 < C x + D y

namespace Read
def val (R : Read X Y) (x : X) (y : Y) := (R.A x + R.B y) / (R.C x + R.D y)

theorem no_checkerboard (R : Read X Y) (P : ℝ → Prop) (hP : Monotone P)
    (x x' : X) (y y' : Y) (h : P (R.val x y)) (h' : P (R.val x' y')) :
    P (R.val x y') ∨ P (R.val x' y) := by
  let t := min (R.val x y) (R.val x' y')
  have ht : P t := by rcases min_choice (R.val x y) (R.val x' y') with e|e <;> unfold t <;> rw [e] <;> assumption
  by_contra! hb
  have h₁ := (le_div_iff₀ (R.pos x y)).mp (show t ≤ R.val x y from min_le_left _ _)
  have h₂ := (le_div_iff₀ (R.pos x' y')).mp (show t ≤ R.val x' y' from min_le_right _ _)
  have h₃ := (div_lt_iff₀ (R.pos x y')).mp
    (show R.val x y' < t from lt_of_not_ge fun e => hb.1 (hP e ht))
  have h₄ := (div_lt_iff₀ (R.pos x' y)).mp
    (show R.val x' y < t from lt_of_not_ge fun e => hb.2 (hP e ht))
  linarith only [h₁,h₂,h₃,h₄]

theorem cell [Fintype X] {n : ℕ} (hX : Fintype.card X ≤ 2^n)
    (R : Read X Y) {L : Type} [LinearOrder L] (q : ℝ → L) (hq : Monotone q) (t : L) :
    Factors (fun x y => bit F (q (R.val x y) = t)) (2*(n+1)) (2*(n+1)) := by
  have ha := Factors.nested (F := F) hX (fun x y => t ≤ q (R.val x y))
    (R.no_checkerboard (fun z => t ≤ q z) (fun _ _ e h => h.trans (hq e)))
  have hb := Factors.nested (F := F) hX (fun x y => t < q (R.val x y))
    (R.no_checkerboard (fun z => t < q z) (fun _ _ e h => h.trans_le (hq e)))
  have he (s : L) : bit F (t ≤ s) - bit F (t < s) = bit F (s = t) := by
    rcases lt_trichotomy s t with l|l|l
    · simp [bit, l.not_ge, l.not_gt, l.ne]
    · simp [l, bit]
    · simp [bit, l, l.le, l.ne']
  simpa only [he, two_mul] using ha.sub hb

end Read
end MatchPrice
