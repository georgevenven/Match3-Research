import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
Finite sparse factorizations over a field. Both degrees are charged locally.
Coefficients and the number of labels are unrestricted.
-/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical

variable {F X Y L S T : Type} [Field F]

def nz [Fintype L] (f : L → F) : ℕ := #{i | f i ≠ 0}

lemma nz_eq [Fintype L] (f : L → F) :
    nz f = ∑ i, if f i ≠ 0 then 1 else 0 := by
  exact Finset.card_filter _ _

lemma nz_mono [Fintype L] {f g : L → F} (h : ∀ i, f i ≠ 0 → g i ≠ 0) : nz f ≤ nz g := by
  apply Finset.card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩

lemma nz_scale [Fintype L] (a : F) (f : L → F) :
    nz (fun i => a * f i) ≤ nz f :=
  nz_mono fun i hi he => hi (by simp [he])

lemma nz_prod [Fintype L] [Fintype S] (f : L → F) (g : S → F) :
    nz (fun z : L × S => f z.1 * g z.2) = nz f * nz g := by
  simp only [nz_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : f i = 0 <;> by_cases k : g j = 0 <;> simp [h, k]

lemma nz_sum [Fintype L] (s : Finset S) (f : S → L → F) :
    nz (fun i => ∑ j ∈ s, f j i) ≤ ∑ j ∈ s, nz (f j) := by
  unfold nz
  refine le_trans ?_ (card_biUnion_le (s := s) (t := fun j => univ.filter (fun i => f j i ≠ 0)))
  apply card_le_card
  intro i hi
  obtain ⟨j, hj, h⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hi).2
  exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, h⟩⟩

lemma nz_swap [Fintype L] [Fintype X] (f : X → L → F) :
    ∑ i, nz (fun x => f x i) = ∑ x, nz (f x) := by
  simp only [nz_eq]
  exact sum_comm

lemma nz_total [Fintype L] [Fintype X] {f : X → L → F} {b : ℕ}
    (h : ∀ x, nz (f x) ≤ b) : ∑ i, nz (fun x => f x i) ≤ Fintype.card X * b := by
  rw [nz_swap]
  simpa using sum_le_sum (s := univ) (fun x _ => h x)

/-- A linear factorization in which each input and output is incident to
at most the given numbers of labels. -/
def Factors (M : X → Y → F) (a b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : X → I → F) (v : Y → I → F),
    (∀ x, nz (u x) ≤ a) ∧ (∀ y, nz (v y) ≤ b) ∧
    ∀ x y, M x y = ∑ i, u x i * v y i

namespace Factors
variable {M N : X → Y → F} {a b c d : ℕ}

theorem mono (h : Factors M a b) (hac : a ≤ c) (hbd : b ≤ d) : Factors M c d := by
  obtain ⟨I, fI, u, v, hu, hv, e⟩ := h
  exact ⟨I, fI, u, v, fun x => (hu x).trans hac, fun y => (hv y).trans hbd, e⟩

theorem zero : Factors (fun _ : X => fun _ : Y => (0 : F)) a b := by
  exact ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0,
    by simp [nz], by simp [nz], by simp⟩

theorem rankOne (f : X → F) (g : Y → F) : Factors (fun x y => f x * g y) 1 1 := by
  refine ⟨Unit, inferInstance, fun x _ => f x, fun y _ => g y,
    fun _ => (card_filter_le _ _).trans ?_, fun _ => (card_filter_le _ _).trans ?_, ?_⟩
  all_goals simp

theorem const (c : F) : Factors (fun _ : X => fun _ : Y => c) 1 1 := by
  simpa using rankOne (fun _ : X => c) (fun _ : Y => (1 : F))

theorem relabel (h : Factors M a b) (f : S → X) (g : T → Y) :
    Factors (fun s t => M (f s) (g t)) a b := by
  obtain ⟨I, fI, u, v, hu, hv, e⟩ := h
  exact ⟨I, fI, u ∘ f, v ∘ g, fun s => hu _, fun t => hv _, fun s t => e _ _⟩

theorem scale (h : Factors M a b) (f : X → F) (g : Y → F) :
    Factors (fun x y => f x * M x y * g y) a b := by
  obtain ⟨I, fI, u, v, hu, hv, e⟩ := h
  refine ⟨I, fI, fun x i => f x * u x i, fun y i => g y * v y i,
    fun x => (nz_scale _ _).trans (hu x), fun y => (nz_scale _ _).trans (hv y), ?_⟩
  intro x y
  dsimp only
  rw [e, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem add (h : Factors M a b) (k : Factors N c d) :
    Factors (fun x y => M x y + N x y) (a+c) (b+d) := by
  obtain ⟨I, fI, u, v, hu, hv, e⟩ := h
  obtain ⟨J, fJ, w, z, hw, hz, e'⟩ := k
  refine ⟨I ⊕ J, inferInstance, fun x => Sum.elim (u x) (w x),
    fun y => Sum.elim (v y) (z y), ?_, ?_, ?_⟩
  · intro x
    refine le_trans ?_ (Nat.add_le_add (hu x) (hw x))
    simp only [nz_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    apply Nat.add_le_add <;> apply sum_le_sum <;> intro j hj <;> split <;> simp_all
  · intro y
    refine le_trans ?_ (Nat.add_le_add (hv y) (hz y))
    simp only [nz_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    apply Nat.add_le_add <;> apply sum_le_sum <;> intro j hj <;> split <;> simp_all
  · intro x y
    dsimp only
    rw [e, e', Fintype.sum_sum_type]
    rfl

theorem sub (h : Factors M a b) (k : Factors N c d) :
    Factors (fun x y => M x y - N x y) (a+c) (b+d) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (fun _ => -1) (fun _ => 1))

theorem mul (h : Factors M a b) (k : Factors N c d) :
    Factors (fun x y => M x y * N x y) (a*c) (b*d) := by
  obtain ⟨I, fI, u, v, hu, hv, e⟩ := h
  obtain ⟨J, fJ, w, z, hw, hz, e'⟩ := k
  refine ⟨I × J, inferInstance, fun x i => u x i.1 * w x i.2,
    fun y i => v y i.1 * z y i.2, ?_, ?_, ?_⟩
  · intro x
    rw [nz_prod]
    exact Nat.mul_le_mul (hu x) (hw x)
  · intro y
    rw [nz_prod]
    exact Nat.mul_le_mul (hv y) (hz y)
  · intro x y
    dsimp only
    rw [e, e', Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sum (s : Finset S) (f : S → X → Y → F)
    (h : ∀ j ∈ s, Factors (f j) a b) :
    Factors (fun x y => ∑ j ∈ s, f j x y) (#s*a) (#s*b) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (F := F) (X := X) (Y := Y) (a := 0) (b := 0))
  | @insert i s hi ih =>
    simpa only [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm a, Nat.add_comm b]
      using (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod (s : Finset S) (f : S → X → Y → F)
    (h : ∀ j ∈ s, Factors (f j) a b) :
    Factors (fun x y => ∏ j ∈ s, f j x y) (a ^ #s) (b ^ #s) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) (Y := Y) (1 : F))
  | @insert i s hi ih =>
    simpa only [prod_insert hi, card_insert_of_notMem hi, pow_succ', Nat.succ_eq_add_one]
      using (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Taking different sparse linear combinations in each row only
charges the output-side degree. Columns can be selected arbitrarily. -/
theorem mixRows (h : Factors M a b) (p : S → Finset X) (w : S → X → F)
    (g : T → Y) {r : ℕ} (hp : ∀ s, #(p s) ≤ r) :
    Factors (fun s t => ∑ x ∈ p s, w s x * M x (g t)) (r*a) b := by
  obtain ⟨I, fI, u, v, hu, hv, e⟩ := h
  refine ⟨I, fI, fun s i => ∑ x ∈ p s, w s x * u x i, v ∘ g, ?_, fun _ => hv _, ?_⟩
  · intro s
    refine (nz_sum (p s) (fun x i => w s x * u x i)).trans ?_
    have hh := sum_le_sum (s := p s) (fun x _ => (nz_scale (w s x) (u x)).trans (hu x))
    simpa using hh.trans (show (∑ _x ∈ p s, a) ≤ r*a by simpa using Nat.mul_le_mul_right a (hp s))
  · intro s t
    simp only [e, Function.comp_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

end Factors
end MatchPrice
