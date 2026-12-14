import Incidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.Data.Fin.Tuple.Basic

/-!
Eliminating a low-rank weight from a tensor power of a zero-one relation.
The weight need only be nonzero on the support. The two alphabets can
differ. They have a universal row and a universal column.
-/
noncomputable section
namespace MatchPrice
open Finset Module
open scoped Classical

variable {F X Y V : Type} [Field F] [AddCommGroup V] [Module F V]


/-- A vector in the span of a fiber is a combination of at most its
dimension many labels, with the labels still inside the fiber. -/
lemma fiber_combo {I : Type} [Fintype I] (u : X → V) (g : I → X)
    {r : ℕ} {w : V} (hr : finrank F (Submodule.span F (Set.range (u ∘ g))) ≤ r)
    (hw : w ∈ Submodule.span F (Set.range (u ∘ g))) :
    ∃ (p : Finset X) (c : X → F), #p ≤ r ∧ (∀ x ∈ p, ∃ i, g i = x) ∧
      ∑ x ∈ p, c x • u x = w := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F (u ∘ g)
  let _ := Fintype.ofInjective a ha
  let p := Finset.univ.image (g ∘ a)
  have hcard : #p ≤ r := by
    apply (Finset.card_image_le).trans
    rw [Finset.card_univ, ← finrank_span_eq_card hli, hsp]
    exact hr
  have hw' : w ∈ Submodule.span F (u '' (p : Set X)) := by
    rw [← hsp] at hw
    refine Submodule.span_mono ?_ hw
    rintro _ ⟨i, rfl⟩
    exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
  obtain ⟨c, h⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hw'
  refine ⟨p, c, hcard, ?_, h⟩
  intro x hx
  obtain ⟨i, _, e⟩ := Finset.mem_image.mp hx
  exact ⟨a i, e⟩

def bit (F : Type) [Field F] (p : Prop) : F := if p then 1 else 0

lemma bit_true (p : Prop) (hp : p) : bit F p = 1 := by simp [bit, hp]

lemma bit_iff (p q : Prop) (hpq : p ↔ q) : bit F p = bit F q := by rw [propext hpq]

def compatible (E : X → Y → Prop) {r : ℕ} (x : Fin r → X) (y : Fin r → Y) :=
  ∀ i, E (x i) (y i)

def push {r : ℕ} (x : X) (xs : Fin r → X) : Fin (r+1) → X :=
  Fin.cons (α := fun _ => X) x xs

lemma compatible_push (E : X → Y → Prop) {r : ℕ} (x : X) (y : Y)
    (xs : Fin r → X) (ys : Fin r → Y) :
    compatible E (push x xs) (push y ys) ↔ E x y ∧ compatible E xs ys := by
  simp [compatible, Fin.forall_fin_succ, push]

/-- Reverse normalization. A partial rank at most r on the allowed pairs
of r independent blocks suffices. Each recovered row uses at most r
original rows. Only a relabeling and a scaling are needed on the other side. -/
theorem erase_weight [FiniteDimensional F V] [Fintype X] (E : X → Y → Prop)
    (x₀ : X) (y₀ : Y) (h₀ : ∀ y, E x₀ y) (h₁ : ∀ x, E x y₀)
    {r a b : ℕ} (u : (Fin r → X) → V) (v : (Fin r → Y) → V →ₗ[F] F)
    (hr : finrank F (Submodule.span F (Set.range u)) ≤ r)
    (hne : ∀ x y, compatible E x y → v y (u x) ≠ 0)
    (h : Factors (fun x y => bit F (compatible E x y) * v y (u x)) a b) :
    Factors (fun x y => bit F (E x y)) (r*a) b := by
  induction r with
  | zero =>
    have hz := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    let x : Fin 0 → X := fun _ => x₀
    have hx : u x ∈ Submodule.span F (Set.range u) := Submodule.subset_span ⟨x, rfl⟩
    rw [hz, Submodule.mem_bot] at hx
    exact (hne x (fun _ => y₀) (fun _ => h₁ _) (by rw [hx, map_zero])).elim
  | succ n ih =>
    let A := Submodule.span F (Set.range u)
    let L := fun x => Submodule.span F (Set.range (u ∘ (push (r := n) x)))
    have sub (x : X) : L x ≤ A :=
      Submodule.span_mono (by rintro _ ⟨xs, rfl⟩; exact ⟨push x xs, rfl⟩)
    by_cases full : ∀ x, L x = A
    · let base : Fin (n+1) → X := fun _ => x₀
      let col : Y → Fin (n+1) → Y := fun y => push y (fun _ => y₀)
      have hbase : u base ∈ A := Submodule.subset_span ⟨_, rfl⟩
      have hcomb (x : X) := fiber_combo (F := F) u (push (r := n) x)
        (show finrank F (L x) ≤ n+1 by rw [full x]; exact hr)
        (show u base ∈ L x by rw [full x]; exact hbase)
      choose p c hp hg hc using hcomb
      have hsum := (h.mixRows p c col hp).scale (fun _ => 1) (fun y => (v (col y) (u base))⁻¹)
      have hdet (y : Y) : v (col y) (u base) ≠ 0 := hne _ _ (fun _ => h₀ _)
      have e (x : X) (y : Y) :
          (∑ z ∈ p x, c x z * (bit F (compatible E z (col y)) * v (col y) (u z))) =
            bit F (E x y) * v (col y) (u base) := by
        conv_rhs => rw [← hc x, map_sum, Finset.mul_sum]
        apply sum_congr rfl
        intro z hz
        obtain ⟨xs, rfl⟩ := hg x z hz
        have ee : compatible E (push x xs) (col y) ↔ E x y := by
          rw [show col y = push y (fun _ => y₀) from rfl, compatible_push]
          exact and_iff_left (fun i => h₁ _)
        rw [bit_iff _ _ ee, map_smul, smul_eq_mul]
        ring
      simpa only [one_mul, e, mul_assoc, mul_inv_cancel₀ (hdet _), mul_one] using hsum
    · obtain ⟨x, hx⟩ := not_forall.mp full
      have hl : L x < A := lt_of_le_of_ne (sub x) hx
      have hr' : finrank F (L x) ≤ n :=
        Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hl).trans_le hr)
      let u' := u ∘ push (r := n) x
      let v' := v ∘ push (r := n) y₀
      have hn' : ∀ xs ys, compatible E xs ys → v' ys (u' xs) ≠ 0 :=
        fun xs ys he => hne _ _ ((compatible_push E x y₀ xs ys).mpr ⟨h₁ x, he⟩)
      have he (xs : Fin n → X) (ys : Fin n → Y) :
          compatible E (push x xs) (push y₀ ys) ↔ compatible E xs ys := by
        rw [compatible_push, and_iff_right (h₁ x)]
      have hw' : Factors (fun xs ys => bit F (compatible E xs ys) * v' ys (u' xs)) a b := by
        simpa only [he, u', v', Function.comp_apply] using h.relabel (push (r := n) x) (push (r := n) y₀)
      exact (ih u' v' hr' hn' hw').mono (Nat.mul_le_mul_right _ (Nat.le_succ _)) le_rfl

/-- Forward normalization. The multiplier may have exponentially many
different values, including arbitrary zeros away from its required support. -/
theorem clear_divisor {A R : X → Y → F} {a b r : ℕ} (h : Factors A a b)
    (u : Fin r → X → F) (v : Fin r → Y → F)
    (hr : ∀ x y, R x y = (∑ i, u i x * v i y) * A x y) :
    Factors R (r*a) (r*b) := by
  have ha := Factors.sum univ (fun i x y => u i x * A x y * v i y)
    (fun i _ => h.scale (u i) (v i))
  have he : R = fun x y => ∑ i, u i x * A x y * v i y := by
    funext x y
    rw [hr, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  simpa using ha

end MatchPrice
