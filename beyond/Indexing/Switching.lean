import SwapLine
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Two samples with a shared count

Finite inequalities for Case II of the last section of `switches.md`.
The inputs are the surviving orientations `X` and reserved assignments `Y`
after conditioning. All sums count assignments, with no probability measure
or division needed. Bounds for a single cut and a single count are parameters.
-/

namespace Switching

open Finset

variable {X Y : Type*}

/-- A uniform bound on twice the divisor count up to the height of a
signed-box certificate. -/
def Covers (U B : ℝ) (D : ℕ) : Prop :=
  2 ≤ D ∧ ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ 64 * U ^ 3 * B ^ 3 →
    2 * n.divisors.card ≤ D

/-- The count may start at zero, and the constant denominator can be
arbitrarily small. Separate zero before applying signed-box rigidity. -/
theorem count_support {U B a z c η : ℝ} {D : ℕ}
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hz : 0 ≤ z) (hη : 0 ≤ η)
    (hs : 24 * U * B * η < 1) (hD : Covers U B D)
    (H : Finset (ℤ × ℤ))
    (hj : ∀ p ∈ H, |(p.1 : ℝ)| ≤ U)
    (hl : ∀ p ∈ H, 0 ≤ p.2 ∧ (p.2 : ℝ) ≤ B)
    (hc : ∀ p ∈ H, 1 / 2 ≤ |c - (p.1 : ℝ)|)
    (hf : ∀ p ∈ H, |SwapLine.evalQ a (-z) c p.1 p.2| ≤ η) :
    (H.image Prod.snd).card ≤ D + 1 := by
  let G := H.filter fun p => 0 < p.2
  have sub : G ⊆ H := filter_subset _ _
  have hpos : ∀ p ∈ G, 1 ≤ (p.2 : ℝ) := by
    intro p hp
    have h : (1 : ℤ) ≤ p.2 := (mem_filter.mp hp).2
    exact_mod_cast h
  have hG : G.card ≤ D := by
    have h := SwapLine.integer_line_hit_bound_signed
      (a₀ := a) (a₁ := -z) (c₀ := c) hU hB hη G
      (fun p hp => hj p (sub hp))
      (fun p hp => by rw [abs_of_nonneg (by linarith [hpos p hp] : 0 ≤ (p.2 : ℝ))]
                      exact (hl p (sub hp)).2)
      (fun p hp => hc p (sub hp))
      (fun p hp => by
        rw [abs_of_nonpos (by linarith [hpos p hp] : -z - (p.2 : ℝ) ≤ 0)]
        linarith [hpos p hp])
      (fun p hp => hf p (sub hp)) hs
    rcases h.2.2.2 with small | ⟨x, y, w, v, _, hn, hh, _, _, _, _, _, ht⟩
    · exact small.trans hD.1
    · exact ht.trans (hD.2 _ (by simpa using hn) hh)
  have hsub : H.image Prod.snd ⊆ insert 0 (G.image Prod.snd) := by
    intro l hl'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hl'
    rcases (hl p hp).1.eq_or_lt with eq | lt
    · exact mem_insert.mpr (Or.inl eq.symm)
    · exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨hp, lt⟩ : p ∈ G)))
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans hG) 1))

/-- A shared, unrestricted numerator term cancels between the two hits. -/
theorem subtract_hits {a b e z η : ℝ} {k k' l : ℤ}
    (h : |a + e - k * (z + l)| ≤ η)
    (h' : |b + e - k' * (z + l)| ≤ η) :
    |SwapLine.evalQ (a-b) (-z) 0 (k-k' : ℤ) l| ≤ 2 * η := by
  have he : SwapLine.evalQ (a-b) (-z) 0 (k-k' : ℤ) l =
      (a + e - k * (z + l)) - (b + e - k' * (z + l)) := by
    unfold SwapLine.evalQ
    push_cast
    ring
  rw [he, two_mul]
  exact (abs_sub _ _).trans (add_le_add h h')

/-- For fixed, independently sampled orientations, count the common
reserved assignments producing two distinct cuts. -/
theorem different_cuts {U B a b z η : ℝ} {D L : ℕ}
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hz : 0 ≤ z) (hη : 0 ≤ η)
    (hs : 24 * U * B * (2 * η) < 1) (hD : Covers U B D)
    (T : Finset Y) (l k k' : Y → ℤ) (e : Y → ℝ)
    (hm : ∀ i, (T.filter fun y => l y = i).card ≤ L)
    (hl : ∀ y ∈ T, 0 ≤ l y ∧ (l y : ℝ) ≤ B)
    (hk : ∀ y ∈ T, k y ≠ k' y ∧ |((k y - k' y : ℤ) : ℝ)| ≤ U)
    (ha : ∀ y ∈ T, |a + e y - k y * (z + l y)| ≤ η)
    (hb : ∀ y ∈ T, |b + e y - k' y * (z + l y)| ≤ η) :
    T.card ≤ (D + 1) * L := by
  let f := fun y => (k y - k' y, l y)
  have g : ((T.image f).image Prod.snd).card ≤ D + 1 := by
    refine count_support (a := a-b) (c := 0) hU hB hz (by positivity) hs hD _ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      exact (hk y hy).2
    · intro p hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      exact hl y hy
    · intro p hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      have h : (1 : ℤ) ≤ |k y - k' y| :=
        Int.one_le_abs (sub_ne_zero.mpr (hk y hy).1)
      have h' : (1 : ℝ) ≤ |((k y - k' y : ℤ) : ℝ)| := by exact_mod_cast h
      simp only [f, zero_sub, abs_neg]
      linarith
    · intro p hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      exact subtract_hits (ha y hy) (hb y hy)
  have h' : (T.image l).card ≤ D + 1 := by
    rw [image_image] at g
    exact g
  calc
    T.card = ∑ i ∈ T.image l, (T.filter fun y => l y = i).card :=
      card_eq_sum_card_image l T
    _ ≤ ∑ _i ∈ T.image l, L := sum_le_sum fun i _ => hm i
    _ ≤ (D+1)*L := by simpa using Nat.mul_le_mul_right L h'


/-- Equal cut pairs can be counted at fixed `y`. Distinct cut pairs can
instead be counted at fixed `x,x'`. No independence is needed between
`k x y` and the hit indicator. -/
theorem two_draw (S : Finset X) (T : Finset Y) (hit : X → Y → Bool)
    (k : X → Y → ℤ) (L D : ℕ)
    (one : ∀ y ∈ T, ∀ i : ℤ, (S.filter fun x => hit x y ∧ k x y = i).card ≤ L)
    (diff : ∀ x ∈ S, ∀ b ∈ S,
      (T.filter fun y => hit x y ∧ hit b y ∧ k x y ≠ k b y).card ≤ D) :
    (∑ y ∈ T, (S.filter fun x => hit x y).card) ^ 2 ≤
      T.card * ((∑ y ∈ T, (S.filter fun x => hit x y).card) * L + S.card ^ 2 * D) := by
  let v (x : X) (y : Y) : ℕ := if hit x y then 1 else 0
  let A (y : Y) := (S.filter fun x => hit x y).card
  let F (y : Y) (x b : X) : ℕ :=
    if hit x y ∧ hit b y ∧ k x y ≠ k b y then 1 else 0
  have av (y : Y) : A y = ∑ x ∈ S, v x y := by simp [A, v]
  have row (y : Y) (hy : y ∈ T) :
      A y ^ 2 ≤ A y * L + ∑ x ∈ S, ∑ b ∈ S, F y x b := by
    rw [av, sq, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    calc
      _ = ∑ b ∈ S, (v x y * (if hit b y ∧ k b y = k x y then 1 else 0) + F y x b) := by
        refine sum_congr rfl fun b _ => ?_
        by_cases he : k x y = k b y
        · cases hx : hit x y <;> cases hb : hit b y <;> simp [v, F, hx, hb, he]
        · have hn : k b y ≠ k x y := Ne.symm he
          cases hx : hit x y <;> cases hb : hit b y <;> simp [v, F, hx, hb, he, hn]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
        simpa using one y hy (k x y)
  have others : (∑ y ∈ T, ∑ x ∈ S, ∑ b ∈ S, F y x b) ≤ S.card ^ 2 * D := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ S, ∑ _b ∈ S, D := by
        refine sum_le_sum fun x hx => ?_
        rw [sum_comm]
        refine sum_le_sum fun b hb => ?_
        simpa [F] using diff x hx b hb
      _ = S.card ^ 2 * D := by simp [sq, mul_assoc]
  have cs : (∑ y ∈ T, A y) ^ 2 ≤ T.card * ∑ y ∈ T, A y ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => 1 : Y → ℕ) A
  refine cs.trans (Nat.mul_le_mul_left _ ((sum_le_sum row).trans ?_))
  rw [sum_add_distrib, ← sum_mul]
  exact Nat.add_le_add_left others _

/-- Finite version of the resampling estimate. The shared contribution `e`
may depend arbitrarily on the reserved bits, even at the same count `l`.
Divide both sides by `(#S * #T)^2` to obtain the probability inequality. -/
theorem shared_count (S : Finset X) (T : Finset Y)
    (hit : X → Y → Bool) (k : X → Y → ℤ) (a : X → ℝ) (e : Y → ℝ)
    (l : Y → ℤ) {z U B η : ℝ} {D L K : ℕ}
    (hU : 1 ≤ U) (hB : 1 ≤ B) (hz : 0 ≤ z) (hη : 0 ≤ η)
    (hs : 24 * U * B * (2 * η) < 1) (hD : Covers U B D)
    (one : ∀ y ∈ T, ∀ i : ℤ, (S.filter fun x => hit x y ∧ k x y = i).card ≤ L)
    (hm : ∀ i, (T.filter fun y => l y = i).card ≤ K)
    (hl : ∀ y ∈ T, 0 ≤ l y ∧ (l y : ℝ) ≤ B)
    (hk : ∀ x ∈ S, ∀ y ∈ T, hit x y → 0 ≤ (k x y : ℝ) ∧ (k x y : ℝ) ≤ U)
    (ha : ∀ x ∈ S, ∀ y ∈ T, hit x y → |a x + e y - k x y * (z + l y)| ≤ η) :
    (∑ y ∈ T, (S.filter fun x => hit x y).card) ^ 2 ≤
      T.card * ((∑ y ∈ T, (S.filter fun x => hit x y).card) * L +
        S.card ^ 2 * ((D + 1) * K)) := by
  refine two_draw S T hit k L _ one ?_
  intro x hx b hb
  refine different_cuts (a := a x) (b := a b) hU hB hz hη hs hD _ l (k x) (k b) e ?_ ?_ ?_ ?_ ?_
  · intro i
    exact le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hm i)
  · intro y hy
    exact hl y (mem_filter.mp hy).1
  · intro y hy
    obtain ⟨ht, hx', hb', hn⟩ := mem_filter.mp hy
    refine ⟨hn, ?_⟩
    rw [Int.cast_sub]
    have h₁ := hk x hx y ht hx'
    have h₂ := hk b hb y ht hb'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro y hy
    exact ha x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
  · intro y hy
    exact ha b hb y (mem_filter.mp hy).1 (mem_filter.mp hy).2.2.1

end Switching

#print axioms Switching.count_support
#print axioms Switching.subtract_hits
#print axioms Switching.different_cuts
#print axioms Switching.two_draw
#print axioms Switching.shared_count
