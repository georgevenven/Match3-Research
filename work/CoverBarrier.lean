import Mathlib.Analysis.Fourier.ZMod

/-!
Lower bound for explicit exhaustive witness-cover schedules over `ZMod n`,
together with a scaling-lift congruence equivalence.

Note: this barrier applies only to explicit exhaustive witness-cover schedules
(where `n` bounded-size candidate sets must jointly contain every zero-sum
triple), not to general architectures or algorithms that do not maintain an
explicit covering schedule.
-/

namespace CoverBarrier

open Finset

theorem cover {n b : ℕ} [NeZero n] (S : Fin n → Finset (ZMod n))
    (hsize : ∀ i, (S i).card ≤ b)
    (hall : ∀ a c : ZMod n, ∃ i, a ∈ S i ∧ c ∈ S i ∧ -a - c ∈ S i) :
    n ≤ b ^ 2 := by
  have hsub : (univ : Finset (ZMod n × ZMod n)) ⊆ univ.biUnion fun i => S i ×ˢ S i := by
    intro p _
    obtain ⟨i, ha, hc, _⟩ := hall p.1 p.2
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_product.mpr ⟨ha, hc⟩⟩
  have hcard : n * n ≤ n * b ^ 2 := calc
    n * n = (univ : Finset (ZMod n × ZMod n)).card := by
      simp [ZMod.card]
    _ ≤ (univ.biUnion fun i => S i ×ˢ S i).card := card_le_card hsub
    _ ≤ ∑ i : Fin n, (S i ×ˢ S i).card := card_biUnion_le
    _ = ∑ i : Fin n, (S i).card * (S i).card := by
      simp [card_product]
    _ ≤ ∑ _i : Fin n, b ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      simpa [sq] using Nat.mul_le_mul (hsize i) (hsize i)
    _ = n * b ^ 2 := by simp
  exact Nat.le_of_mul_le_mul_left hcard (NeZero.pos n)

theorem lift {n t : ℕ} (ht : 0 < t) (a b c : ℕ) :
    (t * a + t * b + t * c) % (n * t) = 0 ↔ (a + b + c) % n = 0 := by
  have h1 : t * a + t * b + t * c = t * (a + b + c) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
  have h2 : n * t = t * n := Nat.mul_comm n t
  rw [h1, h2, Nat.mul_mod_mul_left, Nat.mul_eq_zero]
  simp [ht.ne']

end CoverBarrier
