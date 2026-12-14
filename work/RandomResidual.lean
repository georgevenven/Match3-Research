import PrimeTrial

noncomputable section
namespace RandomResidual
open Finset CountOracle PrimeTrial
open scoped Classical
variable {N C L t : ℕ} {r : Rule N} {O : Oracle N} {P Q : Finset ℕ}

theorem bound (ho : implements r C O) (hp : ∀ b ∈ P, Nat.Prime b) (hc : ∀ b ∈ P, 90*b ≤ C)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) (i : Fin N) :
    #(P.filter (fun b => report Q O C b t x i = none)) * #Q ≤ N^2 * L^2 := by
  let F := P.filter (fun b => report Q O C b t x i = none)
  have hterm : ∀ b ∈ F, #Q ≤ PrimeLoss.extra (ActiveRows.active {i} r) x t 1 b * L := by
    intro b hb
    obtain ⟨hbP, hnone⟩ := mem_filter.mp hb
    have hres := PrimeTrial.residual ho (hp b hbP).pos (hc b hbP) hq hQ x hx ht {i}
    have hun : #(unresolved ({i} : Finset (Fin N)) (report Q O C b t x)) = 1 := by
      simp [unresolved, filter_singleton, hnone]
    rw [hun, one_mul] at hres
    have hweak := PrimeLoss.weak (ActiveRows.active {i} r) x t 1 b
    rw [one_mul] at hweak
    exact hres.trans (Nat.mul_le_mul_right L hweak)
  have hsum : #F * #Q ≤ (∑ b ∈ F, PrimeLoss.extra (ActiveRows.active {i} r) x t 1 b) * L := by
    calc #F * #Q = ∑ _b ∈ F, #Q := by simp
      _ ≤ ∑ b ∈ F, PrimeLoss.extra (ActiveRows.active {i} r) x t 1 b * L := sum_le_sum hterm
      _ = (∑ b ∈ F, PrimeLoss.extra (ActiveRows.active {i} r) x t 1 b) * L := by rw [sum_mul]
  have hshrink := PrimeLoss.shrink (ActiveRows.active {i} r) x t 1 F
    (fun b hb => hp b (mem_filter.mp hb).1) hx ht
  have hinit : PrimeLoss.bad (ActiveRows.active {i} r) x t 1 ≤ N^2 := by
    simpa using ActiveRows.initial {i} r x t
  calc #F * #Q
      ≤ (∑ b ∈ F, PrimeLoss.extra (ActiveRows.active {i} r) x t 1 b) * L := hsum
    _ ≤ (PrimeLoss.bad (ActiveRows.active {i} r) x t 1 * L) * L := Nat.mul_le_mul_right L hshrink
    _ ≤ (N^2 * L) * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_right L hinit)
    _ = N^2 * L^2 := by rw [mul_assoc, ← sq]

end RandomResidual
