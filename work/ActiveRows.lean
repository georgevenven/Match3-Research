import PrimeBridge

/-!
A row can opt out of the next modulus selection without leaving the
input. Rows no longer needing an answer are still available as witnesses.
-/
noncomputable section
namespace ActiveRows
open Finset CountOracle TaggedOracle PrimeLoss CountGreedy
open scoped Classical
variable {N C L R : ℕ} {r : Rule N} {O : Oracle N} {P : Finset ℕ}

def active (S : Finset (Fin N)) (r : Rule N) : Rule N := fun i j k => i ∈ S ∧ r i j k
def mask (S : Finset (Fin N)) (O : Oracle N) : Oracle N :=
  fun x i => if i ∈ S then O x i else 0

theorem masked (ho : implements r C O) (S : Finset (Fin N)) :
    implements (active S r) C (mask S O) := by
  intro x hx
  funext i
  unfold mask
  rw [ho x hx]
  by_cases hi : i ∈ S
  · simp only [if_true,spec,qty,active,hi,true_and]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    by_cases h : r i j k ∧ CountOracle.add x i j k % C = 0
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
  · simp [hi,spec,qty,active]

theorem initial (S : Finset (Fin N)) (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :
    bad (active S r) x t 1 ≤ #S*N^2 := by
  have he : ∑ i : Fin N, (if i ∈ S then N^2 else 0) = #S*N^2 := by
    rw [← sum_filter]
    simp
  rw [← he]
  apply sum_le_sum; intro i _
  by_cases hi : i ∈ S
  · rw [if_pos hi,show N^2 = ∑ _ : Fin N, ∑ _ : Fin N, (1:ℕ) by simp [sq]]
    apply sum_le_sum; intro j _
    apply sum_le_sum; intro k _
    split <;> decide
  · simp [hi,qty,active]

def modulus (S : Finset (Fin N)) (O : Oracle N) (C : ℕ) (P : Finset ℕ)
    (x : Fin N → ℕ) (t s : ℕ) := CountGreedy.run (mask S O) C P x t s

theorem bound (S : Finset (Fin N)) (ho : implements r C O) (hP : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (s : ℕ) (hc : 90*R^s ≤ C) :
    let a := CountGreedy.run (mask S O) C P x t s
    0 < a ∧ a ≤ R^s ∧ #P^s * bad (active S r) x t a ≤ #S*N^2 * L^s := by
  induction s with
  | zero => simpa only [CountGreedy.run,pow_zero,one_mul,mul_one,le_refl,true_and] using
      And.intro (by decide : 0 < 1) (initial S r x t)
  | succ s ih =>
    have hc' := (Nat.mul_le_mul_left 90 (Nat.pow_le_pow_right hR (Nat.le_succ s))).trans hc
    let a := CountGreedy.run (mask S O) C P x t s
    obtain ⟨ha,ha',hi⟩ := ih hc'
    rw [pow_succ] at hc
    have hba := (Nat.mul_le_mul_left 90 (Nat.mul_le_mul_right R ha')).trans hc
    obtain ⟨hz,hz',hh⟩ := step (masked ho S) hP hp hr ha hba x hx t ht
    refine ⟨hz,hz'.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ha'),?_⟩
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans (by
      rw [← mul_assoc,pow_succ L s,← mul_assoc]; exact Nat.mul_le_mul_right _ hi)

end ActiveRows
