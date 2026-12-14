import Mathlib.Analysis.Fourier.ZMod

/-!
Counterexample showing a quadratic encoding modulo `N` fails sparsity:
for `x i = N * i^2 + i`, pairs `(j, N - j)` with `1 ≤ j ≤ N / 2` all satisfy
`(x j + x (N - j)) % N = 0` yet produce strictly decreasing, hence distinct,
sums `x j + x (N - j)`.
-/
namespace BentExample
open Finset

variable {N : ℕ}

def x (i : Fin N) := N * i.val^2 + i.val

theorem bounds (hn : 2 ≤ N) (i : Fin N) :
    x i < N^3 ∧ x i % N = i.val ∧ x i / N = i.val^2 := by
  have hN : 0 < N := by omega
  have hi : i.val < N := i.isLt
  refine ⟨?_, ?_, ?_⟩
  · have hsq : i.val^2 + 1 ≤ N^2 := by
      have : i.val^2 < N^2 := Nat.pow_lt_pow_left hi (by omega)
      omega
    calc
      x i = N * i.val^2 + i.val := rfl
      _ < N * i.val^2 + N := Nat.add_lt_add_left hi _
      _ = N * (i.val^2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ N * N^2 := Nat.mul_le_mul_left N hsq
      _ = N^3 := by rw [← pow_succ']
  · simp [x, Nat.mod_eq_of_lt hi]
  · simp [x, Nat.mul_add_div hN, Nat.div_eq_of_lt hi]

theorem sparse_fails (hn : 2 ≤ N) :
    N / 2 ≤ #(((univ : Finset (Fin N × Fin N)).filter (fun a => (x a.1 + x a.2) % N = 0)).image
      (fun a => x a.1 + x a.2)) := by
  let f : ℕ → ℕ := fun j => N * (j^2 + (N - j)^2) + N
  have hsub : (Icc 1 (N / 2)).image f ⊆
      ((univ : Finset (Fin N × Fin N)).filter (fun a => (x a.1 + x a.2) % N = 0)).image
        (fun a => x a.1 + x a.2) := by
    intro y hy
    rcases mem_image.mp hy with ⟨j, hj, rfl⟩
    rw [mem_Icc] at hj
    have hjlt : j < N := by omega
    have hklt : N - j < N := by omega
    have hsum : x (⟨j, hjlt⟩ : Fin N) + x (⟨N - j, hklt⟩ : Fin N) = f j := by
      dsimp only [x, f]
      have hjk : j + (N - j) = N := by omega
      calc
        N * j^2 + j + (N * (N - j)^2 + (N - j))
            = (N * j^2 + N * (N - j)^2) + (j + (N - j)) := by omega
        _ = N * (j^2 + (N - j)^2) + N := by rw [← Nat.mul_add, hjk]
    refine mem_image.mpr ⟨(⟨j, hjlt⟩, ⟨N - j, hklt⟩), ?_, hsum⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hsum]
    simp [f]
  have hanti : StrictAntiOn f (Icc 1 (N / 2)) := by
    intro j₁ hj₁ j₂ hj₂ hlt
    rw [mem_coe, mem_Icc] at hj₁ hj₂
    set k₁ := N - j₁
    set k₂ := N - j₂
    have hdiff_eq : k₁ - k₂ = j₂ - j₁ := by omega
    have hsum_lt : j₂ + j₁ < k₁ + k₂ := by omega
    have hpos : 0 < j₂ - j₁ := by omega
    have hmul : (j₂ + j₁) * (j₂ - j₁) < (k₁ + k₂) * (k₁ - k₂) := by
      rw [hdiff_eq]
      exact Nat.mul_lt_mul_of_pos_right hsum_lt hpos
    have hsq_lt : j₂^2 - j₁^2 < k₁^2 - k₂^2 := by
      rwa [Nat.sq_sub_sq, Nat.sq_sub_sq]
    have hsq1 : j₁^2 ≤ j₂^2 := Nat.pow_le_pow_left hlt.le 2
    have hsq2 : k₂^2 ≤ k₁^2 := Nat.pow_le_pow_left (by omega) 2
    have hquad : j₂^2 + k₂^2 < j₁^2 + k₁^2 := by omega
    have hN : 0 < N := by omega
    dsimp only [f]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hquad hN) N
  calc
    N / 2 = #(Icc 1 (N / 2)) := by simp
    _ = #((Icc 1 (N / 2)).image f) := (card_image_of_injOn hanti.injOn).symm
    _ ≤ #(((univ : Finset (Fin N × Fin N)).filter (fun a => (x a.1 + x a.2) % N = 0)).image
          (fun a => x a.1 + x a.2)) := card_le_card hsub

end BentExample
