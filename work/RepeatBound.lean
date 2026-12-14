import Mathlib.Analysis.Fourier.ZMod

noncomputable section
namespace RepeatBound
open Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω]

def fail {N : ℕ} (bad : Fin N → Finset Ω) (r : ℕ) : Finset (Fin r → Ω) :=
  univ.filter (fun u => ∃ i, ∀ j, u j ∈ bad i)

theorem bound {N B D : ℕ} (bad : Fin N → Finset Ω) (r : ℕ)
    (h : ∀ i, #(bad i) * B ≤ D * Fintype.card Ω) :
    #(fail bad r) * B ^ r ≤ N * D ^ r * (Fintype.card Ω) ^ r := by
  have hfail : fail bad r = univ.biUnion (fun i : Fin N => Fintype.piFinset (fun _ : Fin r => bad i)) := by
    ext u
    simp [fail, Fintype.mem_piFinset]
  have hcard : #(fail bad r) ≤ ∑ i : Fin N, #(bad i) ^ r := by
    rw [hfail]
    refine (card_biUnion_le).trans ?_
    simp
  calc
    #(fail bad r) * B ^ r
        ≤ (∑ i : Fin N, #(bad i) ^ r) * B ^ r := Nat.mul_le_mul_right _ hcard
    _ = ∑ i : Fin N, (#(bad i) * B) ^ r := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_pow]
    _ ≤ ∑ _ : Fin N, (D * Fintype.card Ω) ^ r :=
        sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) r
    _ = N * D ^ r * (Fintype.card Ω) ^ r := by
        simp [mul_pow, mul_assoc]

theorem probability [Nonempty Ω] {N B D : ℕ} (bad : Fin N → Finset Ω) (r : ℕ)
    (hB : 0 < B) (h : ∀ i, #(bad i) * B ≤ D * Fintype.card Ω) :
    (#(fail bad r) : ℝ) / (Fintype.card Ω : ℝ) ^ r ≤ (N : ℝ) * ((D : ℝ) / B) ^ r := by
  have hnat : (#(fail bad r) * B ^ r : ℕ) ≤ N * D ^ r * (Fintype.card Ω) ^ r := bound bad r h
  have hreal : (#(fail bad r) : ℝ) * (B : ℝ) ^ r ≤
      (N : ℝ) * (D : ℝ) ^ r * (Fintype.card Ω : ℝ) ^ r := by
    exact_mod_cast hnat
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ r := by
    exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) r
  have hBpos : (0 : ℝ) < (B : ℝ) ^ r := by
    exact pow_pos (Nat.cast_pos.mpr hB) r
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hΩpos hBpos]
  exact hreal

end RepeatBound
