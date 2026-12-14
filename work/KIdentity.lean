import Match3

noncomputable section
open Finset ZMod
namespace KIdentity

variable {N M : ℕ} [NeZero M]

def count (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) : ℕ :=
  ∑ j : Fin d → Fin N, if x i + ∑ t, x (j t) = 0 then 1 else 0

omit [NeZero M] in
theorem count_pos (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) :
    0 < count x d i ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0 := by
  simp only [count, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ, true_and]
  simp [Nat.pos_iff_ne_zero]

theorem exact_count (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) :
    Match3.readout (fun r => (Match3.spectrum x r)^d) (x i) = (count x d i : ℂ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout, div_eq_iff hm]
  have hpow : ∀ r : ZMod M, (Match3.spectrum x r) ^ d =
      ∑ j : Fin d → Fin N, stdAddChar ((∑ t, x (j t)) * r) := by
    intro r
    calc
      (Match3.spectrum x r) ^ d
          = ∏ _ : Fin d, Match3.spectrum x r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ _ : Fin d, ∑ k : Fin N, stdAddChar (x k * r) := rfl
      _ = ∑ j : Fin d → Fin N, ∏ t : Fin d, stdAddChar (x (j t) * r) :=
            Fintype.prod_sum (fun (_ : Fin d) (k : Fin N) => stdAddChar (x k * r))
      _ = ∑ j : Fin d → Fin N, stdAddChar (∑ t : Fin d, x (j t) * r) := by
            refine sum_congr rfl fun j _ => ?_
            induction (univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp [AddChar.map_zero_eq_one]
            | insert a s ha ih =>
              rw [prod_insert ha, sum_insert ha, AddChar.map_add_eq_mul, ih]
      _ = ∑ j : Fin d → Fin N, stdAddChar ((∑ t, x (j t)) * r) := by
            refine sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
  simp_rw [hpow, mul_sum]
  rw [sum_comm]
  unfold count
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hchar :
      ∑ r : ZMod M, stdAddChar (x i * r) * stdAddChar ((∑ t, x (j t)) * r) =
        if x i + ∑ t, x (j t) = 0 then (M : ℂ) else 0 := by
    simpa only [← AddChar.map_add_eq_mul, ← add_mul] using
      Match3.character_sum (x i + ∑ t, x (j t))
  rw [hchar]
  split <;> simp

end KIdentity
