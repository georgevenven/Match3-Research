import ReplicateDiagonal
import TargetShift

/-!
At r replicas, both ordered counts are congruent to their original
values modulo r−1. This includes the distinct-index policy, where a
copied index can otherwise act as a new witness.
-/
noncomputable section
namespace CountRemainder
open CountOracle ReplicateCounts ReplicateDiagonal Finset
variable {n r B M : ℕ}

theorem reduce (hr : 0 < r) (d : Bool) (M : ℕ) (x : Fin n → ℕ) (a : Fin (n*r)) :
    spec (policy d) M (x ∘ proj n r) a ≡ spec (policy d) M x (proj n r a) [MOD r-1] := by
  have h : r ≡ 1 [MOD r-1] := ((Nat.modEq_iff_dvd' hr).mpr (dvd_refl _)).symm
  have hu : spec (policy false) M (x ∘ proj n r) a ≡
      spec (policy false) M x (proj n r a) [MOD r-1] := by
    rw [ordered]
    simpa using (h.pow 2).mul_right (spec (policy false) M x (proj n r a))
  cases d
  · exact hu
  · have hd : diag M (x ∘ proj n r) a ≡ diag M x (proj n r a) [MOD r-1] := by
      rw [copies]
      simpa using h.mul_right (diag M x (proj n r a))
    apply Nat.ModEq.add_right_cancel hd
    rw [ReplicateDiagonal.split,ReplicateDiagonal.split]
    exact hu.add (Nat.ModEq.refl _)

theorem le (d : Bool) (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :
    spec (policy d) M x i ≤ n^2 := by
  rw [show n^2 = ∑ _ : Fin n, ∑ _ : Fin n, (1:ℕ) by simp [sq]]
  unfold spec qty
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  split <;> decide

def input (M B : ℕ) (w : Fin 3) (x : Fin n → ℕ) (j : Fin n) :=
  TargetShift.shift B (w.val*M) (x j)

private theorem sum_mod (u v : Fin 3 → ℕ) (t : ℕ) (h : ∀ w, u w ≡ v w [MOD t]) :
    (∑ w, u w) % t = (∑ w, v w) % t := by
  rw [sum_nat_mod univ t u, sum_nat_mod univ t v]
  exact congrArg (· % t) (sum_congr rfl fun w _ => h w)

theorem restore (hr : n^2 < r-1) (hb : 9*M ≤ B) (d : Bool) (x : Fin n → ℕ)
    (hx : ∀ j, x j < M) (a : Fin (n*r)) :
    (∑ w : Fin 3, spec (policy d) B (input M B w x ∘ proj n r) a) % (r-1) =
      spec (policy d) M x (proj n r a) := by
  have h : 0 < r := by omega
  calc
    _ = (∑ w : Fin 3, spec (policy d) B (input M B w x) (proj n r a)) % (r-1) := by
      apply sum_mod
      intro w
      exact reduce h d B (input M B w x) a
    _ = _ := by
      unfold input
      rw [TargetShift.transfer hb _ _ hx, Nat.mod_eq_of_lt ((le _ _ _ _).trans_lt hr)]

def bit (s : ℕ) : ℕ := if 0 < s then 1 else 0

theorem bit_pos (s : ℕ) : 0 < bit s ↔ 0 < s := by unfold bit; split <;> omega

theorem any (hr : 0 < r) (hb : 9*M ≤ B) (x : Fin n → ℕ)
    (hx : ∀ j, x j < M) (a : Fin (n*r)) :
    bit (∑ w : Fin 3, bit (spec (policy false) B (input M B w x ∘ proj n r) a)) =
      bit (spec (policy false) M x (proj n r a)) := by
  have h : (0 < ∑ w : Fin 3, bit (spec (policy false) B (input M B w x ∘ proj n r) a)) ↔
      0 < spec (policy false) M x (proj n r a) := by
    conv_rhs => rw [← TargetShift.transfer hb _ x hx]
    rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
        sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [bit_pos,ordered,Nat.mul_pos_iff_of_pos_left (pow_pos hr 2)]
    rfl
  exact if_congr h rfl rfl

end CountRemainder
