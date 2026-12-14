import Newton
import Match3

/-!
An exact identity for unordered witnesses disjoint from the query
index, for any finite orthogonal family of additive characters.
-/
noncomputable section
namespace DistinctIdentity
open Finset Elementary
variable {A I : Type} [AddCommMonoid A] [DecidableEq A] {N M : ℕ}

def count (x : Fin N → A) (d : ℕ) (i : Fin N) : ℕ :=
  ∑ u ∈ (univ.erase i).powersetCard d, if x i + ∑ j ∈ u, x j = 0 then 1 else 0

def matchAt (x : Fin N → A) (d : ℕ) (i : Fin N) : Prop :=
  ∃ u : Finset (Fin N), #u = d ∧ i ∉ u ∧ x i + ∑ j ∈ u, x j = 0

theorem positive (x : Fin N → A) (d : ℕ) (i : Fin N) :
    0 < count x d i ↔ matchAt x d i := by
  simp only [count, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_powersetCard]
  simp [matchAt, Nat.pos_iff_ne_zero, subset_erase, and_assoc, and_comm]

structure System (A I : Type) [AddCommMonoid A] [DecidableEq A] [Fintype I] (M : ℕ) where
  char : I → A → ℂ
  zero : ∀ r, char r 0 = 1
  add : ∀ r a b, char r (a+b) = char r a * char r b
  norm : ∀ r a, ‖char r a‖ = 1
  orth : ∀ a, ∑ r, char r a = if a = 0 then (M:ℂ) else 0

variable [Fintype I]

def wave (S : System A I M) (x : Fin N → A) (r : I) (j : Fin N) : ℂ := S.char r (x j)

theorem product (S : System A I M) (x : Fin N → A) (r : I) (u : Finset (Fin N)) :
    ∏ j ∈ u, wave S x r j = S.char r (∑ j ∈ u, x j) := by
  induction u using Finset.induction_on with
  | empty => simp [S.zero]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, S.add, ih]
    rfl

theorem exact_count [NeZero M] (S : System A I M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    (∑ r, wave S x r i * e (univ.erase i) (wave S x r) d) / (M:ℂ) = (count x d i : ℂ) := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [div_eq_iff hm]
  simp only [e,count,mul_sum, product]
  rw [sum_comm]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [wave, ← S.add, S.orth]
  split <;> simp

def term (S : System A I M) (x : Fin N → A) (d : ℕ) (i : Fin N) (t : Fin (d+1)) : ℂ :=
  (∑ r, (wave S x r i)^(t.val+1) * e univ (wave S x r) (d-t.val)) / (M:ℂ)

theorem exclusion [NeZero M] (S : System A I M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    ∑ t : Fin (d+1), (-1:ℂ)^t.val * term S x d i t = (count x d i : ℂ) := by
  rw [← exact_count S x d i]
  simp only [term, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Newton.weighted_exclude univ _ i (mem_univ i) d]
  exact sum_congr rfl fun t _ => by ring

def cyclic (M : ℕ) [NeZero M] : System (ZMod M) (ZMod M) M where
  char := fun r a => ZMod.stdAddChar (a*r)
  zero := fun r => by simp [AddChar.map_zero_eq_one]
  add := fun r a b => by rw [add_mul,AddChar.map_add_eq_mul]
  norm := fun _ _ => Match3.character_norm _
  orth := Match3.character_sum

def shift {M : ℕ} (t : ℕ) (a : ZMod M) : ZMod M := (↑t+1)*a

theorem shift_power [NeZero M] (x : Fin N → ZMod M) (r : ZMod M) (i : Fin N) (t : ℕ) :
    wave (cyclic M) x r i ^ (t+1) = ZMod.stdAddChar (shift t (x i)*r) := by
  unfold wave cyclic shift
  dsimp only
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  push_cast
  rw [mul_assoc]

theorem cyclic_term [NeZero M] (x : Fin N → ZMod M) (d : ℕ) (i : Fin N) (t : Fin (d+1)) :
    term (cyclic M) x d i t =
    Match3.readout (fun r => e univ (wave (cyclic M) x r) (d-t.val)) (shift t.val (x i)) := by
  simp only [term,shift_power,Match3.readout]

end DistinctIdentity
