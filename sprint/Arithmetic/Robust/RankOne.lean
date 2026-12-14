import AP
import Energy

/-!
Rank-one simultaneous approximants from progression-free labels.
We clear the denominator first. The last theorem bounds squared
error in ticks using a uniform estimate for the negative powers.
-/
noncomputable section
namespace Arithmetic.ModSlice
open Arithmetic.AP Finset
variable {I K : Type*} {a : I → ℕ} {H : ℕ}

def expo (a : I → ℕ) (H t : ℕ) (i j k : I) : ℕ :=
  t*(a i + a j + 2*(H-a k))

def table (a : I → ℕ) (H t : ℕ) : Cube I ℤ :=
  fun i j k => 2^expo a H t i j k

def fix (a : I → ℕ) (H t : ℕ) : Cube I ℤ :=
  fun i j k => if 2*a k < a i + a j then
    -2^(expo a H t i j k - (t*(2*H)+t)) else 0

theorem table_rank_one (K : Type*) [Field K] [CharZero K] (a : I → ℕ) (H t : ℕ) :
    ∃ f g h : I → K, ∀ i j k,
      (2 : K)^(t*(2*H)) * (f i * g j * h k) = (table a H t i j k : K) := by
  refine ⟨fun i => 2^(t*a i),fun j => 2^(t*a j),
    fun k => (2 : K)^(t*(2*(H-a k))) / 2^(t*(2*H)),?_⟩
  intro i j k
  simp only [table, expo, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Nat.mul_add, pow_add]
  field_simp

theorem expo_classify (ha : ∀ i, a i < H) (t : ℕ) (i j k : I) :
    (a i + a j = 2*a k → expo a H t i j k = t*(2*H)) ∧
    (2*a k < a i + a j → t*(2*H)+t ≤ expo a H t i j k) ∧
    (a i + a j < 2*a k → expo a H t i j k+t ≤ t*(2*H)) := by
  have := ha k
  unfold expo
  refine ⟨fun h => congrArg (t * ·) (by omega),?_,?_⟩
  · intro h
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro h
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)

variable [DecidableEq I]

theorem tick_entry (ha : ∀ i, a i < H) (hap : APFreeMap a)
    (t : ℕ) (i j k : I) :
    ticks (t*(2*H)) t (table a H t) (fix a H t) (i,j,k) =
      if a i + a j < 2*a k then -2^(expo a H t i j k) else 0 := by
  obtain ⟨hd,hg,_⟩ := expo_classify ha t i j k
  simp only [ticks, onSame, table, fix, ← hap i j k]
  rcases lt_trichotomy (a i + a j) (2*a k) with h | h | h
  · rw [if_neg (ne_of_lt h),if_neg (not_lt.mpr h.le), if_pos h]
    ring
  · rw [if_pos h,if_neg (not_lt.mpr h.ge),if_neg (not_lt.mpr h.le),hd h]
    ring
  · rw [if_neg (ne_of_gt h),if_pos h,if_neg (not_lt.mpr h.le), mul_neg, ← pow_add,
      Nat.add_sub_of_le (hg h)]
    ring

theorem tick_bound (ha : ∀ i, a i < H) (hap : APFreeMap a)
    (t : ℕ) (e : Triple I) :
    (4 : ℤ)^t * ticks (t*(2*H)) t (table a H t) (fix a H t) e ^ 2 ≤ 4^(t*(2*H)) := by
  obtain ⟨i,j,k⟩ := e
  rw [tick_entry ha hap]
  split_ifs with h
  · have hl := (expo_classify ha t i j k).2.2 h
    rw [neg_sq, ← pow_mul, Nat.mul_comm _ 2, pow_mul, show (2 : ℤ)^2=4 by decide,
        ← pow_add, Nat.add_comm]
    exact pow_le_pow_right₀ (by decide) hl
  · simp

theorem rank_one_energy (ha : ∀ i, a i < H) (hap : APFreeMap a)
    (t : ℕ) (U : Finset I) :
    (4 : ℤ)^t * energy U (t*(2*H)) t (table a H t) (fix a H t) ≤
      (U.card : ℤ)^3 * 4^(t*(2*H)) := by
  unfold energy
  rw [mul_sum]
  calc
    _ ≤ ∑ _e ∈ U ×ˢ U ×ˢ U, (4 : ℤ)^(t*(2*H)) :=
      sum_le_sum (fun e _ => tick_bound ha hap t e)
    _ = _ := by simp [Finset.card_product]; ring

#print axioms Arithmetic.ModSlice.table_rank_one
#print axioms Arithmetic.ModSlice.tick_entry
#print axioms Arithmetic.ModSlice.tick_bound
#print axioms Arithmetic.ModSlice.rank_one_energy
end Arithmetic.ModSlice
