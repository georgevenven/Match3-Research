import Shells
import Mathlib.Data.Nat.Choose.Bounds
import Cycle
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
Count the exact number of inputs with each number of nonunanimous bits.
The three strings vary independently. The input count is over the full
Cartesian product, including all choices of the agreeing bits.
-/
noncomputable section
namespace Arithmetic.Decoder
open Finset Polynomial ArithmeticCycle

abbrev TripleBit := Bool × Bool × Bool
abbrev Word (n : ℕ) := Fin n → TripleBit
variable {n j b q t : ℕ}

def wordEquiv (n : ℕ) :
    Word n ≃ (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) where
  toFun w := (fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2)
  invFun x i := (x.1 i,x.2.1 i,x.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def count (w : Word n) : ℕ :=
  (nonunanimousBits (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2)).card

def split (x : TripleBit) : ℕ := if ¬(x.1 = x.2.1 ∧ x.1 = x.2.2) then 1 else 0

theorem count_sum (w : Word n) : count w = ∑ i, split (w i) := by
  simp only [count,nonunanimousBits,split,sum_boole,Nat.cast_id]

theorem count_cons (x : TripleBit) (w : Word n) :
    count (Fin.cons x w : Word (n+1)) = split x + count w := by
  rw [count_sum,Fin.sum_univ_succ,count_sum]
  simp

def mass (n j : ℕ) := (shell (@count n) j).card

theorem mass_eq (n j : ℕ) :
    mass n j = ∑ w : Word n, if count w = j then (1:ℕ) else 0 := by
  simp [mass,shell]

theorem split_sum (f : ℕ → ℕ) : ∑ x : TripleBit, f (split x) = 2*f 0 + 6*f 1 := by
  simp [TripleBit,Fintype.sum_prod_type,split]
  ring

theorem mass_step (n j : ℕ) :
    mass (n+1) j = 2 * mass n j + 6 * (∑ w : Word n, if 1 + count w = j then 1 else 0) := by
  let e : TripleBit × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => TripleBit)
  rw [mass_eq, ← e.sum_comp, Fintype.sum_prod_type, mass_eq]
  change (∑ x : TripleBit, ∑ w : Word n, if count (Fin.cons x w : Word (n+1)) = j then 1 else 0) = _
  simp only [count_cons]
  simpa using (split_sum (fun i => ∑ w : Word n, if i + count w = j then 1 else 0))

theorem mass_closed (n j : ℕ) : mass n j = 2^n * (n.choose j * 3^j) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [mass_eq, count_sum, Word]
  | succ n ih =>
    rw [mass_step,ih]
    cases j with
    | zero => simp [pow_succ,mul_comm]
    | succ j =>
      have hm : (∑ w : Word n, if 1 + count w = j+1 then 1 else 0) = mass n j := by
        rw [mass_eq]
        simp only [add_comm 1, Nat.succ_inj]
      rw [hm,ih,Nat.choose_succ_succ,pow_succ,pow_succ]
      ring

theorem degree_count (P : ℝ[X]) (a c : ℝ) (U G : Word n → ℤ)
    (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hlarge : ∀ j, t ≤ j → j ≤ n → 4^b ≤ n.choose j * 3^j)
    (hu : ∀ w, (2:ℝ)^b * P.eval (a * count w + c) = U w)
    (he : (∑ w, gap count b q U G w ^ 2) < (4:ℤ)^b * 2^n) :
    n < t + P.natDegree := by
  apply degree_window count P a c U G hq ht _ hu
  · change _ < (4:ℤ)^b * (mass n 0 : ℤ)
    simpa [mass_closed] using he
  · intro j hj hj'
    change 4^b * mass n 0 ≤ mass n j
    rw [mass_closed,mass_closed,mul_comm]
    simpa using Nat.mul_le_mul_left (2^n) (hlarge j hj hj')

theorem degree_binomial (P : ℝ[X]) (a c : ℝ) (U G : Word n → ℤ)
    (hq : 1 ≤ q) (ht : 1 ≤ t) (hs : 4^b ≤ n.choose t)
    (hu : ∀ w, (2:ℝ)^b * P.eval (a * count w + c) = U w)
    (he : (∑ w, gap count b q U G w ^ 2) < (4:ℤ)^b * 2^n) :
    n < t + P.natDegree := by
  refine degree_count P a c U G hq ht ?_ hu he
  intro j hj hj'
  calc
    _ ≤ n.choose t := hs
    _ ≤ n.choose t * (n-t).choose (j-t) :=
      Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
    _ = n.choose j * j.choose t := (Nat.choose_mul hj' hj).symm
    _ ≤ n.choose j * 3^j := Nat.mul_le_mul_left _
      ((Nat.choose_le_two_pow j t).trans (Nat.pow_le_pow_left (by decide) _))

#print axioms Arithmetic.Decoder.degree_binomial
#print axioms Arithmetic.Decoder.mass_closed
#print axioms Arithmetic.Decoder.degree_count
end Arithmetic.Decoder
