import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

/-! Integer lifts of finite-field power sums. The binomial
coefficients are reduced before entering the row map. -/
noncomputable section
namespace BinomialLift
open Finset
variable {T : ℕ}

def word (p x : ℕ) (a : Fin T) := ((x : ZMod p)^a.val).val

def coefficient (p : ℕ) (t a b : Fin T) :=
  if a.val + b.val = t.val then (t.val.choose a.val : ZMod p).val else 0

def lift (p : ℕ) (t : Fin T) (x y : ℕ) :=
  ∑ a, ∑ b, coefficient p t a b * (word p x a * word p y b)

theorem mod_lift (p : ℕ) [NeZero p] (t : Fin T) (x y : ℕ) :
    (lift p t x y : ZMod p) = ((x+y:ℕ) : ZMod p)^t.val := by
  let f := fun a : ℕ => (x:ZMod p)^a * (y:ZMod p)^(t.val-a) * t.val.choose a
  have col (a : Fin T) :
      (∑ b, ((coefficient p t a b * (word p x a * word p y b) : ℕ) : ZMod p)) =
      if a.val < t.val+1 then f a.val else 0 := by
    split
    · next ha =>
      let d : Fin T := ⟨t.val-a.val,by omega⟩
      rw [sum_eq_single_of_mem d (mem_univ _)]
      · simp only [coefficient,d,if_pos (show a.val + (t.val-a.val) = t.val by omega),
          word,Nat.cast_mul,ZMod.natCast_zmod_val,f]
        ring
      · intro b _ hb
        have hn : a.val + b.val ≠ t.val := by
          intro h
          exact hb (Fin.ext (show b.val = t.val-a.val from by omega))
        simp [coefficient,hn]
    · next ha =>
      refine sum_eq_zero fun b _ => ?_
      simp [coefficient,show a.val + b.val ≠ t.val by omega]
  rw [lift,Nat.cast_sum]
  simp_rw [Nat.cast_sum,col]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < t.val+1 then f a else 0)]
  rw [← sum_filter,show (range T).filter (fun a => a < t.val+1) = range (t.val+1) by
    ext a; simp only [mem_filter,mem_range]; omega]
  rw [Nat.cast_add,add_pow]

theorem word_lt (p : ℕ) [NeZero p] (x : ℕ) (a : Fin T) : word p x a < p :=
  ZMod.val_lt _

theorem coefficient_lt (p : ℕ) [NeZero p] (t a b : Fin T) :
    coefficient p t a b < p := by
  unfold coefficient
  split
  · exact ZMod.val_lt _
  · exact NeZero.pos _

end BinomialLift
