import DigitCarry
import ReplicateDiagonal

/-! Exact carry decomposition for ordered counts and both diagonal counts. -/
noncomputable section
namespace DigitCounts
open Finset CountOracle ReplicateDiagonal
open scoped Classical

variable {N Q : ℕ}

def low (N x : ℕ) : ZMod (3*N) := ((x % N : ℕ) : ZMod (3*N))
def high (N x : ℕ) := x / N
def offset (N : ℕ) (w : Fin 3) : ZMod (3*N) := ((w.val*N : ℕ) : ZMod (3*N))

def fits (Q a b c : ℕ) (w : Fin 3) := decide ((a + b + c + w.val) % Q = 0)

def summand (N Q : ℕ) (w : Fin 3) (x y z : ℕ) : ℕ :=
  if fits Q (high N x) (high N y) (high N z) w = true ∧
      low N x + low N y + low N z - offset N w = 0 then 1 else 0

theorem wraps [NeZero N] (hq : 0 < Q) (x y z : ℕ) :
    ∑ w, summand N Q w x y z = if (x+y+z)%(N*Q)=0 then 1 else 0 := by
  let s := x%N + y%N + z%N
  have hn := NeZero.pos N
  have hs : s < 3*N := by
    have a := Nat.mod_lt x hn
    have b := Nat.mod_lt y hn
    have c := Nat.mod_lt z hn
    dsimp [s]; omega
  have h : x + y + z = high N x * N + high N y * N + high N z * N + s := by
    simp only [high,s]
    have a := Nat.mod_add_div x N
    have b := Nat.mod_add_div y N
    have c := Nat.mod_add_div z N
    rw [Nat.mul_comm N] at a b c
    omega
  have hh (w : Fin 3) : summand N Q w x y z =
      if DigitCarry.ok N Q (high N x) (high N y) (high N z) s w.val then 1 else 0 := by
    have e := DigitCarry.phase_iff w hs
    simp only [s,Nat.cast_add] at e
    simp only [summand,fits,decide_eq_true_eq,low,offset,DigitCarry.ok,s,e]
    split <;> simp_all only
  simp_rw [hh]
  rw [h]
  simp only [DigitCarry.exists_iff hn hq hs]
  split
  · next ht =>
    obtain ⟨u,hu⟩ := ht
    rw [sum_eq_single_of_mem u (mem_univ _),if_pos hu]
    intro v _ hv
    exact if_neg (fun h' => hv (DigitCarry.unique hn h'.2 hu.2))
  · next hf => exact sum_eq_zero (fun w _ => if_neg (fun h' => hf ⟨w,h'⟩))

def allAt (Q : ℕ) (x : Fin N → ℕ) (i : Fin N) (w : Fin 3) :=
  ∑ j, ∑ k, summand N Q w (x i) (x j) (x k)

def repeatTarget (Q : ℕ) (x : Fin N → ℕ) (i : Fin N) (w : Fin 3) :=
  ∑ j, summand N Q w (x i) (x i) (x j)

def repeatOther (Q : ℕ) (x : Fin N → ℕ) (i : Fin N) (w : Fin 3) :=
  ∑ j, summand N Q w (x i) (x j) (x j)

def join (d : Bool) (M x : ℕ) (a b c : Fin 3 → ℕ) :=
  if d then (∑ w, a w) + 2 * (if (x+x+x)%M = 0 then 1 else 0) -
    ((∑ w, b w)*2 + ∑ w, c w) else ∑ w, a w

theorem counts [NeZero N] (hq : 0 < Q) (d : Bool) (x : Fin N → ℕ) (i : Fin N) :
    join d (N*Q) (x i) (allAt Q x i) (repeatTarget Q x i) (repeatOther Q x i) =
      spec (policy d) (N*Q) x i := by
  have ha : ∑ w, allAt Q x i w = spec (policy false) (N*Q) x i := by
    unfold allAt
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    simp [wraps hq,policy,CountOracle.add]
  cases d with
  | false => exact ha
  | true =>
    have hd : ((∑ w, repeatTarget Q x i w)*2 + ∑ w, repeatOther Q x i w) =
        diag (N*Q) x i := by
      unfold repeatTarget repeatOther
      rw [sum_comm, sum_comm (f := fun w j => summand N Q w (x i) (x j) (x j))]
      simp only [wraps hq,ReplicateDiagonal.diag]
    simp only [join, ↓reduceIte,ha,hd]
    change (spec (policy false) (N*Q) x i + 2 * selfHit (N*Q) x i) - _ = _
    rw [← ReplicateDiagonal.split]
    exact Nat.add_sub_cancel _ _

end DigitCounts
