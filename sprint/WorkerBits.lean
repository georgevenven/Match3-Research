import Mathlib.Analysis.Fourier.ZMod

/-!
The capacity of a worker that certifies individual positive witnesses.
Any deterministic encoding of the entire input into b bits is allowed.
The worker and the stage may be chosen separately for each positive witness.
This is not a bound on solvers returning only a Boolean per input position.
-/
noncomputable section
namespace WorkerBits
open Finset
open scoped Classical

variable {n b : ℕ}

-- A discrete supporting line for the square as a function of the number
-- of possible binary strings. The endpoint b = 2 matters here.
private theorem support_line (hb : 2 ≤ b) (u : ℕ) :
    (u^2 + (2*b+1))*2^b ≤ b^2*2^b + (2*b+1)*2^u := by
  by_cases hu : b ≤ u
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
    have step (j : ℕ) :
        (b+j)^2+(2*b+1) ≤ b^2+(2*b+1)*2^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ (2 : ℕ) j]
        nlinarith [Nat.mul_le_mul_right j hb]
    rw [pow_add]
    convert Nat.mul_le_mul_right (2^b) (step d) using 1
    ring
  · by_cases h : u+1 = b
    · subst b
      rw [pow_succ]
      have he : (u^2 + (2*(u+1)+1))*2 ≤ (u+1)^2*2 + (2*(u+1)+1) := by nlinarith
      convert Nat.mul_le_mul_right (2^u) he using 1 <;> ring
    · by_cases h2 : b = 2
      · have hu0 : u = 0 := by omega
        subst b u
        decide
      have hub : u+2 ≤ b := by omega
      have e : u^2 + (2*b+1) ≤ b^2 := by
        nlinarith [Nat.pow_le_pow_left hub 2, show 3 ≤ b by omega]
      exact (Nat.mul_le_mul_right _ e).trans (Nat.le_add_right _ _)

abbrev Input (n : ℕ) := Finset (Fin n)
abbrev Code (n b : ℕ) := Input n → Fin (2^b)

def forced (f : Code n b) (v : Fin (2^b)) : Input n :=
  univ.filter fun i => ∀ X, f X = v → i ∈ X

theorem capacity (hb : 2 ≤ b) (f : Code n b) :
    ∑ X, #(forced f (f X))^2 ≤ 2^n * b^2 := by
  let cell := fun v => univ.filter fun X => f X = v
  have freq (v : Fin (2^b)) : #(cell v) * 2^#(forced f v) ≤ 2^n := by
    let s := forced f v
    have sub : #(cell v) ≤ #(sᶜ.powerset) := by
      apply card_le_card_of_injOn (fun X => Xᶜ)
      · intro X hx
        change Xᶜ ∈ sᶜ.powerset
        rw [mem_powerset]
        change Xᶜ ≤ sᶜ
        apply compl_le_compl
        intro i hi
        exact (mem_filter.mp hi).2 X (mem_filter.mp hx).2
      · intro X _ Y _ h
        simpa using congrArg (fun U : Input n => Uᶜ) h
    rw [card_powerset,card_compl,Fintype.card_fin] at sub
    have sz : #s ≤ n := by simpa using (card_le_univ s)
    exact (Nat.mul_le_mul_right (2^#s) sub).trans (by rw [← pow_add, Nat.sub_add_cancel sz])
  have row (v : Fin (2^b)) :
      (#(cell v) * (#(forced f v)^2 + (2*b+1))) * 2^b ≤
       #(cell v) * (b^2*2^b) + (2*b+1)*2^n := by
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ (support_line hb _)).trans ?_
    rw [Nat.mul_add, Nat.mul_left_comm _ (2*b+1)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (freq v)) _
  have total : ∑ v, #(cell v) = 2^n := by
    simpa [cell,Fintype.card_finset,Input] using
      sum_card_fiberwise_eq_card_filter univ univ f
  have bound := sum_le_sum (s := univ) (fun v _ => row v)
  simp only [← sum_mul,Nat.mul_add,sum_add_distrib,total,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at bound
  have reindex : (∑ X, #(forced f (f X))^2) = ∑ v, #(cell v) * #(forced f v)^2 := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun v _ => ?_
    calc
      _ = ∑ _X ∈ cell v, #(forced f v)^2 :=
        sum_congr rfl fun X hX => by rw [(mem_filter.mp hX).2]
      _ = _ := by simp
  rw [reindex]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^b by positivity)
  nlinarith only [bound]

end WorkerBits
