import CountOracle
import ResidueGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
At an anchor with value 1 every left-right sum is strictly between
M and 2M. Its positive excess over M ranges over m² successive integers.
Values from a single side never give a multiple of M at an anchor.
-/
namespace GridInput
open CountOracle
variable {N m M : ℕ}

def base (m : ℕ) := m^2 + 3

def data (m M : ℕ) (j : Fin N) :=
  if j.val < m then base m + 1 + j.val
  else if j.val < 2*m then M - base m + 1 + m*(j.val - m)
  else 1

theorem cases' (hm : 1 ≤ m) (hM : 4 * base m ≤ M) (j : Fin N) :
    data m M j = 1 ∨
    (base m + 1 ≤ data m M j ∧ data m M j ≤ base m + m) ∨
    (M - base m + 1 ≤ data m M j ∧ data m M j ≤ M - 3) := by
  unfold data
  split
  · exact Or.inr (Or.inl (by omega))
  split
  · have hu : (j.val - m) + 1 ≤ m := by omega
    have := Nat.mul_le_mul_left m hu
    rw [Nat.mul_add,mul_one,← sq] at this
    unfold base at *
    exact Or.inr (Or.inr (by omega))
  exact Or.inl rfl

theorem good (hm : 1 ≤ m) (hM : 4 * base m ≤ M) (j : Fin N) : data m M j < M := by
  have : m+3 ≤ base m := by unfold base; nlinarith
  have := cases' hm hM j
  omega

theorem anchor {i : Fin N} (hi : 2*m ≤ i.val) : data m M i = 1 := by
  simp [data,show ¬ i.val < m by omega, Nat.not_lt.mpr hi]

theorem gap (hm : 1 ≤ m) (hM : 4 * base m ≤ M)
    {i : Fin N} (hi : 2*m ≤ i.val) (j k : Fin N) :
    let z := CountOracle.add (data m M) i j k
    0 < z ∧ z < 2*M ∧ z ≠ M := by
  have ha := cases' hm hM j
  have hb := cases' hm hM k
  have hc : m+3 ≤ base m := by unfold base; nlinarith
  simp only [CountOracle.add,anchor hi]
  omega

def left (hn : 2*m ≤ N) (u : Fin m) : Fin N := ⟨u.val,by omega⟩
def right (hn : 2*m ≤ N) (v : Fin m) : Fin N := ⟨m+v.val,by omega⟩

theorem sides (hn : 2*m ≤ N) (hM : 4 * base m ≤ M)
    {i : Fin N} (hi : 2*m ≤ i.val) (u v : Fin m) :
    CountOracle.add (data m M) i (left hn u) (right hn v) = M + (3 + u.val + m*v.val) := by
  unfold CountOracle.add
  rw [anchor hi]
  have hu : (left hn u).val < m := u.isLt
  have hv : ¬ (right hn v).val < m := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have hv' : (right hn v).val < 2*m := by unfold right; dsimp; omega
  simp only [data,hu,hv,hv',if_true,if_false]
  simp only [right,left,Nat.add_sub_cancel_left]
  omega

theorem policy_ok (hn : 2*m ≤ N) {i : Fin N} (hi : 2*m ≤ i.val) (d : Bool) (u v : Fin m) :
    policy d i (left hn u) (right hn v) := by
  intro _
  unfold left right
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

theorem pair_inj (hn : 2*m ≤ N) :
    Function.Injective (fun p : Fin m × Fin m => (left hn p.1, right hn p.2)) := by
  intro p q h
  have h₁ := congrArg (fun a : Fin N × Fin N => a.1.val) h
  have h₂ := congrArg (fun a : Fin N × Fin N => a.2.val) h
  exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_left_cancel (show m+p.2.val = m+q.2.val from h₂)))

end GridInput
