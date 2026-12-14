import GlobalAccess
import ReplicateDiagonal

/-! Each target reads three integer sums for the unrestricted
answer and at most six input multiplicities for the two diagonals. -/
noncomputable section
namespace GlobalReadout
open CountOracle DoubleMoments Finset
variable {N M : ℕ}

def point (v : ℕ → ℕ) (a r t : ℕ) : ℕ :=
  if a ≤ t ∧ (t-a)%r = 0 then v ((t-a)/r) else 0

def query (M : ℕ) (v : ℕ → ℕ) (a r : ℕ) : ℕ :=
  ∑ w : Fin 3, point v a r (w.val*M)

def answer (d : Bool) (M : ℕ) (v u : ℕ → ℕ) (a : ℕ) : ℕ :=
  let n := query M v a 1
  if d then n + 2 * (if (a+a+a)%M = 0 then 1 else 0) -
    (query M u (a+a) 1 * 2 + query M u a 2) else n

theorem point_eq {ι : Type} [Fintype ι] (x : ι → ℕ) (a r t : ℕ) (hr : 0 < r) :
    point (counts x) a r t = ∑ j, if a + r*x j = t then 1 else (0:ℕ) := by
  have he (j : ι) : a + r*x j = t ↔ a ≤ t ∧ (t-a)%r = 0 ∧ x j = (t-a)/r := by
    constructor
    · rintro rfl
      simp [Nat.mul_div_cancel_left _ hr]
    · rintro ⟨ha,heq,hj⟩
      rw [hj,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heq)]
      omega
  simp only [point,counts,he]
  by_cases h : a ≤ t ∧ (t-a)%r = 0
  · simp [h.1,h.2]
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun j _ => if_neg fun he' => h ⟨he'.1,he'.2.1⟩

theorem query_eq {ι : Type} [Fintype ι] (x : ι → ℕ) (a r : ℕ) (hr : 0 < r)
    (hx : ∀ j, a + r*x j < 3*M) :
    query M (counts x) a r = ∑ j, if (a + r*x j)%M = 0 then 1 else (0:ℕ) := by
  unfold query
  simp_rw [point_eq x a r _ hr]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let z := a + r*x j
  have hm : 0 < M := by have := hx j; omega
  by_cases h : z%M = 0
  · let w : Fin 3 := ⟨z/M,(Nat.div_lt_iff_lt_mul hm).mpr (hx j)⟩
    have hw : z = w.val*M := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm
    rw [if_pos h,sum_eq_single w,if_pos hw]
    · intro v _ hv
      exact if_neg fun he => hv (Fin.ext (mul_right_cancel₀ hm.ne' (he.symm.trans hw)))
    · simp
  · rw [if_neg h]
    exact sum_eq_zero fun w _ => if_neg fun e => h (by change z = _ at e; simp [e])

theorem correct (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    answer d M (counts (pairs x)) (counts x) (x i) = spec (policy d) M x i := by
  have h1 : query M (counts (pairs x)) (x i) 1 = spec (policy false) M x i := by
    rw [query_eq _ _ _ (by decide) (by
      intro j; unfold pairs; have := hx i; have := hx j.1; have := hx j.2; omega),
      Fintype.sum_prod_type]
    simp [pairs,spec,qty,policy,add,Nat.add_assoc]
  cases d with
  | false => exact h1
  | true =>
    have h2 : query M (counts x) (x i+x i) 1 * 2 + query M (counts x) (x i) 2 =
        ReplicateDiagonal.diag M x i := by
      rw [query_eq _ _ _ (by decide) (by intro j; have := hx i; have := hx j; omega),
        query_eq _ _ _ (by decide) (by intro j; have := hx i; have := hx j; omega)]
      simp [ReplicateDiagonal.diag,two_mul,Nat.add_assoc]
    simp only [answer,if_true,h1,h2]
    exact Nat.sub_eq_of_eq_add (ReplicateDiagonal.split M x i).symm

end GlobalReadout
