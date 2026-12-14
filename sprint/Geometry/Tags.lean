import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
A single designated Match3 output encodes disjointness. The same tokens
work with repeated indices and with three distinct indices. No extra rows
are supplied. The filler count may be zero.
-/
namespace MatchPrice.Tags
variable {n d N M : ℕ}

abbrev Rows (n d : ℕ) := Fin n ⊕ (Fin n ⊕ (Unit ⊕ Fin d))

def goal (n d : ℕ) : Rows n d := .inr (.inr (.inl ()))

theorem size : Fintype.card (Rows n d) = 2*n+1+d := by
  simp only [Rows,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

def token (N M : ℕ) (x y : Fin n → Bool) : Rows n d → ℕ
  | .inl i => if x i then i.val+1 else 10*N
  | .inr (.inl i) => if y i then 4*N-1-i.val else 10*N
  | .inr (.inr (.inl _)) => M-4*N
  | .inr (.inr (.inr _)) => 10*N

theorem range (hn : n ≤ N) (hm : 20*N < M) (hp : 0 < N)
    (x y : Fin n → Bool) (j : Rows n d) : token N M x y j < M := by
  rcases j with i|i|i|i <;> simp only [token] <;> (try split_ifs) <;> omega

def Accept (M : ℕ) (strict : Bool) {J : Type} (w : J → ℕ) (t : J) : Prop :=
  ∃ j k, (strict = true → j ≠ t ∧ k ≠ t ∧ j ≠ k) ∧ (w t + w j + w k) % M = 0

private lemma two_wraps {a b : ℕ} (hm : 20*N < M) (ha : a < M) (hb : b < M)
    (h : (M-4*N+a+b) % M = 0) : a + b = 4*N ∨ a + b = M+4*N := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
  have h3 : k < 3 := by
    by_contra! hh
    have := Nat.mul_le_mul_left M hh
    omega
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> omega

theorem reject_iff (hn : n ≤ N) (hm : 20*N < M) (hp : 0 < N)
    (strict : Bool) (x y : Fin n → Bool) :
    ¬Accept M strict (token N M x y) (goal n d) ↔ ∀ i, x i = false ∨ y i = false := by
  constructor
  · intro h i
    by_contra! he
    have hx : x i = true := by simpa using he.1
    have hy : y i = true := by simpa using he.2
    apply h
    refine ⟨.inl i, .inr (.inl i), by simp [goal], ?_⟩
    simp only [goal,token,hx,hy,ite_true]
    rw [show M-4*N+(i.val+1)+(4*N-1-i.val) = M by omega, Nat.mod_self]
  · rintro hx ⟨j,k,_,e⟩
    have ht := two_wraps hm (range hn hm hp x y j) (range hn hm hp x y k) e
    clear e
    rcases j with i|i|i|i <;> rcases k with l|l|l|l <;>
      simp only [token] at ht <;> (try split_ifs at ht) <;> try omega
    all_goals
      have h : i.val = l.val := by omega
      have he : i = l := Fin.ext h
      subst l
      rcases hx i with e|e <;> simp_all

lemma quartic (h : 3 ≤ N) : 20*N < N^4 := by
  have h3 : 27 ≤ N^3 := le_trans (by decide : 27 ≤ 3^3) (Nat.pow_le_pow_left h _)
  rw [show N^4 = N^3*N from pow_succ N 3]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem reject_quartic (hn : 3 ≤ 2*n+1+d) (strict : Bool) (x y : Fin n → Bool) :
    let N := 2*n+1+d
    ¬Accept (N^4) strict (token N (N^4) x y) (goal n d) ↔ ∀ i, x i = false ∨ y i = false :=
  reject_iff (by omega) (quartic hn) (by omega) strict x y
end MatchPrice.Tags
