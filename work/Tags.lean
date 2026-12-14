import TagArithmetic
import DisjointCounts

/-!
A reduction for every d ≥ 2. Each present index i has the tag n+i in
[n,2n). On the low side put 1+d*(n+i), on the high side subtract
(d+1)+d*(n+i) from 1. All other tokens, including the target, equal 1.
-/
noncomputable section
namespace Tags
open Finset DisjointCounts
variable {n d N M : ℕ}

def flag (v : ℕ) := if v = 0 then 0 else 1

def valid (a : Bits n) (u : ℕ) := u = 0 ∨ ∃ i : Fin n, a i = true ∧ u = n+i.val

theorem valid_bound {a : Bits n} {u : ℕ} (hn : 1 ≤ n) (hu : valid a u) :
    u+1 ≤ 2*n := by
  rcases hu with rfl | ⟨i,_,rfl⟩ <;> omega

theorem total {a : Bits n} (hn : 1 ≤ n) (u : Fin d → ℕ) (hu : ∀ j, valid a (u j)) :
    (∑ j, u j) + d ≤ d*(2*n) := by
  have h := sum_le_sum (s:=univ) fun j _ => valid_bound hn (hu j)
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h

theorem one_high {b : Bits n} (v : Fin d → ℕ) (hv : ∀ j, valid b (v j))
    (hf : (∑ j, flag (v j)) = 1) :
    ∃ i : Fin n, b i = true ∧ (∑ j, v j) = n+i.val := by
  obtain ⟨j,hj,hne⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hf]; decide :
    (∑ j, flag (v j)) ≠ 0)
  have hvj : v j ≠ 0 := fun h => hne (by simp [flag,h])
  obtain ⟨i,hi,he⟩ := (hv j).resolve_left hvj
  refine ⟨i,hi,?_⟩
  rw [← he]
  apply sum_eq_single j _ (by simp)
  intro t _ ht
  have hsplit := add_sum_erase univ (fun s => flag (v s)) hj
  have hsmall := single_le_sum (f:=fun s => flag (v s)) (fun s _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ht,mem_univ t⟩ : t ∈ univ.erase j)
  dsimp only at hsplit hsmall
  rw [hf, show flag (v j) = 1 by simp [flag,hvj]] at hsplit
  by_contra hbad
  rw [show flag (v t) = 1 by simp [flag,hbad]] at hsmall
  omega

theorem low_index {a : Bits n} (u : Fin d → ℕ) (hu : ∀ j, valid a (u j))
    (i : Fin n) (he : (∑ j, u j) = n+i.val) : a i = true := by
  obtain ⟨j,hj,hne⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, u j) ≠ 0 by omega)
  obtain ⟨k,hk,hek⟩ := (hu j).resolve_left hne
  have hsplit := add_sum_erase univ u hj
  have hzero : (∑ t ∈ univ.erase j, u t) = 0 := by
    by_contra hbad
    obtain ⟨t,ht,hnt⟩ := exists_ne_zero_of_sum_ne_zero hbad
    obtain ⟨l,_,hel⟩ := (hu t).resolve_left hnt
    have hle := single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) ht
    omega
  have hk' : k = i := Fin.ext (by omega)
  rwa [← hk']

def token (M d u v : ℕ) : ZMod M := 1 + (d:ZMod M)*u - (d:ZMod M)*v - (d+1)*flag v

theorem sound {a b : Bits n} (hd : 2 ≤ d) (hn : 1 ≤ n) (hm : 2*d*d*n ≤ M)
    (u v : Fin d → ℕ) (hu : ∀ j, valid a (u j)) (hv : ∀ j, valid b (v j))
    (he : 1 + ∑ t, token M d (u t) (v t) = 0) : meets a b := by
  have hf : ∑ t, flag (v t) ≤ d := by
    have h := sum_le_sum (s:=univ) (fun t _ => show flag (v t) ≤ 1 by unfold flag; split <;> omega)
    simpa using h
  have h := TagArithmetic.force hd hm _ _ _ (total hn u hu) (total hn v hv) hf
  have he' : ((d:ZMod M)+1) + (d:ZMod M)*(∑ t, u t : ℕ) -
      (d:ZMod M)*(∑ t, v t : ℕ) - ((d:ZMod M)+1)*(∑ t, flag (v t) : ℕ) = 0 := by
    simp only [token, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at he
    push_cast
    linear_combination he
  obtain ⟨hone,heq⟩ := h he'
  obtain ⟨i,hi,hi'⟩ := one_high v hv hone
  exact ⟨i, low_index u hu i (heq.trans hi'), hi⟩

/-- Two special positions and the target itself fill the witness tuple. -/
theorem complete [NeZero N] (hd : 2 ≤ d) (x : Fin N → ZMod M) (ht : x 0 = 1)
    (l h : Fin N) (u : ℕ) (hu : u ≠ 0)
    (hl : x l = token M d u 0) (hh : x h = token M d 0 u) :
    ∃ j : Fin d → Fin N, x 0 + ∑ t, x (j t) = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
  refine ⟨Fin.cons l (Fin.cons h (fun _ : Fin k => (0 : Fin N))), ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [ht,hl,hh,token,flag,hu]
  ring

end Tags
