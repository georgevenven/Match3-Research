import CountOracle
import Multiplicity

noncomputable section
namespace ValuePairs
open Finset CountOracle Multiplicity

def weight (d : Bool) (M a b c nb nc : ℕ) :=
  if (a + b + c) % M = 0 then
    (if d then
      (nb - (if b = a then 1 else 0)) *
        (nc - (if c = a then 1 else 0) - (if c = b then 1 else 0))
    else nb * nc)
  else 0

theorem zero (d : Bool) (M a b c nb nc : ℕ) (h : nb = 0 ∨ nc = 0) :
    weight d M a b c nb nc = 0 := by
  rcases h with rfl | rfl <;> unfold weight <;> split_ifs <;> simp

private lemma card_erase_one {N : ℕ} (x : Fin N → ℕ) (i : Fin N) (v : ℕ) :
    #((univ.erase i).filter (fun t => x t = v)) = mult x v - (if v = x i then 1 else 0) := by
  have heq : (univ.erase i).filter (fun t => x t = v) = (univ.filter (fun t => x t = v)).erase i := by
    ext t
    simp [and_comm]
  rw [heq]
  by_cases h : v = x i
  · rw [if_pos h]
    have hi : i ∈ univ.filter (fun t => x t = v) := mem_filter.mpr ⟨mem_univ i, h.symm⟩
    have hcard := card_erase_add_one hi
    change #((univ.filter (fun t => x t = v)).erase i) + 1 = mult x v at hcard
    omega
  · rw [if_neg h, Nat.sub_zero, erase_eq_of_notMem]
    · rfl
    · intro hi
      exact h (mem_filter.mp hi).2.symm

private lemma card_erase_two {N : ℕ} (x : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j) (v : ℕ) :
    #(((univ.erase i).erase j).filter (fun t => x t = v)) =
      mult x v - (if v = x i then 1 else 0) - (if v = x j then 1 else 0) := by
  have h1 := card_erase_one x i v
  have heq :
      ((univ.erase i).erase j).filter (fun t => x t = v) =
        ((univ.erase i).filter (fun t => x t = v)).erase j := by
    ext t
    simp [and_comm, and_assoc]
  rw [heq]
  by_cases h : v = x j
  · rw [if_pos h]
    have hj : j ∈ (univ.erase i).filter (fun t => x t = v) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm, mem_univ j⟩, h.symm⟩
    have hcard := card_erase_add_one hj
    omega
  · rw [if_neg h, Nat.sub_zero, erase_eq_of_notMem]
    · exact h1
    · intro hj
      exact h (mem_filter.mp hj).2.symm

theorem counts {N : ℕ} (d : Bool) (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    (∑ b ∈ support x, ∑ c ∈ support x, weight d M (x i) b c (mult x b) (mult x c)) =
      spec (policy d) M x i := by
  symm
  unfold spec qty policy add
  dsimp only
  have hmaps : ∀ {s : Finset (Fin N)}, ∀ t ∈ s, x t ∈ support x := fun t _ =>
    mem_image_of_mem x (mem_univ t)
  cases d
  · trans (∑ j : Fin N, ∑ k : Fin N, if (x i + x j + x k) % M = 0 then 1 else 0)
    · refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      simp
    rw [← sum_fiberwise_of_maps_to (g := x) (t := support x) hmaps]
    refine sum_congr rfl fun b _ => ?_
    have hinner :
        (∑ j ∈ univ.filter (fun j => x j = b),
          ∑ k : Fin N, if (x i + x j + x k) % M = 0 then 1 else 0) =
          ∑ _j ∈ univ.filter (fun j => x j = b),
            ∑ c ∈ support x, mult x c * (if (x i + b + c) % M = 0 then 1 else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [(mem_filter.mp hj).2]
      rw [← sum_fiberwise_of_maps_to (g := x) (t := support x) hmaps]
      refine sum_congr rfl fun c _ => ?_
      have hk :
          (∑ k ∈ univ.filter (fun k => x k = c), if (x i + b + x k) % M = 0 then 1 else 0) =
            ∑ _k ∈ univ.filter (fun k => x k = c), if (x i + b + c) % M = 0 then 1 else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [(mem_filter.mp hk).2]
      rw [hk, sum_const, smul_eq_mul]
      rfl
    rw [hinner, sum_const, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : (x i + b + c) % M = 0 <;> simp [weight, mult, h]
  · trans (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
        if (x i + x j + x k) % M = 0 then 1 else 0)
    · rw [← sum_subset (erase_subset i univ)]
      · refine sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (mem_erase.mp hj).1.symm
        rw [← sum_subset (subset_univ ((univ.erase i).erase j))]
        · refine sum_congr rfl fun k hk => ?_
          have hkj : j ≠ k := (mem_erase.mp hk).1.symm
          have hki : i ≠ k := (mem_erase.mp (mem_erase.mp hk).2).1.symm
          simp [hij, hki, hkj]
        · intro k _ hk
          have hnot : ¬ (i ≠ k ∧ j ≠ k) := by
            intro h
            exact hk (mem_erase.mpr ⟨h.2.symm, mem_erase.mpr ⟨h.1.symm, mem_univ k⟩⟩)
          rw [if_neg]
          intro h
          exact hnot ⟨(h.1 rfl).2.1, (h.1 rfl).2.2⟩
      · intro j _ hj
        have hji : j = i := by
          by_contra h
          exact hj (mem_erase.mpr ⟨h, mem_univ j⟩)
        subst hji
        refine sum_eq_zero fun k _ => ?_
        simp
    rw [← sum_fiberwise_of_maps_to (g := x) (t := support x) hmaps]
    refine sum_congr rfl fun b _ => ?_
    have hinner :
        (∑ j ∈ (univ.erase i).filter (fun j => x j = b),
          ∑ k ∈ (univ.erase i).erase j, if (x i + x j + x k) % M = 0 then 1 else 0) =
          ∑ _j ∈ (univ.erase i).filter (fun j => x j = b),
            ∑ c ∈ support x,
              (mult x c - (if c = x i then 1 else 0) - (if c = b then 1 else 0)) *
                (if (x i + b + c) % M = 0 then 1 else 0) := by
      refine sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (mem_erase.mp (mem_filter.mp hj).1).1.symm
      have hjb : x j = b := (mem_filter.mp hj).2
      rw [hjb, ← sum_fiberwise_of_maps_to (g := x) (t := support x) hmaps]
      refine sum_congr rfl fun c _ => ?_
      have hk :
          (∑ k ∈ ((univ.erase i).erase j).filter (fun k => x k = c),
            if (x i + b + x k) % M = 0 then 1 else 0) =
            ∑ _k ∈ ((univ.erase i).erase j).filter (fun k => x k = c),
              if (x i + b + c) % M = 0 then 1 else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [(mem_filter.mp hk).2]
      rw [hk, sum_const, smul_eq_mul, card_erase_two x hij c, hjb]
    rw [hinner, sum_const, smul_eq_mul, card_erase_one x i b, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : (x i + b + c) % M = 0 <;> simp [weight, h]

end ValuePairs
