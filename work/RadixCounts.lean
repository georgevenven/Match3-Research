import BlockIndex
import RadixOrder

namespace RadixCounts

open Finset RadixOrder

def count (S : Finset ℕ) (A x k b : ℕ) :=
  #(S.filter (fun y => pref A y (k+1) = pref A x (k+1) ∧ digit A y k = b))

theorem rank {S : Finset ℕ} {A L x : ℕ} (ha : 0 < A) (hx : x < A^L)
    (hs : ∀ y ∈ S, y < A^L) :
    (∑ k ∈ range L, ∑ b ∈ range (digit A x k), count S A x k b) = BlockIndex.rank S x := by
  have hinner : ∀ k, (∑ b ∈ range (digit A x k), count S A x k b) =
      ∑ y ∈ S, if pref A y (k+1) = pref A x (k+1) ∧ digit A y k < digit A x k then 1 else 0 := by
    intro k
    simp only [count, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : pref A y (k+1) = pref A x (k+1)
    · simp [hp]
    · simp [hp]
  calc
    (∑ k ∈ range L, ∑ b ∈ range (digit A x k), count S A x k b)
        = ∑ k ∈ range L, ∑ y ∈ S,
            if pref A y (k+1) = pref A x (k+1) ∧ digit A y k < digit A x k then 1 else 0 := by
          exact Finset.sum_congr rfl fun k _ => hinner k
    _ = ∑ y ∈ S, ∑ k ∈ range L,
          if pref A y (k+1) = pref A x (k+1) ∧ digit A y k < digit A x k then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ y ∈ S, if y < x then 1 else 0 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          exact RadixOrder.rank ha hx (hs y hy)
    _ = BlockIndex.rank S x := by
          rw [BlockIndex.rank, Finset.card_filter]

theorem size {S : Finset ℕ} {A L x : ℕ} (ha : 0 < A) (hl : 0 < L) (hx : x < A^L)
    (hs : ∀ y ∈ S, y < A^L) :
    (∑ b ∈ range A, count S A x (L-1) b) = #S := by
  have hL : L - 1 + 1 = L := Nat.sub_add_cancel hl
  have hLx : pref A x L = 0 := Nat.div_eq_of_lt hx
  simp only [count, hL, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ y ∈ S, ∑ b ∈ range A, if pref A y L = pref A x L ∧ digit A y (L-1) = b then 1 else 0)
        = ∑ _y ∈ S, 1 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hLy : pref A y L = 0 := Nat.div_eq_of_lt (hs y hy)
          have hdy : digit A y (L-1) < A := Nat.mod_lt _ ha
          simp [hLy, hLx, hdy]
    _ = #S := by simp

end RadixCounts
