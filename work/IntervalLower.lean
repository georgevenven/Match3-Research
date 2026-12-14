import IntervalTags
import IntervalBudget
import Anchored

/-!
Growing-order lower bound with the target chosen by the reduction.
For M>N and N at least 8d(d+1), the bound improves from an inverse
quadratic to an inverse linear dependence on d=k-1. For larger M the
explicit encoding can carry nearly N/2 bits.
-/
noncomputable section
namespace IntervalLower
open DisjointCounts IntervalTags Anchored RealLower DistinctIdentity
variable {N M H m p n d w t : ℕ} [NeZero N]

def ordered (A : Family N M H m) (d : ℕ) : Prop :=
  ∀ x : Fin N → ZMod M, answers A x ↔ ∃ j : Fin d → Fin N, x 0 + ∑ i, x (j i) = 0

def distinct (A : Family N M H m) (d : ℕ) : Prop :=
  ∀ x : Fin N → ZMod M, answers A x ↔ matchAt x d 0

theorem lower (hd : 2 ≤ d) (hw : w = (d+1)*t) (hn : n < w)
    (hN : 2*n+d ≤ N+1) (hm : 4*d*w < M) (A : Family N M H m)
    (hb : bits A p) (hs : ordered A d ∨ distinct A d) :
    n ≤ 256*(H*m*p) := by
  let left := fun (a : Bits n) (j : Fin N) => anchor M t + place N 0 (lo w) a j
  let right := fun (a : Bits n) (j : Fin N) => anchor M t + place N n (hi w) a j
  let S := KLower.side N n
  have he (a b : Bits n) : assemble S left right a b = xs N M w t a b := by
    funext j
    unfold assemble xs delta S left right
    simp only [assemble]
    split <;> rfl
  refine reduction A hb (anchor M t) S left right (fun a b => by rw [he,target]) ?_
  intro a b
  rw [he]
  constructor
  · intro ha
    have hh : ∃ j : Fin d → Fin N, xs N M w t a b 0 + ∑ i, xs N M w t a b (j i) = 0 := by
      rcases hs with h|h
      · exact (h _).mp ha
      · exact DistinctLower.forget _ _ ((h _).mp ha)
    exact hh.elim (sound hd hw hn hm a b)
  · intro ha
    have hh := IntervalTags.complete (M:=M) hd hw hn hN a b ha
    rcases hs with h|h
    · exact (h _).mpr (DistinctLower.forget _ _ hh)
    · exact (h _).mpr hh

theorem linear (hd : 2 ≤ d) (hN : 8*d*(d+1) ≤ N) (hm : N < M)
    (A : Family N M H m) (hb : bits A p) (hs : ordered A d ∨ distinct A d) :
    N ≤ 4096*d*(H*m*p) := by
  obtain ⟨t,w,n,hw,_,hn,hm',hN',hn'⟩ := IntervalBudget.choose hd hN
  have h := lower hd hw hn hN' (hm'.trans_lt hm) A hb hs
  exact hn'.trans ((Nat.mul_le_mul_left _ h).trans_eq (by ring))

end IntervalLower
