import Visible
import Tags

/-!
For every order k=d+1 ≥ 3 the one-layer lower bound is linear in N for
fixed k. Quantitatively, a disjointness problem of size n embeds whenever
2n+1 ≤ N and 2d²n ≤ M. No restriction on the internal real arithmetic.
-/
noncomputable section
namespace KLower
open Finset DisjointCounts RealLower Visible Tags

variable {N M H m p n d : ℕ}

def tag (a : Bits n) (base j : ℕ) : ℕ :=
  if h : base < j ∧ j-base-1 < n then
    if a ⟨j-base-1,h.2⟩ then n+(j-base-1) else 0
  else 0

theorem good (a : Bits n) (base j : ℕ) : valid a (tag a base j) := by
  unfold tag
  split_ifs with h ha
  · exact Or.inr ⟨⟨_,h.2⟩,ha,rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem hit (a : Bits n) (base : ℕ) (i : Fin n) (hi : a i = true) :
    tag a base (base+1+i.val) = n+i.val := by
  have he : base+1+i.val-base-1 = i.val := by omega
  simp [tag,he,show base < base+1+i.val by omega,i.isLt,hi]

def side (N n : ℕ) : Finset (Fin N) := univ.filter (fun j => j.val ≤ n)
def low (N M d : ℕ) (a : Bits n) (j : Fin N) := token M d (tag a 0 j.val) 0
def high (N M d : ℕ) (b : Bits n) (j : Fin N) := token M d 0 (tag b n j.val)
def xs (N M d : ℕ) (a b : Bits n) : Fin N → ZMod M :=
  assemble (side N n) (low N M d) (high N M d) a b

theorem target (N M d : ℕ) [NeZero N] (a b : Bits n) :
    xs N M d a b 0 = 1 := by
  simp [xs, assemble, side, low, token, tag, flag]

theorem entry (a b : Bits n) (j : Fin N) :
    xs N M d a b j = token M d (tag a 0 j.val) (tag b n j.val) := by
  by_cases hj : j.val ≤ n
  · have he : tag b n j.val = 0 := by simp [tag,not_lt.mpr hj]
    simp [he,xs,assemble,side,low,hj]
  · have he : tag a 0 j.val = 0 := by
      have hb : ¬(0 < j.val ∧ j.val-0-1 < n) := by omega
      simp only [tag,dif_neg hb]
    simp [he,xs,assemble,side,high,hj]

theorem correct [NeZero N] (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hN : 2*n+1 ≤ N) (hm : 2*d*d*n ≤ M) (a b : Bits n) :
    (∃ j : Fin d → Fin N, xs N M d a b 0 + ∑ t, xs N M d a b (j t) = 0) ↔ meets a b := by
  constructor
  · rintro ⟨j,hj⟩
    rw [target] at hj
    simp_rw [entry] at hj
    exact sound hd hn hm _ _ (fun t => good a 0 (j t).val) (fun t => good b n (j t).val) hj
  · rintro ⟨i,ha,hb⟩
    let l : Fin N := ⟨0+1+i.val,by omega⟩
    let h : Fin N := ⟨n+1+i.val,by omega⟩
    apply Tags.complete hd _ (target N M d a b) l h (n+i.val) (by omega)
    · have hl : l.val ≤ n := by dsimp [l]; omega
      simp only [xs,assemble,side,mem_filter,mem_univ,true_and,if_pos hl,low]
      rw [show tag a 0 l.val = n+i.val from hit a 0 i ha]
    · have hh : ¬ h.val ≤ n := by dsimp [h]; omega
      simp only [xs,assemble,side,mem_filter,mem_univ,true_and,if_neg hh,high]
      rw [show tag b n h.val = n+i.val from hit b n i hb]

def Solves [NeZero N] (L : Layer N M H m) (d : ℕ) : Prop :=
  ∀ x : Fin N → ZMod M, x 0 = 1 →
    (L.answers x ↔ ∃ j : Fin d → Fin N, x 0 + ∑ t, x (j t) = 0)

theorem lower [NeZero N] (hd : 2 ≤ d) (hN : 2*n+1 ≤ N) (hm : 2*d*d*n ≤ M)
    (L : Layer N M H m) (hb : L.bits p) (hs : Solves L d) :
    n ≤ 256 * (H*m*p) := by
  by_cases hn : 1 ≤ n
  · exact Visible.reduction L hb (side N n) (low N M d) (high N M d) (target N M d)
      (fun a b => (hs _ (target N M d a b)).trans (correct hd hn hN hm a b))
  · omega

theorem linear [NeZero N] (hd : 2 ≤ d) (hN : 4*d*d ≤ N) (hm : N < M)
    (L : Layer N M H m) (hb : L.bits p) (hs : Solves L d) :
    N ≤ 1024*d*d*(H*m*p) := by
  let n := (N-1)/(2*d*d)
  have hp : 0 < 2*d*d := by positivity
  have hu : 2*d*d*n ≤ N-1 := Nat.mul_div_le _ _
  have hlo : N-1 < 2*d*d*(n+1) := Nat.lt_mul_div_succ _ hp
  have hN' : 2*n+1 ≤ N := by
    have hpos := NeZero.pos N
    have hq : 2*n ≤ 2*d*d*n := Nat.mul_le_mul_right n (by nlinarith)
    omega
  have hh := lower hd hN' (hu.trans (by omega)) L hb hs
  have hmul := Nat.mul_le_mul_left (2*d*d) hh
  nlinarith only [hlo,hmul,hN,show N ≤ N-1+1 by omega]

end KLower
