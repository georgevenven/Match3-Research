import KLower
import DistinctMatch

/-!
The lower bound survives the ban on index reuse. A positive instance
has one tag from each side and d-2 fresh padding positions. A negative
instance admits no witness even if repeats are allowed.
-/
noncomputable section
namespace DistinctLower
open Finset DisjointCounts Tags KLower DistinctIdentity
variable {N M H m p n d : ℕ}

theorem forget (x : Fin N → ZMod M) (i : Fin N) (h : matchAt x d i) :
    ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0 := by
  obtain ⟨s,hs,_,he⟩ := h
  let e := (equivFinOfCardEq hs).symm
  have hsum := e.sum_comp (fun j : ↥s => x j.val)
  refine ⟨fun t => (e t).val, ?_⟩
  have hsum' : ∑ t, x (e t).val = ∑ j ∈ s, x j := hsum.trans (sum_attach s x)
  rwa [hsum']

theorem padding (a b : Bits n) (j : Fin N) (hj : 2*n < j.val) :
    xs N M d a b j = 1 := by
  rw [entry]
  have h2 : ¬(n < j.val ∧ j.val - n - 1 < n) := by omega
  simp [token, tag, flag, h2, show ¬(0 < j.val ∧ j.val - 1 < n) by omega]

theorem correct [NeZero N] (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hN : 2*n+d ≤ N+1) (hm : 2*d*d*n ≤ M) (a b : Bits n) :
    matchAt (xs N M d a b) d 0 ↔ meets a b := by
  constructor
  · intro h
    exact (KLower.correct hd hn (by omega) hm a b).mp (forget _ _ h)
  · rintro ⟨i,ha,hb⟩
    let l : Fin N := ⟨0+1+i.val,by omega⟩
    let r : Fin N := ⟨n+1+i.val,by omega⟩
    let q : Fin N := ⟨2*n,by omega⟩
    have hl : l.val ≤ n := by dsimp [l]; omega
    have hr : ¬ r.val ≤ n := by dsimp [r]; omega
    have hq : r.val ≤ q.val := by dsimp [q,r]; omega
    have hlr : l ≠ r := by omega
    have h0l : (0:Fin N) ≠ l := by intro he; have he' := congrArg Fin.val he; simp [l] at he'; omega
    have h0r : (0:Fin N) ≠ r := by intro he; have hh := congrArg Fin.val he; rw [Fin.val_zero] at hh; omega
    have hdl : d-2 ≤ #(Ioi q) := by rw [Fin.card_Ioi]; dsimp [q]; omega
    obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr hdl
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    have hgt (j) (hj : j ∈ s) : 2*n < j.val := (show q < j from mem_Ioi.mp (hsub hj))
    have hs0 : (0:Fin N) ∉ s := by intro h; have ht := hgt _ h; rw [Fin.val_zero] at ht; omega
    have hsl : l ∉ s := by intro h; have := hgt _ h; omega
    have hsr : r ∉ s := by intro h; have := hgt _ h; dsimp [q] at hq; omega
    have hsi : l ∉ insert r s := by simp [hlr,hsl]
    have hpad : ∑ j ∈ s, xs N M d a b j = (↑(d-2:ℕ) : ZMod M) := by
      rw [sum_congr rfl (fun j hj => padding a b j (hgt j hj)),sum_const,hcard]
      simp
    have hlow : xs N M d a b l = token M d (n+i.val) 0 := by
      simp only [xs,RealLower.assemble,side,mem_filter,mem_univ,true_and,if_pos hl,low]
      rw [show tag a 0 l.val = n+i.val from hit a 0 i ha]
    have hhigh : xs N M d a b r = token M d 0 (n+i.val) := by
      simp only [xs,RealLower.assemble,side,mem_filter,mem_univ,true_and,if_neg hr,high]
      rw [show tag b n r.val = n+i.val from hit b n i hb]
    refine ⟨insert l (insert r s), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hsi,card_insert_of_notMem hsr,hcard]; omega
    · simp [h0l,h0r,hs0]
    · rw [sum_insert hsi,sum_insert hsr,KLower.target,hlow,hhigh,hpad,Nat.cast_sub hd]
      simp [token,flag,show n ≠ 0 by omega]; ring

def Solves [NeZero N] (L : Visible.Layer N M H m) (d : ℕ) : Prop :=
  ∀ x : Fin N → ZMod M, x 0 = 1 → (L.answers x ↔ matchAt x d 0)

theorem lower [NeZero N] (hd : 2 ≤ d) (hN : 2*n+d ≤ N+1) (hm : 2*d*d*n ≤ M)
    (L : Visible.Layer N M H m) (hb : L.bits p) (hs : Solves L d) :
    n ≤ 256 * (H*m*p) := by
  by_cases hn : 1 ≤ n
  · exact Visible.reduction L hb (KLower.side N n) (low N M d) (high N M d) (KLower.target N M d)
      (fun a b => (hs _ (KLower.target N M d a b)).trans (correct hd hn hN hm a b))
  · omega

theorem linear [NeZero N] (hd : 2 ≤ d) (hN : 4*d*d ≤ N) (hm : N < M)
    (L : Visible.Layer N M H m) (hb : L.bits p) (hs : Solves L d) :
    N ≤ 1024*d*d*(H*m*p) := by
  let n := (N-1)/(2*d*d)
  have hp : 0 < 2*d*d := by positivity
  have hu : 2*d*d*n ≤ N-1 := Nat.mul_div_le _ _
  have hlo : N-1 < 2*d*d*(n+1) := Nat.lt_mul_div_succ _ hp
  have hN' : 2*n+d ≤ N+1 := by
    have hq : 4*n ≤ 2*d*d*n := Nat.mul_le_mul_right n (by nlinarith)
    have hl : 2*d ≤ N := by nlinarith
    omega
  have hh := lower hd hN' (hu.trans (by omega)) L hb hs
  have hmul := Nat.mul_le_mul_left (2*d*d) hh
  nlinarith only [hlo,hmul,hN,show N ≤ N-1+1 by omega]

end DistinctLower
