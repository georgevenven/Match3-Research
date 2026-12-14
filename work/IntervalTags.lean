import IntervalPair
import DistinctLower

/-!
A second encoding for growing order. All rows start at a common
anchor -6t, including the target. The nonzero increments lie strictly
between 2w and 4w, where w=(d+1)t. To reach 6w, precisely two must be
chosen. The reduction is simultaneously sound for both counting rules.
-/
noncomputable section
namespace IntervalTags
open Finset DisjointCounts RealLower DistinctIdentity
variable {N M n d w t : ℕ}

def lo (w : ℕ) (i : Fin n) := 2*w+(i.val+1)
def hi (w : ℕ) (i : Fin n) := 4*w-(i.val+1)

def place (N base : ℕ) (f : Fin n → ℕ) (a : Bits n) (j : Fin N) :=
  if h : base < j.val ∧ j.val-base-1 < n then
    if a ⟨j.val-base-1,h.2⟩ then f ⟨j.val-base-1,h.2⟩ else 0
  else 0

def delta (N w : ℕ) (a b : Bits n) := assemble (KLower.side N n)
  (place N 0 (lo w)) (place N n (hi w)) a b

def anchor (M t : ℕ) : ZMod M := -6*(t:ZMod M)

def xs (N M w t : ℕ) (a b : Bits n) (j : Fin N) : ZMod M :=
  anchor M t + delta N w a b j

theorem place_cases (N base : ℕ) (f : Fin n → ℕ) (a : Bits n) (j : Fin N) :
    place N base f a j = 0 ∨ ∃ i : Fin n, a i = true ∧ place N base f a j = f i := by
  unfold place
  split_ifs with h h'
  · exact Or.inr ⟨_,h',rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem place_hit (N base : ℕ) (f : Fin n → ℕ) (a : Bits n) (j : Fin N) (i : Fin n)
    (hj : j.val = base+1+i.val) (ha : a i = true) : place N base f a j = f i := by
  unfold place
  rw [dif_pos (show base < j.val ∧ j.val-base-1 < n by omega)]
  have he : (⟨j.val-base-1,show j.val-base-1 < n by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
  simp only [he,ha,if_true]

theorem fields (a b : Bits n) (j : Fin N) :
    delta N w a b j = 0 ∨ (∃ i, a i = true ∧ delta N w a b j = lo w i) ∨
      ∃ i, b i = true ∧ delta N w a b j = hi w i := by
  unfold delta assemble
  split
  · exact (place_cases _ _ _ _ _).imp_right Or.inl
  · exact (place_cases _ _ _ _ _).imp_right Or.inr

theorem valid (hn : n < w) (a b : Bits n) (j : Fin N) :
    delta N w a b j = 0 ∨ (2*w < delta N w a b j ∧ delta N w a b j < 3*w) ∨
      (3*w < delta N w a b j ∧ delta N w a b j < 4*w) := by
  rcases fields (w:=w) a b j with h | ⟨i,_,h⟩ | ⟨i,_,h⟩
  · exact Or.inl h
  · unfold lo at h; omega
  · unfold hi at h; omega

theorem target (N M w t : ℕ) [NeZero N] (a b : Bits n) :
    xs N M w t a b 0 = anchor M t := by
  simp [xs,delta,assemble,KLower.side,place]

theorem padding (a b : Bits n) (j : Fin N) (hj : 2*n < j.val) :
    xs N M w t a b j = anchor M t := by
  simp [xs,delta,assemble,KLower.side,place, show ¬j.val ≤ n by omega,
    show ¬(n < j.val ∧ j.val-n-1 < n) by omega]

theorem sound [NeZero N] (hd : 2 ≤ d) (hw : w = (d+1)*t) (hn : n < w)
    (hm : 4*d*w < M) (a b : Bits n) (j : Fin d → Fin N)
    (he : xs N M w t a b 0 + ∑ i, xs N M w t a b (j i) = 0) : meets a b := by
  let u := fun i => delta N w a b (j i)
  have hu := fun i => valid hn a b (j i)
  have hsum : ((∑ i, u i : ℕ) : ZMod M) = ((6*w : ℕ) : ZMod M) := by
    rw [target] at he
    change anchor M t + ∑ i, (anchor M t + (u i : ZMod M)) = 0 at he
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    unfold anchor at he
    rw [hw]
    push_cast
    linear_combination he
  have hu' : ∑ i, u i ≤ 4*d*w := by
    calc
      _ ≤ ∑ _ : Fin d, 4*w := sum_le_sum (fun i _ => by
        have hh := hu i
        change u i = 0 ∨ (2*w < u i ∧ u i < 3*w) ∨ (3*w < u i ∧ u i < 4*w) at hh
        omega)
      _ = _ := by simp; ring
  have hw' : 6*w ≤ 4*d*w := Nat.mul_le_mul_right _ (by omega)
  have heq : ∑ i, u i = 6*w := TagArithmetic.lift_eq hsum (by omega) (by omega)
  obtain ⟨l,r,hl,hl',hr,hr',hs⟩ := IntervalPair.force (by omega) u hu heq
  unfold u at hl hl' hr hr' hs
  have ha : ∃ i, a i = true ∧ delta N w a b (j l) = lo w i := by
    rcases fields (w:=w) a b (j l) with h | h | ⟨i,_,h⟩
    · omega
    · exact h
    · unfold hi at h; omega
  have hb : ∃ i, b i = true ∧ delta N w a b (j r) = hi w i := by
    rcases fields (w:=w) a b (j r) with h | ⟨i,_,h⟩ | h
    · omega
    · unfold lo at h; omega
    · exact h
  obtain ⟨i,hai,hi'⟩ := ha
  obtain ⟨k,hbk,hk'⟩ := hb
  unfold lo at hi'
  unfold hi at hk'
  have hek : k = i := Fin.ext (by omega)
  exact ⟨i,hai,hek ▸ hbk⟩

theorem complete [NeZero N] (hd : 2 ≤ d) (hw : w = (d+1)*t) (hn : n < w)
    (hN : 2*n+d ≤ N+1) (a b : Bits n) (hm : meets a b) :
    matchAt (xs N M w t a b) d 0 := by
  obtain ⟨i,ha,hb⟩ := hm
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
  have hpad : ∑ j ∈ s, xs N M w t a b j = ↑(d-2:ℕ)*anchor M t := by
    rw [sum_congr rfl (fun j hj => padding a b j (hgt j hj)),sum_const,hcard,nsmul_eq_mul]
  have hlow : delta N w a b l = lo w i := by
    simp only [delta,assemble,KLower.side,mem_filter,mem_univ,true_and,if_pos hl]
    exact place_hit _ _ _ _ _ _ rfl ha
  have hhigh : delta N w a b r = hi w i := by
    simp only [delta,assemble,KLower.side,mem_filter,mem_univ,true_and,if_neg hr]
    exact place_hit _ _ _ _ _ _ rfl hb
  have heq : (lo w i : ZMod M) + (hi w i : ZMod M) = ((6*w : ℕ) : ZMod M) := by
    rw [← Nat.cast_add,show lo w i + hi w i = 6*w by unfold lo hi; omega]
  refine ⟨insert l (insert r s), ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hsi,card_insert_of_notMem hsr,hcard]; omega
  · simp [h0l,h0r,hs0]
  · rw [sum_insert hsi,sum_insert hsr,target,hpad,Nat.cast_sub hd]
    simp only [xs,hlow,hhigh,anchor]
    have hwe : (w : ZMod M) = (d+1)*(t:ZMod M) := by rw [hw]; push_cast; rfl
    rw [Nat.cast_mul,hwe] at heq
    push_cast at heq ⊢
    linear_combination heq

end IntervalTags
