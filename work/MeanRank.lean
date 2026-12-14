import MeanOps

/-!
All radix levels are queried in parallel. The descent through those
answers is local. A second copy of the unweighted histogram, sharing the
scores of the weighted version, supplies the parent sizes for layer two.
-/
noncomputable section
namespace MeanRank
open Finset Multiplicity RadixOrder SparseRank FourierLayer MeanOps
variable {N L A H : ℕ}

def key (A : ℕ) (x : Fin N → ℕ) (u : ℕ) (j : Fin N) := pref A (x j) u

def freq (A : ℕ) (x : Fin N → ℕ) (i : Fin N) (k : ℕ) :=
  population (key A x k i) (key A x k)

theorem freq_sum (A : ℕ) (x : Fin N → ℕ) (i : Fin N) (k : ℕ) :
    freq A x i k = ∑ j, if pref A (x i) k = pref A (x j) k then 1 else 0 := by
  simp [freq,population,ExactGather.selected,key,live]

def descend (mode : Mode) (L A H : ℕ) (x : Fin N → ℕ) (i : Fin N) (z : ℕ) : ℕ → ℕ
  | 0 => N
  | s+1 =>
    let u := H-(s+1)
    let b := digit A z u
    let parent := key A x (u+1)
    sumAt mode L (parent i) parent (fun j => if digit A (x j) u = b then 1 else 0)
      (descend mode L A H x i z s)

theorem descend_eq (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (ha : 0 < A)
    (x : Fin N → ℕ) (hx : ∀ i, x i < A^H) (i : Fin N) (s : ℕ) (hs : s ≤ H) :
    descend mode L A H x i (x i) s = freq A x i (H-s) := by
  induction s with
  | zero =>
    rw [descend,freq_sum,Nat.sub_zero]
    simp [pref,Nat.div_eq_of_lt (hx _)]
  | succ s ih =>
    let u := H-(s+1)
    have ht : H-s = u+1 := by unfold u; omega
    have hi := ih (by omega)
    rw [ht] at hi
    let parent := key A x (u+1)
    let v := fun j => if digit A (x j) u = digit A (x i) u then 1 else (0:ℕ)
    have hv : ∀ j, v j ≤ 2^L := fun j => by
      unfold v; split <;> first | exact Nat.one_le_pow _ _ (by decide) | omega
    change sumAt mode L (parent i) parent v (descend mode L A H x i (x i) s) = freq A x i u
    rw [hi,freq,sum_eq mode hl hn _ _ _ ⟨i,rfl⟩ hv,
      collect_eq hl hn _ _ _ ⟨i,rfl⟩,freq_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [child ha (x j) (x i) u,v,parent,key,ite_and,eq_comm]

def first (mode : Mode) (L A H : ℕ) (x : Fin N → ℕ) (i : Fin N) : Input :=
  let t := copy mode L x x i
  ⟨t,descend mode L A H x i t H⟩

theorem first_eq (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (ha : 0 < A)
    (x : Fin N → ℕ) (hx : ∀ i, x i < A^H) (hb : ∀ i, x i ≤ 2^L) :
    first mode L A H x = counted x := by
  funext i
  unfold first
  dsimp only
  rw [copy_eq mode hl hn _ _ i hb (fun _ h => h.symm),descend_eq mode hl hn ha x hx i _ le_rfl,
    Nat.sub_self]
  simp [counted,freq,population,ExactGather.selected,key,pref,live,mult,eq_comm]

def hist (mode : Mode) (L A H : ℕ) (w : Fin N → Input) (i : Fin N) (z u b : ℕ) :=
  let x := fun j => (w j).tok
  let parent := key A x (u+1)
  let v := fun j => if digit A (x j) u = b then (N+1)/(w j).copies else 0
  let c := descend mode L A H x i z (H-(u+1))
  IntegerHistogram.decode (N+1) (sumAt mode L (parent i) parent v c)

theorem hist_eq (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (ha : 0 < A)
    (x : Fin N → ℕ) (hx : ∀ i, x i < A^H) (i : Fin N) (u b : ℕ) (hu : u < H) :
    hist mode L A H (counted x) i (x i) u b = histogram L A (counted x) i u b := by
  let parent := key A x (u+1)
  let v := fun j => if digit A (x j) u = b then (N+1)/(counted x j).copies else 0
  have hv : ∀ j, v j ≤ 2^L := fun j => by
    unfold v; split
    · exact (Nat.div_le_self _ _).trans hn
    · omega
  have hc := descend_eq mode hl (show N ≤ 2^L by omega) ha x hx i (H-(u+1)) (by omega)
  rw [show H-(H-(u+1)) = u+1 by omega] at hc
  change IntegerHistogram.decode (N+1) (sumAt mode L (parent i) parent v
    (descend mode L A H x i (x i) (H-(u+1)))) = _
  rw [hc,freq,sum_eq mode hl (by omega) _ _ _ ⟨i,rfl⟩ hv]
  rfl

def second (mode : Mode) (L A H : ℕ) (w : Fin N → Input) (i : Fin N) : State :=
  let k := fun j => (w j).tok
  let x := copy mode L k k i
  let f := hist mode L A H w i x
  ⟨x,∑ j ∈ range H, ∑ b ∈ range (digit A x j), f j b, ∑ b ∈ range A, f (H-1) b⟩

def rows (mode : Mode) (L A H : ℕ) (x : Fin N → ℕ) :=
  second mode L A H (first mode L A H x)

theorem rows_eq (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (ha : 0 < A) (hh : 0 < H)
    (x : Fin N → ℕ) (hx : ∀ i, x i < A^H) (hb : ∀ i, x i ≤ 2^L) :
    rows mode L A H x = ranked x := by
  have hN : N ≤ 2^L := by omega
  rw [rows,first_eq mode hl hN ha x hx hb,← SparseRank.rows_eq hl hN ha hh x hx,
    SparseRank.rows,SparseRank.first_eq hl hN]
  funext i
  unfold second SparseRank.second
  dsimp only
  rw [show (fun j => (counted x j).tok) = x from rfl,copy_eq mode hl hN x x i hb (fun _ h => h.symm),
    keep_eq hl hN x x i (fun _ h => h.symm)]
  congr 1
  · exact sum_congr rfl fun u hu => sum_congr rfl fun b _ =>
      hist_eq mode hl hn ha x hx i u b (mem_range.mp hu)
  · exact sum_congr rfl fun b _ => hist_eq mode hl hn ha x hx i (H-1) b (by omega)

end MeanRank
