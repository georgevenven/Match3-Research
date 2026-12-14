import Regular
import ShiftGT
import Mathlib.Algebra.Polynomial.Roots

/-!
Choose a single field element for every output. The field may have
characteristic two. Distinct shifts contribute distinct polynomial degrees.
-/
noncomputable section
namespace Shift
open Finset DisjointCounts Polynomial
variable {n m : ℕ} [NeZero n] [NeZero m] {K : Type} [Field K]

def hit (x y : Bits n) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun s => x (i+s) = true ∧ y s = true

def poly (K : Type) [Field K] (x y : Bits n) (i : Fin n) : K[X] :=
  ∑ s ∈ hit x y i, X^s.val

omit [NeZero n] in
theorem poly_ne_iff (x y : Bits n) (i : Fin n) :
    poly K x y i ≠ 0 ↔ corr x y i := by
  constructor
  · intro hn
    by_contra h
    have he : hit x y i = ∅ := by
      ext s
      simp only [hit, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun hs => h ⟨s,hs⟩
    exact hn (by simp [poly,he])
  · rintro ⟨s,hx,hy⟩ hz
    have hs : s ∈ hit x y i := mem_filter.mpr ⟨mem_univ _,hx,hy⟩
    have hc : (poly K x y i).coeff s.val = 1 := by
      unfold poly
      rw [finset_sum_coeff]
      simp [coeff_X_pow, Fin.val_inj, hs]
    simp [hz] at hc

omit [NeZero n] in
theorem avoid_all [Fintype K] (hk : n * n < Fintype.card K) (x y : Bits n) :
    ∃ a : K, ∀ i, (poly K x y i).eval a ≠ 0 ↔ corr x y i := by
  classical
  let bad := fun i => (poly K x y i).roots.toFinset
  have hc (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : #(bad i) ≤ n := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun s _ => by simp
  have ht : #(univ.biUnion bad) < #(univ : Finset K) := by
    simpa using lt_of_le_of_lt (card_biUnion_le_card_mul univ bad n hc)
      (show #(univ : Finset (Fin n)) * n < Fintype.card K by simpa using hk)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨a,fun i => ?_⟩
  rw [← poly_ne_iff (K:=K)]
  constructor
  · intro h hz; simp [hz] at h
  · intro h hz
    exact ha (mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots h).mpr hz)⟩)

def idx (n : ℕ) [NeZero n] (g : ZMod m) : Fin n :=
  ⟨g.val % n, Nat.mod_lt _ (NeZero.pos n)⟩

def padX (K : Type) [Field K] (x : Bits n) (g : ZMod m) : K :=
  if x (idx n g) then 1 else 0

def padY (a : K) (y : Bits n) (g : ZMod m) : K :=
  ∑ s : Fin n, if g = -(s.val : ZMod m) then (if y s then a^s.val else 0) else 0

omit [NeZero m] in
theorem padY_local (h : 2*n ≤ m+1) (a : K) (y y' : Bits n) (g : ZMod m)
    (hy : y (idx n (-g)) = y' (idx n (-g))) :
    padY a y g = padY a y' g := by
  refine sum_congr rfl fun s _ => ?_
  by_cases hz : g = -(s.val : ZMod m)
  · have he : idx n (-g) = s := by
      apply Fin.ext
      rw [hz, neg_neg]
      simp [idx, ZMod.val_cast_of_lt (show s.val < m by omega), Nat.mod_eq_of_lt s.isLt]
    rw [he] at hy
    rw [hy]
  · rw [if_neg hz, if_neg hz]

/-- Rows of the first transform are reused. The same matrix applied a
third time at the negated output address implements the inverse up to m. -/
def raw (ψ : AddChar (ZMod m) K) (X Y : ZMod m → K) (t : ZMod m) : K :=
  applyMat (fourier ψ) (fun j => applyMat (fourier ψ) X j * applyMat (fourier ψ) Y j) (-t)

theorem char_sum (ψ : AddChar (ZMod m) K) (hp : ψ.IsPrimitive) (t : ZMod m) :
    (∑ j, ψ (t * j)) = if t = 0 then (m:K) else 0 := by
  by_cases ht : t = 0
  · simp [ht, AddChar.map_zero_eq_one, ZMod.card]
  · rw [if_neg ht]
    exact AddChar.sum_eq_zero_of_ne_one (hp ht)

theorem raw_eq (ψ : AddChar (ZMod m) K) (hp : ψ.IsPrimitive)
    (X Y : ZMod m → K) (t : ZMod m) :
    raw ψ X Y t = (m:K) * ∑ v, X (t-v) * Y v := by
  unfold raw applyMat fourier
  rw [mul_sum]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ u, (∑ j, ψ ((u+v-t)*j)) * (X u * Y v) := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [show (u+v-t)*j = -t*j + (j*u + j*v) by ring,
        AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      simp only [char_sum ψ hp, sub_eq_zero, ← eq_sub_iff_add_eq, ite_mul, zero_mul]
      simp

theorem raw_poly (h : 2*n ≤ m+1) (ψ : AddChar (ZMod m) K) (hp : ψ.IsPrimitive)
    (x y : Bits n) (a : K) (i : Fin n) :
    raw ψ (padX K x) (padY a y) i.val = (m:K) * (poly K x y i).eval a := by
  rw [raw_eq ψ hp]
  congr 1
  unfold padY poly hit
  rw [eval_finset_sum, sum_filter]
  simp only [mul_sum, mul_ite, mul_zero, eval_pow, eval_X]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have he : idx n ((i.val : ZMod m) - -(s.val : ZMod m)) = i+s := by
    apply Fin.ext
    rw [sub_neg_eq_add, ← Nat.cast_add]
    simp only [idx,ZMod.val_cast_of_lt (show i.val+s.val < m by omega),Fin.val_add]
  simp only [sum_ite_eq',mem_univ, if_true, padX, he]
  cases hx : x (i+s) <;> cases hy : y s <;> simp

end Shift
