import OrbitFrame
import CountOracle

/-! In the hard family, the background contribution and both mixed
terms are input-independent. Only tag-tag matches can change. -/
noncomputable section
namespace OrbitCount
open Finset OrbitFrame OrbitTags DisjointCounts
variable {N M D n : ℕ}

def base (f : Frame N M D n) : Base f → ZMod M
  | .inl z => z.val
  | .inr _ => 0

def values (f : Frame N M D n) (a b : Bits n) : Place f → ZMod M :=
  Sum.elim (base f) (val M a b)

def term (f : Frame N M D n) (d : Bool) (a b : Bits n) (i j : Place f) : ℕ :=
  if (d = true → .inl (anchor f) ≠ i ∧ .inl (anchor f) ≠ j ∧ i ≠ j) ∧
    values f a b i + values f a b j = 0 then 1 else 0

def background (f : Frame N M D n) (d : Bool) : ℕ :=
  ∑ i : Base f, ∑ j : Base f, term f d (fun _ => false) (fun _ => false) (.inl i) (.inl j)

def total (f : Frame N M D n) (d : Bool) (a b : Bits n) :=
  ∑ i, ∑ j, term f d a b i j

def baseline (f : Frame N M D n) (d : Bool) : ℕ :=
  background f d + 2 * (2*n * f.offset)

theorem symm (f : Frame N M D n) (d : Bool) (a b : Bits n) (i j : Place f) :
    term f d a b i j = term f d a b j i := by
  unfold term
  rw [add_comm (values f a b i)]
  congr 1
  exact propext (and_congr_left fun _ => ⟨fun h hd => ⟨(h hd).2.1,(h hd).1,(h hd).2.2.symm⟩,
    fun h hd => ⟨(h hd).2.1,(h hd).1,(h hd).2.2.symm⟩⟩)

theorem opposite (f : Frame N M D n) (d : Bool) (a b : Bits n) (i : Slot n) :
    ∑ j : Base f, term f d a b (.inr i) (.inl j) = f.offset := by
  have hi := closed _ (inside M a b i)
  have hz : -val M a b i ≠ 0 := by
    intro he
    exact outside f.room (he ▸ hi)
  have he (j : Base f) : term f d a b (.inr i) (.inl j) =
      if base f j = -val M a b i then 1 else 0 := by
    have hh : values f a b (.inr i) + values f a b (.inl j) = 0 ↔
        base f j = -val M a b i := by rw [add_comm,← eq_neg_iff_add_eq_zero]; rfl
    unfold term
    simp only [hh]
    by_cases h : base f j = -val M a b i
    · have h' : anchor f ≠ j := by
        rintro rfl
        exact hz h.symm
      simp [h,h']
    · simp [h]
  simp_rw [he]
  rw [Fintype.sum_sum_type]
  have h1 : (∑ z : ↥f.fixed, if (z:ZMod M) = -val M a b i then 1 else (0:ℕ)) =
      f.offset := by
    rw [← Finset.sum_subtype f.fixed (fun _ => Iff.rfl)
      (fun z => if z = -val M a b i then 1 else (0:ℕ))]
    simpa using f.common _ hi
  have hh := Ne.symm hz
  simpa [base,hh] using h1

theorem unswitched (f : Frame N M D n) (d : Bool) (a b : Bits n) :
    (∑ i : Slot n, ∑ j : Base f, term f d a b (.inr i) (.inl j)) = 2*n * f.offset := by
  simp_rw [opposite]
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_sum,Fintype.card_fin,two_mul]

theorem split (f : Frame N M D n) (d : Bool) (a b : Bits n) :
    total f d a b = baseline f d +
      ∑ i : Slot n, ∑ j : Slot n, term f d a b (.inr i) (.inr j) := by
  have h (i j : Base f) : term f d a b (.inl i) (.inl j) =
      term f d (fun _ => false) (fun _ => false) (.inl i) (.inl j) := rfl
  have hu : (∑ i : Base f, ∑ j : Slot n, term f d a b (.inl i) (.inr j)) =
      2*n * f.offset := by
    rw [sum_comm,← unswitched f d a b]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => symm ..
  rw [total,Fintype.sum_sum_type]
  have hh (i : Place f) := Fintype.sum_sum_type (term f d a b i)
  simp only [hh,sum_add_distrib,hu,unswitched f d a b,h]
  unfold baseline background
  omega

theorem detect (f : Frame N M D n) (d : Bool) (a b : Bits n) :
    baseline f d < total f d a b ↔ meets a b := by
  rw [split,lt_add_iff_pos_right,← intersects f.room]
  simp only [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,true_and]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  have ht : values f a b (.inr i) + values f a b (.inr j) = val M a b i + val M a b j := rfl
  by_cases hv : val M a b i + val M a b j = 0
  · have hne : i ≠ j := by rintro rfl; exact no_double f.room a b i hv
    simp [term,ht,hv,hne]
  · simp [term,ht,hv]

end OrbitCount
