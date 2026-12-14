import DisjointCounts

/-! Three inverse pairs per bit. On either side, a zero selects
a private replacement. Every input uses the same number of tags. -/
noncomputable section
namespace OrbitTags
open DisjointCounts Finset
variable {M n : ℕ}

abbrev Slot (n : ℕ) := Fin n ⊕ Fin n

def low (a : Bits n) (i : Fin n) := i.val + 1 + if a i then 0 else n
def high (b : Bits n) (i : Fin n) := i.val + 1 + if b i then 0 else 2*n

def val (M : ℕ) (a b : Bits n) : Slot n → ZMod M
  | .inl i => low a i
  | .inr i => -(high b i : ZMod M)

def region (M n : ℕ) : Finset (ZMod M) :=
  let t := (range (3*n)).image (fun i => (↑(i+1 : ℕ) : ZMod M))
  t ∪ t.image (fun z => -z)

theorem small (M n : ℕ) : #(region M n) ≤ 6*n := by
  let t := (range (3*n)).image (fun i => (↑(i+1 : ℕ) : ZMod M))
  have h : #t ≤ 3*n := card_image_le.trans_eq (card_range _)
  exact (card_union_le ..).trans ((Nat.add_le_add le_rfl card_image_le).trans (by
    change #t + #t ≤ _; omega))

theorem apart {v : ℕ} (hv : 0 < v) (ht : v < M) : (v : ZMod M) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ht,ZMod.val_zero] at this
  omega

theorem outside (h : 6*n < M) : 0 ∉ region M n := by
  let t := (range (3*n)).image (fun i => (↑(i+1 : ℕ) : ZMod M))
  have ht : 0 ∉ t := by
    intro hm
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    exact apart (Nat.succ_pos _) (by have := mem_range.mp hi; omega) he
  intro hm
  rcases mem_union.mp hm with e | e
  · exact ht e
  obtain ⟨i,hi,he⟩ := mem_image.mp e
  exact ht ((neg_eq_zero.mp he) ▸ hi)

theorem labels (a b : Bits n) (i : Fin n) :
    1 ≤ low a i ∧ low a i ≤ 3*n ∧ 1 ≤ high b i ∧ high b i ≤ 3*n := by
  unfold low high
  split_ifs <;> omega

theorem closed (z : ZMod M) (hz : z ∈ region M n) : -z ∈ region M n := by
  rcases mem_union.mp hz with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  rw [neg_neg]
  exact mem_union_left _ ht

theorem inside (M : ℕ) (a b : Bits n) (j : Slot n) : val M a b j ∈ region M n := by
  have inj (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 3*n) : (t : ZMod M) ∈ region M n := by
    exact mem_union_left _ (mem_image.mpr ⟨t-1,mem_range.mpr (by omega),
      congrArg Nat.cast (by omega)⟩)
  cases j with
  | inl i => exact inj _ (labels a b i).1 (labels a b i).2.1
  | inr i => exact closed _ (inj _ (labels a b i).2.2.1 (labels a b i).2.2.2)

theorem same {v w : ℕ} (hv : v < M) (hw : w < M) :
    (v : ZMod M) = (w : ZMod M) ↔ v = w := by
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt hv,ZMod.val_natCast_of_lt hw] at this

theorem disjoint {v w : ℕ} (hv : 1 ≤ v) (hw : v+w < M) :
    (v : ZMod M) + (w : ZMod M) ≠ 0 := by
  rw [← Nat.cast_add]
  exact apart (by omega) hw

theorem injective (h : 6*n < M) (a b : Bits n) : Function.Injective (val M a b) := by
  rintro (i|i) (j|j) he
  all_goals
    have hi := labels a b i
    have hj := labels a b j
    simp only [val] at he
  · have := (same (by omega : low a i < M) (by omega : low a j < M)).mp he
    have hij : i.val = j.val := by unfold low at *; split_ifs at * <;> omega
    rw [Fin.ext hij]
  · exact False.elim (disjoint hi.1 (by omega : low a i + high b j < M)
      (eq_neg_iff_add_eq_zero.mp he))
  · exact False.elim (disjoint hj.1 (by omega : low a j + high b i < M)
      (eq_neg_iff_add_eq_zero.mp he.symm))
  · have := (same (by omega : high b i < M) (by omega : high b j < M)).mp
      (neg_inj.mp he)
    have hij : i.val = j.val := by unfold high at *; split_ifs at * <;> omega
    rw [Fin.ext hij]

theorem mixed (h : 6*n < M) (a b : Bits n) (i j : Fin n) :
    val M a b (.inl i) + val M a b (.inr j) = 0 ↔ i = j ∧ a i = true ∧ b j = true := by
  have hi := labels a b i
  have hj := labels a b j
  rw [val,val,← sub_eq_add_neg,sub_eq_zero,
    same (by omega : low a i < M) (by omega : high b j < M), Fin.ext_iff]
  unfold low high
  cases a i <;> cases b j <;> simp <;> omega

theorem no_double (h : 6*n < M) (a b : Bits n) (j : Slot n) :
    val M a b j + val M a b j ≠ 0 := by
  cases j with
  | inl i =>
    have hi := labels a b i
    exact disjoint hi.1 (by omega : low a i + low a i < M)
  | inr i =>
    have hi := labels a b i
    rw [val,← neg_add,neg_ne_zero]
    exact disjoint hi.2.2.1 (by omega : high b i + high b i < M)

theorem intersects (h : 6*n < M) (a b : Bits n) :
    (∃ j k, val M a b j + val M a b k = 0) ↔ meets a b := by
  constructor
  · rintro ⟨i|i,j|j,he⟩
    all_goals
      have hi := labels a b i
      have hj := labels a b j
    · exact False.elim (disjoint hi.1 (by omega : low a i + low a j < M) he)
    · obtain ⟨rfl,ha,hb⟩ := (mixed h a b i j).mp he
      exact ⟨i,ha,hb⟩
    · obtain ⟨rfl,ha,hb⟩ := (mixed h a b j i).mp ((add_comm _ _).trans he)
      exact ⟨j,ha,hb⟩
    · rw [val,val,← neg_add,neg_eq_zero] at he
      exact False.elim (disjoint hi.2.2.1 (by omega : high b i + high b j < M) he)
  · rintro ⟨i,ha,hb⟩
    exact ⟨.inl i,.inr i,(mixed h a b i i).mpr ⟨rfl,ha,hb⟩⟩

end OrbitTags
