import Anchors
/-!
The left side of an interaction can now be an arbitrary function of the
entire left list. Only the right side must be additive. Both sides may also
contribute arbitrary terms that cancel on rectangles.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags
variable {n L d : ℕ} {strict : Bool} {P Q : Response n L} {θ : Edge n → ℝ}

abbrev Coef (n L : ℕ) := ListOf n L → Edge n → Edge n → ℝ

def addRight (K : Coef n L) : Response n L :=
  fun X Y z => readSum (fun y => K X y z) Y

def Acts (P : Response n L) (K : Coef n L) : Prop :=
  ∀ X X' Y Y' z, cycle P X X' Y Y' z = cycle (addRight K) X X' Y Y' z

def change (K : Coef n L) (X X' : ListOf n L) (y z : Edge n) :=
  K X y z - K X' y z

def swing (K : Coef n L) (X X' : ListOf n L) (p q z : Edge n) :=
  change K X X' p z - change K X X' q z

def opposite (X X' : ListOf n L) (p q z : Edge n) :=
  owns X p z ∧ owns X' q z ∧ ¬owns X q z ∧ ¬owns X' p z

theorem read_tray (f : Edge n → ℝ) (p : Edge n) (s : Option (Edge n)) :
    readSum f (tray L p s) = f p + L * s.elim 0 f := by
  simp [readSum,tray,Fin.sum_univ_succ]

theorem read_one (f : Edge n → ℝ) (p : Edge n) :
    readSum f (repeated L p 1) = f p := by simp [readSum,repeated,Fin.sum_univ_succ]

theorem read_full (f : Edge n → ℝ) (p : Edge n) :
    readSum f (repeated L p (L+1)) = ((L:ℝ)+1) * f p := by
  have hi (i : Fin (L+1)) : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  simp [readSum,repeated,hi]

theorem read_empty (f : Edge n → ℝ) (p : Edge n) :
    readSum f (repeated L p 0) = 0 := by simp [readSum,repeated]

variable {K : Coef n L} {X X' : ListOf n L} {p q y z : Edge n}

theorem Solves.swing_pos (h : Solves P d strict θ) (hm : Acts P K) (hn : 3 ≤ n)
    (ho : opposite X X' p q z) : 0 < swing K X X' p q z := by
  have hh := h.positive ((with_one hn X z p).mpr ho.1) ((with_one hn X' z q).mpr ho.2.1)
    (mt (with_one hn X z q).mp ho.2.2.1) (mt (with_one hn X' z p).mp ho.2.2.2)
  rw [hm] at hh
  simp only [cycle,addRight,read_one] at hh
  unfold swing change
  linarith only [hh]

theorem Solves.tray_pos (h : Solves P d strict θ) (hm : Acts P K) (hn : 3 ≤ n)
    (ho : opposite X X' p q z) (ha : ¬owns X y z) (hb : ¬owns X' y z)
    {s t : Option (Edge n)} (hs : s = none ∨ s = some y) (ht : t = none ∨ t = some y) :
    0 < cycle (addRight K) X X' (tray L p s) (tray L q t) z := by
  rw [← hm]
  exact h.positive ((with_tray hn X ha p hs).mpr ho.1) ((with_tray hn X' hb q ht).mpr ho.2.1)
    (mt (with_tray hn X ha q ht).mp ho.2.2.1) (mt (with_tray hn X' hb p hs).mp ho.2.2.2)

theorem Solves.difference (h : Solves P d strict θ) (hm : Acts P K) (hn : 3 ≤ n)
    (ho : opposite X X' p q z) (ha : ¬owns X y z) (hb : ¬owns X' y z) :
    L * |change K X X' y z| < swing K X X' p q z := by
  have h₁ := h.tray_pos hm hn ho ha hb (Or.inr rfl) (Or.inl rfl)
  have h₂ := h.tray_pos hm hn ho ha hb (Or.inl rfl) (Or.inr rfl)
  simp only [cycle,addRight,read_tray,Option.elim_none,Option.elim_some] at h₁ h₂
  unfold swing change
  rcases le_total 0 (K X y z - K X' y z) with he|he
  · rw [abs_of_nonneg he]; linarith only [h₂]
  · rw [abs_of_nonpos he]; linarith only [h₁]

/-- An exact conclusion for real-valued terms with only a final grid hypothesis. -/
theorem Solves.equal (h : Solves P d strict θ) (hm : Acts P K) (hq : Acts Q K)
    {steps : ℝ} (grid : Grid Q steps) (hn : 3 ≤ n) (budget : 4*steps ≤ ((L:ℝ)+1)*L)
    (ho : opposite X X' p q z) (ha : ¬owns X y z) (hb : ¬owns X' y z) :
    change K X X' y z = 0 := by
  by_contra h₀
  have hd := h.difference hm hn ho ha hb
  obtain ⟨δ,hδ,hc⟩ := grid.resolution z
  have lo := (hc X X' (repeated L y 1) (repeated L y 0)).1
  rw [hq] at lo
  simp only [cycle,addRight,read_one,read_empty,add_zero,sub_zero] at lo
  have low : δ ≤ |change K X X' y z| := lo h₀
  have hi := (hc X X' (repeated L p (L+1)) (repeated L q (L+1))).2
  rw [hq] at hi
  simp only [cycle,addRight,read_full] at hi
  have high : ((L:ℝ)+1) * swing K X X' p q z ≤ 4*steps*δ := by
    unfold swing change; linarith only [hi]
  apply not_lt_of_ge high
  calc
    _ ≤ ((L:ℝ)+1)*L*δ := mul_le_mul_of_nonneg_right budget hδ.le
    _ ≤ ((L:ℝ)+1)*L*|change K X X' y z| := mul_le_mul_of_nonneg_left low (by positivity)
    _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hd (by positivity)

end MultiTarget.Signed
#print axioms MultiTarget.Signed.Solves.swing_pos
#print axioms MultiTarget.Signed.Solves.difference
#print axioms MultiTarget.Signed.Solves.equal
