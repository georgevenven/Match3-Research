import DoubleMoments
import Multiplicity
import PaletteLayer

/-! Sparse relative to zero, or sparse relative to one copy of the
entire alphabet. Either reference gives a small moment budget. -/
noncomputable section
namespace HistogramGap
open Finset Multiplicity MomentSplit
variable {M N D p : ℕ}

def size (N M D : ℕ) := min D (M + N - 2*D)
def defects (M : ℕ) (x : Fin N → ℕ) := (range M).filter fun a => mult x a ≠ 1

theorem mem_iff (x : Fin N → ℕ) (a : ℕ) : a ∈ support x ↔ mult x a ≠ 0 := by
  simp [support,mult]

theorem in_range (x : Fin N → ℕ) (hx : ∀ i, x i < M) : support x ⊆ range M := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact mem_range.mpr (hx i)

theorem total (x : Fin N → ℕ) (hx : ∀ i, x i < M) :
    ∑ a ∈ range M, mult x a = N := by
  have he := sum_fiberwise_of_maps_to (s := univ) (g := x) (t := range M)
    (fun i _ => mem_range.mpr (hx i)) (fun _ => (1:ℕ))
  simpa [mult] using he

theorem defects_le (x : Fin N → ℕ) (hx : ∀ i, x i < M) :
    #(defects M x) ≤ M + N - 2*#(support x) := by
  have he : (range M).filter (fun a => mult x a ≠ 0) = support x := by
    ext a
    rw [mem_filter,← mem_iff]
    exact and_iff_right_of_imp (fun ha => in_range x hx ha)
  have h (a : ℕ) : (if mult x a ≠ 1 then 1 else 0) +
      2*(if mult x a ≠ 0 then 1 else 0) ≤ 1 + mult x a := by split_ifs <;> omega
  have hs := sum_le_sum (s := range M) (fun a _ => h a)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole,he,total x hx,
      sum_const,smul_eq_mul,mul_one,card_range] at hs
  norm_cast at hs
  exact Nat.le_sub_of_add_le hs

theorem disagreement (x y : Fin N → ℕ) (hx : ∀ i, x i < M) (hy : ∀ i, y i < M)
    (hd : #(support x) = D) (hd' : #(support y) = D) :
    #((range M).filter fun z => mult x z ≠ mult y z) ≤ 2*size N M D := by
  unfold size
  rw [mul_min_of_nonneg _ _ (by decide : 0 ≤ (2:ℕ))]
  refine le_min ?_ ?_
  · have h : (range M).filter (fun z => mult x z ≠ mult y z) ⊆ support x ∪ support y := by
      intro a ha
      have := (mem_filter.mp ha).2
      rw [mem_union,mem_iff,mem_iff]
      omega
    exact (card_le_card h).trans ((card_union_le ..).trans (by omega))
  · have h : (range M).filter (fun z => mult x z ≠ mult y z) ⊆ defects M x ∪ defects M y := by
      intro a ha
      obtain ⟨ha,hne⟩ := mem_filter.mp ha
      simp only [mem_union,defects,mem_filter,ha,true_and]
      omega
    have hx' := defects_le x hx
    have hy' := defects_le y hy
    exact (card_le_card h).trans ((card_union_le ..).trans (by omega))

variable [Fact p.Prime]

theorem recover {K : ℕ} (hn : N < p) (hm : M ≤ p) (x y : Fin N → ℕ)
    (hx : ∀ i, x i < M) (hy : ∀ i, y i < M)
    (hcap : #((range M).filter fun z => mult x z ≠ mult y z) ≤ 2*K)
    (he : PaletteMoments.samples p K x = PaletteMoments.samples p K y) :
    mult x = mult y := by
  let s := (range M).filter fun z => mult x z ≠ mult y z
  let f := fun a => (mult x a : ZMod p) - (mult y a : ZMod p)
  have hh : Agrees (#s) (fun _ => 0) (samples s f) := by
    intro t ht
    have he' := congrFun he ⟨t,ht.trans_le hcap⟩
    have ht' : ∑ i, (x i : ZMod p)^t = ∑ i, (y i : ZMod p)^t := he'
    rw [← DoubleMoments.group x (range M) (fun i => mem_range.mpr (hx i)),
      ← DoubleMoments.group y (range M) (fun i => mem_range.mpr (hy i))] at ht'
    unfold samples
    rw [sum_subset (s₁ := s) (s₂ := range M) (filter_subset ..) (fun a ha hne => by
      have hc : mult x a = mult y a := by
        by_contra hn'
        exact hne (mem_filter.mpr ⟨ha,hn'⟩)
      simp [f,hc])]
    simp only [f,sub_mul,sum_sub_distrib]
    exact (sub_eq_zero.mpr ht').symm
  have hp : ∀ z ∈ s, z < p := fun z hz => (mem_range.mp (mem_filter.mp hz).1).trans_le hm
  have hs : #s ≤ 2^p := by
    have hsp : #s ≤ p := by simpa using card_le_card (s:=s) (t:=range p) (fun z hz => mem_range.mpr (hp z hz))
    exact hsp.trans Nat.lt_two_pow_self.le
  funext a
  by_contra hne
  have ha : a ∈ s := by
    have h1 : a ∈ support x ∨ a ∈ support y := by rw [mem_iff,mem_iff]; omega
    exact mem_filter.mpr ⟨h1.elim (@in_range M N x hx a) (@in_range M N y hy a),hne⟩
  have ha1 := MomentTree.recover p s _ f hs hp hh a
  have ha2 := MomentTree.recover p s (fun _ => 0) (fun _ => (0:ZMod p)) hs hp
    (by intro t _; simp [samples]) a
  rw [if_pos ha] at ha1 ha2
  have eq : (mult x a : ZMod p) = (mult y a : ZMod p) := sub_eq_zero.mp (ha1.symm.trans ha2)
  have hc (z : Fin N → ℕ) : mult z a < p := by
    apply lt_of_le_of_lt (card_filter_le _ _)
    simpa using hn
  have := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (hc x),ZMod.val_natCast_of_lt (hc y)] at this
  contradiction

theorem unique (hn : N < p) (hm : M ≤ p) (x y : Fin N → ℕ)
    (hx : ∀ i, x i < M) (hy : ∀ i, y i < M)
    (hd : #(support x) = D) (hd' : #(support y) = D)
    (he : PaletteMoments.samples p (size N M D) x = PaletteMoments.samples p (size N M D) y) :
    mult x = mult y := by
  exact recover hn hm x y hx hy (disagreement x y hx hy hd hd') he

end HistogramGap
