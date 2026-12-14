import MomentTree

/-! Recover exact pair histograms on any proposed *superset* of the
pair sums. The binomial lift is one ordinary field convolution. -/
noncomputable section
namespace DoubleMoments
open Finset MomentSplit
variable {p N : ℕ} [Fact p.Prime]

def counts {ι : Type} [Fintype ι] (x : ι → ℕ) (z : ℕ) : ℕ :=
  #(univ.filter fun i => x i = z)

def castCounts {ι : Type} [Fintype ι] (p : ℕ) (x : ι → ℕ) : Seq p :=
  fun z => (counts x z : ZMod p)

def pairs (x : Fin N → ℕ) (i : Fin N × Fin N) := x i.1 + x i.2

def normalized (f : Seq p) (t : ℕ) := f t / (t.factorial : ZMod p)

def double (f : Seq p) (t : ℕ) : ZMod p :=
  (t.factorial : ZMod p) * conv (normalized f) (normalized f) t

theorem group {ι : Type} [Fintype ι] (x : ι → ℕ) (s : Finset ℕ)
    (hs : ∀ i, x i ∈ s) (t : ℕ) :
    samples s (castCounts p x) t = ∑ i, (x i : ZMod p)^t := by
  unfold samples
  rw [← sum_fiberwise_of_maps_to (g := x) (t := s) (fun i _ => hs i)]
  apply sum_congr rfl
  intro z _
  unfold castCounts counts
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem factorial {t : ℕ} (ht : t < p) : (t.factorial : ZMod p) ≠ 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (by omega))
    intro e
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt ht,ZMod.val_zero] at this
    omega

theorem double_eq (x : Fin N → ℕ) (f : Seq p) (t : ℕ) (ht : t < p)
    (hf : ∀ j ≤ t, f j = ∑ i, (x i : ZMod p)^j) :
    double f t = ∑ i, (pairs x i : ZMod p)^t := by
  rw [double,conv,mul_sum,Fintype.sum_prod_type]
  simp only [pairs,Nat.cast_add,add_pow]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (s := univ) (t := range (t+1))]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hj)
  have hchoose : (t.factorial : ZMod p) =
      (t.choose j : ZMod p) * j.factorial * (t-j).factorial := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hj']
  rw [normalized,normalized,hf j hj',hf _ (Nat.sub_le ..),hchoose,div_mul_div_comm]
  have ha := factorial (p := p) (show j < p by omega)
  have hb := factorial (p := p) (show t-j < p by omega)
  simp only [← sum_mul,← mul_sum]
  field_simp

def read (h : ℕ) (s : Finset ℕ) (f : Seq p) (z : ℕ) : ℕ :=
  (MomentTree.decode h s (double f) z).val

theorem correct (h : ℕ) (s : Finset ℕ) (x : Fin N → ℕ) (f : Seq p)
    (hn : N^2 < p) (hs : #s ≤ 2^h) (hp : ∀ z ∈ s, z < p)
    (hsub : ∀ i, pairs x i ∈ s)
    (hf : ∀ j < #s, f j = ∑ i, (x i : ZMod p)^j)
    (z : ℕ) : read h s f z = counts (pairs x) z := by
  have hsp : #s ≤ p := by
    simpa using card_le_card (t := range p) (s := s) (fun a ha => mem_range.mpr (hp a ha))
  have hm : Agrees (#s) (double f) (samples s (castCounts p (pairs x))) := by
    intro t ht
    rw [group _ s hsub]
    exact double_eq x f t (by omega) (fun j hj => hf _ (by omega))
  rw [read,MomentTree.recover _ _ _ _ hs hp hm]
  split_ifs with hz
  · apply ZMod.val_natCast_of_lt
    refine lt_of_le_of_lt (card_filter_le _ _) ?_
    simpa [sq] using hn
  · have he : (univ.filter fun i => pairs x i = z) = ∅ := by
      ext i
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun e => hz (e ▸ hsub i)
    rw [ZMod.val_zero,counts,he,card_empty]

end DoubleMoments
