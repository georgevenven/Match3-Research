import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! Split a finite vector of moments by multiplying the unknown weights
by a polynomial vanishing on the other child. Only coefficients of a
known polynomial and the parent's moment vector enter the computation. -/
noncomputable section
namespace MomentSplit
open Finset Polynomial

abbrev Seq (p : ℕ) := ℕ → ZMod p
variable {p : ℕ} [Fact p.Prime]

def samples (s : Finset ℕ) (f : Seq p) (t : ℕ) : ZMod p :=
  ∑ a ∈ s, f a * (a : ZMod p)^t

def vanish (p : ℕ) (s : Finset ℕ) : (ZMod p)[X] :=
  ∏ a ∈ s, (X - C (a : ZMod p))

def factor (p : ℕ) (s : Finset ℕ) (a : ℕ) : ZMod p := eval (a : ZMod p) (vanish p s)

def down (s : Finset ℕ) (m : Seq p) (t : ℕ) : ZMod p :=
  ∑ u ∈ range (#s+1), (vanish p s).coeff u * m (t+u)

theorem degree (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : (vanish p s).natDegree ≤ #s := by
  unfold vanish
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,le_refl]

theorem zero (p : ℕ) {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : factor p s a = 0 := by
  rw [factor,vanish,eval_prod]
  exact prod_eq_zero ha (by simp)

theorem nonzero {s : Finset ℕ} {a : ℕ} (hs : ∀ z ∈ s, z < p) (ha : a < p) (hn : a ∉ s) :
    factor p s a ≠ 0 := by
  rw [factor,vanish,eval_prod,prod_ne_zero_iff]
  intro z hz
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro he
  have he' := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt (hs z hz)] at he'
  exact hn (he' ▸ hz)

theorem action (s T : Finset ℕ) (f : Seq p) (t : ℕ) :
    down T (samples s f) t = samples s (fun a => f a * factor p T a) t := by
  unfold down samples
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [factor,eval_eq_sum_range' (Nat.lt_succ_of_le (degree p T)),mul_sum,sum_mul]
  exact sum_congr rfl fun u _ => by rw [pow_add]; ring

def Agrees (k : ℕ) (a b : Seq p) : Prop := ∀ t, t < k → a t = b t

theorem child {s T : Finset ℕ} (hd : Disjoint s T) (f m : Seq p)
    (hm : Agrees (#(s ∪ T)) m (samples (s ∪ T) f)) :
    Agrees (#s) (down T m) (samples s (fun a => f a * factor p T a)) := by
  intro t ht
  have he : down T m t = down T (samples (s ∪ T) f) t := by
    apply sum_congr rfl
    intro u hu
    have hu' := mem_range.mp hu
    exact congrArg _ (hm _ (by rw [card_union_of_disjoint hd]; omega))
  rw [he,action]
  unfold samples
  rw [sum_union hd]
  have hh : (∑ a ∈ T, f a * factor p T a * (a:ZMod p)^t) = 0 :=
    sum_eq_zero fun a ha => by rw [zero p ha,mul_zero,zero_mul]
  rw [hh,add_zero]

/-- The coefficient read after ordinary polynomial multiplication. -/
def reverseFilter (s : Finset ℕ) (p : ℕ) (j : ℕ) : ZMod p :=
  if j ≤ #s then (vanish p s).coeff (#s-j) else 0

def conv (a b : Seq p) (k : ℕ) :=
  ∑ j ∈ range (k+1), a j * b (k-j)

omit [Fact p.Prime] in
theorem convolution (s : Finset ℕ) (m : Seq p) (t : ℕ) :
    down s m t = conv (reverseFilter s p) m (t+#s) := by
  unfold conv
  have he : range (#s+1) ⊆ range (t+#s+1) := range_mono (by omega)
  rw [← sum_subset he (fun j _ hj => by
    have h : ¬ j ≤ #s := by simp only [mem_range] at hj; omega
    rw [reverseFilter,if_neg h,zero_mul])]
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [reverseFilter,if_pos (by omega),show #s-(#s+1-1-j) = j by omega,
      show t+#s-(#s+1-1-j) = t+j by omega]

end MomentSplit
