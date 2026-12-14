import SeriesInverse
import DoubleMoments

/-! A product tree computes both the denominator and the numerator.
The roots may coincide, and the weights may be any field elements. -/
noncomputable section
namespace RationalMoments
open Finset Polynomial MomentSplit SeriesInverse
variable {p : ℕ}

def pole (z : ZMod p) : Poly p := 1 - C z * X

def den (s : Finset ℕ) (x : Seq p) : Poly p := ∏ a ∈ s, pole (x a)

def num (s : Finset ℕ) (x w : Seq p) : Poly p :=
  ∑ a ∈ s, C (w a) * den (s.erase a) x

def moments (r h : ℕ) (s : Finset ℕ) (x w : Seq p) : Seq p :=
  (num s x w * inv r (den s x) h).coeff

theorem merge {s t : Finset ℕ} (hd : Disjoint s t) (x w : Seq p) :
    den (s ∪ t) x = den s x * den t x ∧
    num (s ∪ t) x w = num s x w * den t x + den s x * num t x w := by
  refine ⟨prod_union hd,?_⟩
  rw [num,num,num,sum_union hd,sum_mul,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a ha
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp hd ha)]
    unfold den
    rw [prod_union (hd.mono_left (erase_subset a _)),mul_assoc]
  · apply sum_congr rfl
    intro a ha
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp hd ha)]
    unfold den
    rw [prod_union (hd.mono_right (erase_subset a _))]
    ring

theorem degree (s : Finset ℕ) (x w : Seq p) :
    (den s x).natDegree ≤ #s ∧ (num s x w).natDegree ≤ #s := by
  have hden (t : Finset ℕ) : (den t x).natDegree ≤ #t := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ t, (1:ℕ) := sum_le_sum fun a _ => by
        refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (natDegree_mul_le).trans (by simpa using (natDegree_X_le (R := ZMod p)))
      _ = #t := by simp
  refine ⟨hden s,natDegree_sum_le_of_forall_le _ _ fun a _ => ?_⟩
  exact natDegree_mul_le.trans (by
    rw [natDegree_C,zero_add]
    exact (hden _).trans (card_le_card (erase_subset ..)))

def expansion (k : ℕ) (s : Finset ℕ) (x w : Seq p) : Poly p :=
  ∑ a ∈ s, C (w a) * ∑ j ∈ range k, (C (x a) * X)^j

theorem agree (k : ℕ) (s : Finset ℕ) (x w : Seq p) :
    X^k ∣ den s x * expansion k s x w - num s x w := by
  rw [expansion,num,mul_sum,← sum_sub_distrib]
  refine dvd_sum fun a ha => ?_
  have he : den s x = den (s.erase a) x * pole (x a) :=
    (prod_erase_mul s (fun b => pole (x b)) ha).symm
  rw [he,pole]
  let z := C (x a) * X
  let v := den (s.erase a) x * C (w a)
  have hg := mul_geom_sum z k
  have ht : X^k ∣ z^k := by dsimp [z]; rw [mul_pow]; exact dvd_mul_left _ _
  apply (dvd_mul_of_dvd_right ht (-v)).trans
  apply dvd_of_eq
  rw [show z^k = (z-1) * (∑ i ∈ range k,z^i) + 1 by rw [hg]; ring]
  dsimp [z,v]
  ring

theorem coeff_expansion (k : ℕ) (s : Finset ℕ) (x w : Seq p)
    (i : ℕ) (hi : i < k) :
    (expansion k s x w).coeff i = ∑ a ∈ s, w a * x a ^ i := by
  rw [expansion,finset_sum_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_C_mul,finset_sum_coeff]
  simp [mul_pow,← map_pow,hi]

theorem correct (r h : ℕ) (s : Finset ℕ) (x w : Seq p)
    (i : ℕ) (hi : i < r^h) :
    moments r h s x w i = ∑ a ∈ s, w a * x a ^ i := by
  have hc : (den s x).coeff 0 = 1 := by
    simp [den,coeff_zero_prod,pole]
  rw [moments,quotient _ _ _ _ _ hc (agree _ _ _ _) hi,coeff_expansion _ _ _ _ _ hi]

end RationalMoments
