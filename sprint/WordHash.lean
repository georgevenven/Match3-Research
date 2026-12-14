import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-!
Polynomial word hashing in base `p` over `ZMod p`.
Two distinct integers below `p^(d+1)` collide for at most `d` evaluation points.
-/
noncomputable section
namespace WordHash
open Finset
variable {p d : ℕ} [Fact p.Prime]

def hash (p d : ℕ) (a : ZMod p) (v : ℕ) : ZMod p :=
  ∑ j ∈ range (d + 1), (v / p ^ j % p : ℕ) * a ^ j

private def poly (p d v : ℕ) : Polynomial (ZMod p) :=
  ∑ j ∈ range (d + 1), Polynomial.C ((v / p ^ j % p : ℕ) : ZMod p) * Polynomial.X ^ j

private theorem eval_poly (a : ZMod p) (v : ℕ) :
    (poly p d v).eval a = hash p d a v := by
  simp [poly, hash, Polynomial.eval_finset_sum]

private theorem coeff_poly (v k : ℕ) :
    (poly p d v).coeff k = if k < d + 1 then ((v / p ^ k % p : ℕ) : ZMod p) else 0 := by
  simp [poly, Polynomial.finset_sum_coeff]

omit [Fact p.Prime] in
private theorem digits_inj : ∀ {k u v : ℕ},
    u < p ^ k → v < p ^ k →
    (∀ j < k, u / p ^ j % p = v / p ^ j % p) → u = v
  | 0, u, v, hu, hv, _ => by
      simp only [pow_zero] at hu hv
      omega
  | k + 1, u, v, hu, hv, hd => by
      have hmod : u % p = v % p := by
        simpa using hd 0 (Nat.zero_lt_succ k)
      have hdiv : u / p = v / p := by
        apply digits_inj (k := k)
        · exact Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hu)
        · exact Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hv)
        · intro j hj
          have h := hd (j + 1) (Nat.succ_lt_succ hj)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      rw [← Nat.div_add_mod u p, ← Nat.div_add_mod v p, hdiv, hmod]

theorem collision {u v : ℕ} (hu : u < p ^ (d + 1)) (hv : v < p ^ (d + 1)) (hne : u ≠ v) :
    #(univ.filter fun a : ZMod p => hash p d a u = hash p d a v) ≤ d := by
  let f : Polynomial (ZMod p) := poly p d u - poly p d v
  have hf_ne : f ≠ 0 := by
    intro h0
    apply hne
    apply digits_inj (p := p) (k := d + 1) hu hv
    intro j hj
    have hc : (poly p d u).coeff j = (poly p d v).coeff j := by
      have := congrArg (fun g : Polynomial (ZMod p) => g.coeff j) h0
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_zero, sub_eq_zero] at this
      exact this
    rw [coeff_poly, coeff_poly, if_pos hj, if_pos hj] at hc
    have hval := congrArg ZMod.val hc
    simpa [ZMod.val_natCast, Nat.mod_mod] using hval
  have hf_deg : f.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hlt : ¬ k < d + 1 := by omega
    simp [f, coeff_poly, hlt]
  have hsub : (univ.filter fun a : ZMod p => hash p d a u = hash p d a v) ⊆ f.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [f, Polynomial.eval_sub, eval_poly, ha, sub_self]
  calc
    #(univ.filter fun a : ZMod p => hash p d a u = hash p d a v)
        ≤ #f.roots.toFinset := card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ d := hf_deg

end WordHash
