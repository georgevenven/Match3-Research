import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
A small-coordinate inequality on every vector of a real kernel bounds its
dimension. This uses an orthonormal basis of the kernel over the reals.
-/
noncomputable section
namespace Simultaneous
open Finset Module
variable {Z : Type*} [Fintype Z]

lemma fourth_to_second (v : Z → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, v i ^ 4 ≤ c * ∑ j, v j ^ 4) (i : Z) :
    v i ^ 2 ≤ c * ∑ j, v j ^ 2 := by
  obtain ⟨m,_,hm⟩ := exists_max_image (univ : Finset Z) (fun j => v j ^ 2)
    ⟨i,mem_univ _⟩
  refine (hm i (mem_univ _)).trans ?_
  have he : (∑ j, v j ^ 4) ≤ (∑ j, v j ^ 2) * v m ^ 2 := by
    rw [sum_mul]
    refine sum_le_sum (fun j _ => ?_)
    simpa only [← pow_add] using
      mul_le_mul_of_nonneg_left (hm j (mem_univ _)) (sq_nonneg (v j))
  rcases (sq_nonneg (v m)).eq_or_lt with h0|hp
  · rw [← h0]
    exact mul_nonneg hc (sum_nonneg (fun _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_add,mul_assoc]
  exact (h m).trans (mul_le_mul_of_nonneg_left he hc)

lemma subspace_size (S : Submodule ℝ (EuclideanSpace ℝ Z)) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : EuclideanSpace ℝ Z, v ∈ S → ∀ i, v i ^ 2 ≤ c * ∑ j, v j ^ 2) :
    (finrank ℝ S : ℝ) ≤ Fintype.card Z * c := by
  let K := Fin (finrank ℝ S)
  let b := stdOrthonormalBasis ℝ S
  let u := fun (k : K) (i : Z) => ((b k : S) : EuclideanSpace ℝ Z) i
  have ho (k l : K) : ∑ j, u k j * u l j = if l = k then 1 else 0 := by
    have ht : inner ℝ ((b l : S) : EuclideanSpace ℝ Z)
        ((b k : S) : EuclideanSpace ℝ Z) = if l = k then 1 else 0 := b.inner_eq_ite l k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at ht
    simpa only [dotProduct, Pi.star_apply, star_trivial] using ht
  have h1 (i : Z) : ∑ k : K, u k i ^ 2 ≤ c := by
    let w : S := ∑ k : K, u k i • b k
    let v : EuclideanSpace ℝ Z := w
    have hv (j : Z) : v j = ∑ k : K, u k i * u k j := by
      dsimp only [v,w]
      rw [Submodule.coe_sum]
      let L : EuclideanSpace ℝ Z →ₗ[ℝ] ℝ :=
        (LinearMap.proj j).comp (WithLp.linearEquiv 2 ℝ (Z → ℝ)).toLinearMap
      change L (∑ k : K, ((u k i • b k : S) : EuclideanSpace ℝ Z)) = _
      rw [map_sum]
      refine sum_congr rfl (fun k _ => ?_)
      rw [Submodule.coe_smul_of_tower,map_smul]
      rfl
    have hvi : v i = ∑ k : K, u k i ^ 2 := by simp only [hv,sq]
    have hd : ∑ j, v j ^ 2 = ∑ k : K, u k i ^ 2 := by
      calc
        _ = ∑ j, ∑ k : K, ∑ l : K, (u k i * u l i) * (u k j * u l j) := by
          refine sum_congr rfl (fun j _ => ?_)
          rw [sq,hv,sum_mul]
          refine sum_congr rfl (fun k _ => ?_)
          rw [mul_sum]
          exact sum_congr rfl (fun _ _ => by ring)
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl (fun k _ => ?_)
          rw [sum_comm]
          simp_rw [← mul_sum, ho]
          simp [mul_ite,sq]
    have hle := h v w.property i
    rw [hvi,hd,sq] at hle
    rcases (sum_nonneg (s := (univ : Finset K)) (f := fun k => u k i ^ 2)
      (fun _ _ => sq_nonneg _)).eq_or_lt with h0|hp
    · rw [← h0]
      exact hc
    · exact le_of_mul_le_mul_right hle hp
  have he : (∑ i : Z, ∑ k : K, u k i ^ 2) = (finrank ℝ S : ℝ) := by
    rw [sum_comm]
    simp only [sq,ho,if_true]
    simp [K]
  rw [← he]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h1 i)

lemma kernel_size (A : Matrix Z Z ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v, A.mulVec v = 0 → ∀ i, v i ^ 4 ≤ c * ∑ j, v j ^ 4) :
    (Fintype.card Z : ℝ) ≤ A.rank + Fintype.card Z * c := by
  let e := WithLp.linearEquiv 2 ℝ (Z → ℝ)
  let T : EuclideanSpace ℝ Z →ₗ[ℝ] (Z → ℝ) := A.mulVecLin.comp e.toLinearMap
  have hS := subspace_size (LinearMap.ker T) c hc (fun v hv =>
    fourth_to_second (WithLp.ofLp v) c hc (h _ hv))
  have hT : LinearMap.range T = LinearMap.range A.mulVecLin :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)
  have he := T.finrank_range_add_finrank_ker
  rw [hT,finrank_euclideanSpace,← Matrix.rank] at he
  have he' : (A.rank : ℝ) + finrank ℝ (LinearMap.ker T) = Fintype.card Z := by
    exact_mod_cast he
  linarith

#print axioms fourth_to_second
#print axioms subspace_size
#print axioms kernel_size

end Simultaneous
