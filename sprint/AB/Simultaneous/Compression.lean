import MixedNorm
import KerSize

/-!
Restrict the equal-inner-index trace to any collection of requested output
labels. The resulting square matrix can only have smaller rank than the
initial flattening.
-/

noncomputable section
namespace Simultaneous
open Finset

variable {I J K Z : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype Z]
    [DecidableEq I] [DecidableEq J]

def off (z : I × J) (b : I × J → ℝ) (p : I × J) := if p = z then 0 else b p

def restrictMatrix (f : Z → I × J) (B : Z → I × J → ℝ) : Matrix Z Z ℝ :=
  Matrix.of (fun i j => B i (f j))

omit [Fintype I] [Fintype J] in
lemma off_pair (f : Z → I × J) (hf : Function.Injective f)
    (B : Z → I × J → ℝ) (v : Z → ℝ) (hv : (restrictMatrix f B).mulVec v = 0) (i : Z) :
    (∑ j, off (f i) (B i) (f j) * v j) = -(B i (f i) * v i) := by
  classical
  have he : ∑ j, B i (f j) * v j = 0 := congrFun hv i
  have hh : (∑ j, off (f i) (B i) (f j) * v j) + B i (f i) * v i = 0 := by
    calc
      _ = (∑ j, off (f i) (B i) (f j) * v j) +
            ∑ j, if j = i then B i (f j) * v j else 0 := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        refine Eq.trans ?_ he
        exact sum_congr rfl (fun j _ => by by_cases h : j = i <;> simp [off,h,hf.eq_iff])
  exact eq_neg_of_add_eq_zero_left hh

omit [Fintype I] [Fintype J] in
lemma fill_zeros (f : Z → I × J) (hf : Function.Injective f) (v : Z → ℝ) :
    ∃ V : I × J → ℝ, (∀ i, V (f i) = v i) ∧ ∀ p ∉ Set.range f, V p = 0 := by
  classical
  refine ⟨fun p => ∑ j, if f j = p then v j else 0, ?_, ?_⟩
  · intro i
    simp [hf.eq_iff]
  · intro p hp
    refine sum_eq_zero (fun j _ => if_neg ?_)
    exact fun hj => hp ⟨j,hj⟩

theorem query_rank (f : Z → I × J) (hf : Function.Injective f)
    (B : Z → I × J → ℝ) (δ : ℝ) (hpos : ∀ i, 0 < B i (f i))
    (h : ∀ i, SignedBound (off (f i) (B i)) (δ * B i (f i))) :
    (Fintype.card Z : ℝ) ≤ (restrictMatrix f B).rank + Fintype.card Z * (2*δ)^4 := by
  refine kernel_size _ _ (by positivity) ?_
  intro v hv i
  obtain ⟨V,he,hz⟩ := fill_zeros f hf v
  have h4 := (h i).dual V
  have ht := Fintype.sum_of_injective f hf (fun j => v j ^ 4) (fun p => V p ^ 4)
    (fun p hp => by simp [hz p hp]) (fun j => by simp only [he])
  have hs := Fintype.sum_of_injective f hf (fun j => off (f i) (B i) (f j) * v j)
    (fun p => off (f i) (B i) p * V p)
    (fun p hp => by simp [hz p hp]) (fun j => by simp only [he])
  rw [← ht, ← hs, off_pair f hf B v hv i] at h4
  apply le_of_mul_le_mul_left _ (pow_pos (hpos i) 4)
  convert h4 using 1 <;> ring

/-- Rows of A are output queries. The other axis lists all mixed coefficients. -/
abbrev Mixed (I J K Z : Type*) := Matrix Z ((I × K) × (J × K)) ℝ

def contract (A : Mixed I J K Z) (i : Z) (p : I × J) : ℝ :=
  ∑ k, A i ((p.1,k),(p.2,k))

omit [DecidableEq I] [DecidableEq J] in
lemma contract_rank (f : Z → I × J) (A : Mixed I J K Z) :
    (restrictMatrix f (contract A)).rank ≤ A.rank := by
  classical
  let P : Matrix ((I × K) × (J × K)) Z ℝ := Matrix.of (fun p j =>
    ∑ k : K, if p = (((f j).1,k),((f j).2,k)) then 1 else 0)
  have he : restrictMatrix f (contract A) = A * P := by
    ext i j
    simp only [Matrix.mul_apply,restrictMatrix,contract,P,Matrix.of_apply,mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  rw [he]
  exact Matrix.rank_mul_le_left A P

theorem mixed_rank (f : Z → I × J) (hf : Function.Injective f)
    (A : Mixed I J K Z) (δ : ℝ) (hp : ∀ i, 0 < contract A i (f i))
    (h : ∀ i, SignedBound (off (f i) (contract A i)) (δ * contract A i (f i))) :
    (Fintype.card Z : ℝ) ≤ A.rank + Fintype.card Z * (2*δ)^4 := by
  refine (query_rank f hf (contract A) δ hp h).trans (add_le_add_right ?_ _)
  exact_mod_cast contract_rank f A

#print axioms query_rank
#print axioms contract_rank
#print axioms mixed_rank

end Simultaneous
