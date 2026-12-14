import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Rank lower bound for low-rank complex approximations to the shifted
zero-sum kernel `1_{x + a + b = 0}` on `ZMod M`.
-/
noncomputable section
namespace KernelRank
open Finset

private lemma mulVecLin_injective_of_close {M : ℕ} [NeZero M]
    (A : Matrix (ZMod M) (ZMod M) ℂ)
    (h : ∀ i j, ‖A i j - (1 : Matrix (ZMod M) (ZMod M) ℂ) i j‖ < 1 / (M : ℝ)) :
    Function.Injective A.mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => ‖v j‖) univ_nonempty
  have hvi : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi k (mem_univ k))
  have hzero : (A.mulVec v) i = 0 := congrFun hv i
  have hone : ((1 : Matrix (ZMod M) (ZMod M) ℂ).mulVec v) i = v i :=
    congrFun (Matrix.one_mulVec v) i
  have hdiff : v i = ∑ j : ZMod M, ((1 : Matrix (ZMod M) (ZMod M) ℂ) i j - A i j) * v j := by
    calc
      v i = ((1 : Matrix (ZMod M) (ZMod M) ℂ).mulVec v) i - (A.mulVec v) i := by
        rw [hone, hzero, sub_zero]
      _ = ∑ j : ZMod M, ((1 : Matrix (ZMod M) (ZMod M) ℂ) i j * v j - A i j * v j) := by
        simp only [Matrix.mulVec, dotProduct, sum_sub_distrib]
      _ = ∑ j : ZMod M, ((1 : Matrix (ZMod M) (ZMod M) ℂ) i j - A i j) * v j := by
        refine sum_congr rfl fun j _ => ?_
        ring
  have hlt : ‖v i‖ < ‖v i‖ := by
    calc
      ‖v i‖ = ‖∑ j : ZMod M, ((1 : Matrix (ZMod M) (ZMod M) ℂ) i j - A i j) * v j‖ := by
        rw [hdiff]
      _ ≤ ∑ j : ZMod M, ‖((1 : Matrix (ZMod M) (ZMod M) ℂ) i j - A i j) * v j‖ :=
        norm_sum_le _ _
      _ < ∑ _j : ZMod M, (1 / (M : ℝ)) * ‖v i‖ := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_
        rw [norm_mul, norm_sub_rev]
        exact (mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right (h i j) hvi)
      _ = ‖v i‖ := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
        field_simp [hM]
  exact lt_irrefl _ hlt

theorem lower {M r : ℕ} [NeZero M] (x : ZMod M) (f g : Fin r → ZMod M → ℂ)
    (h : ∀ a b, ‖(∑ t, f t a * g t b) - (if x+a+b = 0 then (1:ℂ) else 0)‖ < 1/(M:ℝ)) :
    M ≤ r := by
  let F : Matrix (ZMod M) (Fin r) ℂ := Matrix.of fun a t => f t a
  let G : Matrix (Fin r) (ZMod M) ℂ := Matrix.of fun t j => g t (-x - j)
  have hFG : Function.Injective (F * G).mulVecLin := by
    refine mulVecLin_injective_of_close (F * G) fun a j => ?_
    have hmul : (F * G) a j = ∑ t, f t a * g t (-x - j) := by
      simp [F, G, Matrix.mul_apply]
    have hiff : x + a + (-x - j) = 0 ↔ a = j := by
      have hadd : x + a + (-x - j) = a - j := by ring
      rw [hadd, sub_eq_zero]
    have hone : (1 : Matrix (ZMod M) (ZMod M) ℂ) a j =
        if x + a + (-x - j) = 0 then (1 : ℂ) else 0 := by
      rw [Matrix.one_apply]
      simp only [hiff]
    rw [hmul, hone]
    exact h a (-x - j)
  have hG : Function.Injective G.mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.coe_comp] at hFG
    exact Function.Injective.of_comp hFG
  have hrank := LinearMap.finrank_le_finrank_of_injective hG
  simpa [Module.finrank_fintype_fun_eq_card, ZMod.card] using hrank

theorem exact {M r : ℕ} [NeZero M] (x : ZMod M) (f g : Fin r → ZMod M → ℂ)
    (h : ∀ a b, (∑ t, f t a * g t b) = if x + a + b = 0 then (1 : ℂ) else 0) :
    M ≤ r := by
  refine lower x f g fun a b => ?_
  rw [h a b, sub_self, norm_zero]
  exact div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos M))

end KernelRank
