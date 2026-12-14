import CubeModel
import CountGap

/-! A uniform exponent bound and the consequence for one-layer
comparisons. The one-layer result rounds each head coordinate. -/
noncomputable section
namespace CubeGap
open Filter CubeModel CountStage FourierLayer
variable {N M : ℕ}

theorem upper (hn : 2 ≤ N) (hm : 1 ≤ M) (hu : M ≤ N^4) :
    8192 * bound (bitsFor N M) (root M) ≤
      root M * (200000000 * (FixedMatch.bits N)^3)^3 / 2 := by
  have hb := (root_bounds M).2.1
  have hr : 1 ≤ root M := by
    by_contra! h
    rw [show root M = 0 by omega] at hb
    norm_num at hb
    omega
  have hf : 1 ≤ FixedMatch.bits N := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have hfb : Nat.clog 2 N ≤ FixedMatch.bits N :=
    (Nat.clog_mono_right 2 (by omega : N ≤ 2*N)).trans (le_max_right _ _)
  have hl : bitsFor N M ≤ 24 * FixedMatch.bits N := by
    unfold bitsFor
    have := BlockBudget.log_bound hn hu
    omega
  have hz : root M + bitsFor N M ≤ 25 * root M * FixedMatch.bits N := by
    nlinarith [Nat.mul_le_mul_left (root M) hf,Nat.mul_le_mul_right (FixedMatch.bits N) hr]
  rw [Nat.le_div_iff_mul_le (by decide : (0:ℕ) < 2)]
  unfold bound
  calc
    _ ≤ 8192 * (10000000000 * (25 * root M * FixedMatch.bits N) *
         (24 * FixedMatch.bits N)^3) * 2 := by gcongr
    _ = 56623104000000000000 * root M * (FixedMatch.bits N)^4 := by ring
    _ ≤ 8000000000000000000000000 * root M * (FixedMatch.bits N)^9 := by
      gcongr <;> norm_num; exact hf
    _ = _ := by ring

theorem exponent (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ N^4 →
      ((8192 * bound (bitsFor N M) (root M) : ℕ) : ℝ) <
        (M:ℝ)^((1:ℝ)/3) * (N:ℝ)^δ := by
  filter_upwards [Growth.subpower (δ/3) (by positivity),eventually_ge_atTop 2] with n hs hn
  intro m hm hu
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h3 : (root m:ℝ)^3 ≤ 8*(m:ℝ) := by exact_mod_cast (root_bounds m).2.2
  have he : ((m:ℝ)^((1:ℝ)/3))^3 = m := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hr : (root m:ℝ) ≤ 2*(m:ℝ)^((1:ℝ)/3) := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (by positivity) (show 3 ≠ (0:ℕ) by decide)
    rw [mul_pow,he] at hlt
    linarith
  have hi := (Nat.le_div_iff_mul_le (by decide : (0:ℕ)<2)).mp (upper hn hm hu)
  have hi' : ((8192*bound (bitsFor n m) (root m) : ℕ):ℝ)*2 ≤
      (root m:ℝ) * (200000000 * (FixedMatch.bits n:ℝ)^3)^3 := by exact_mod_cast hi
  have hs3 := pow_lt_pow_left₀ hs (by positivity) (show 3 ≠ (0:ℕ) by decide)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),show δ / 3 * ((3:ℕ):ℝ) = δ by push_cast; ring] at hs3
  have hj := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hr hs3 (by positivity) (by positivity)
  linarith

theorem gap : ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ N^2 →
    8192 * bound (bitsFor N M) (root M) < N := by
  filter_upwards [exponent (1/3) (by norm_num),eventually_ge_atTop 2] with n he hn
  intro m hm hu
  have h0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hu
  have ht := he m hm (hu.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hle : (m:ℝ)^((1:ℝ)/3) * (n:ℝ)^((1:ℝ)/3) ≤ n := by
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg m) hf
      (by norm_num : (0:ℝ) ≤ 1/3)) (by positivity : 0 ≤ (n:ℝ)^((1:ℝ)/3))).trans_eq ?_
    rw [← Real.rpow_natCast_mul h0.le,← Real.rpow_add h0]
    norm_num
  exact_mod_cast ht.trans_le hle

theorem separation :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M : ℕ, ∀ [NeZero M], N < M → M ≤ N^2 →
      ∀ (mode : Mode) (d : Bool),
      (∀ (x : Fin N → ℕ), (∀ j, x j < M) → ∀ i,
        0 < PosFree.output (PortMatrix.prim (bitsFor N M) mode) (network d N M (root M)) x i ↔
        SparseCheck.matchAt d M x i) ∧
      ∀ (H m p : ℕ) (A : Anchored.Family N M H m), Anchored.bits A p → FiveGap.solves d A →
        PosFree.cost (network d N M (root M)) (precision (bitsFor N M)) < H*m*p := by
  filter_upwards [gap,eventually_ge_atTop 48] with n hg hn
  intro _ m _ hm hu mode d
  obtain ⟨hc,he⟩ := (unconditional (N:=n) (M:=m) d).2 mode
  constructor
  · intro x hx i
    rw [he x hx,CountGap.threshold]
  · intro h a p A hb hs
    have ht := (hg m (by omega) hu).trans_le (FiveGap.lower hn hm d A hb hs)
    exact hc.cost.trans_lt (by omega)

end CubeGap
