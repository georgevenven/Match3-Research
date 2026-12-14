import DiversityGrowth

/-! A single envelope and a single proof of the eventual gap, even
at cubic and quartic vocabulary. -/
noncomputable section
namespace DiversityGap
open Filter CountStage Diversity DiversityModel DiversityScale
variable {M N D B : ℕ}

theorem rate (e : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N^e → ∀ B : ℕ, ∀ t : ℝ, 1 ≤ t → B ≤ ⌈t⌉₊ →
      ((8192 * price N M B : ℕ):ℝ) < t * (N:ℝ)^δ := by
  filter_upwards [DiversityGrowth.overhead e δ hd] with n h
  intro m hm b t ht hb
  have hb' : (b:ℝ) < t+1 :=
    (Nat.cast_le.mpr hb).trans_lt (Nat.ceil_lt_add_one (by linarith))
  have hc : ((8192*price n m b:ℕ):ℝ) * 3 < (3*t) * (n:ℝ)^δ :=
    (h m b hm).trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  linarith

theorem local_rates (e : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N^e → ∀ D : ℕ, 1 ≤ D → D ≤ M →
      ((8192 * price N M (localSlots M D) : ℕ):ℝ) < scale M D * (N:ℝ)^δ := by
  filter_upwards [rate e δ hd] with n h
  intro m hm d h1 h2
  apply h m hm _ _ _ (local_eq m h1).le
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast h1
  exact le_min (by simpa using Real.sqrt_le_sqrt hd')
    ((one_le_div (by linarith : 0 < (d:ℝ))).mpr (by exact_mod_cast h2))

theorem uniform_rates (e : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ N^e →
      ((8192 * price N M (uniform N M) : ℕ):ℝ) < envelope N M * (N:ℝ)^δ := by
  filter_upwards [rate e δ hd,eventually_ge_atTop 1] with n h hn
  intro m h1 hm
  apply h m hm _ _ _ (upper _ _)
  exact le_min (by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn))
    (Real.one_le_rpow (by exact_mod_cast h1) (by norm_num))

theorem gap (e : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ N^e →
    8192 * price N M (uniform N M) < N := by
  filter_upwards [uniform_rates e (1/2) (by norm_num),eventually_ge_atTop 2] with n hg hn
  intro m hm hu
  have h := (hg m hm hu).trans_le (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (by positivity))
  rw [Real.sqrt_eq_rpow,← Real.rpow_add (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n)),
    show (1:ℝ)/2+1/2 = 1 by norm_num,Real.rpow_one] at h
  exact_mod_cast h

theorem separation (e : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M : ℕ, ∀ [NeZero M], N < M → M ≤ N^e →
      ∀ (mode : FourierLayer.Mode) (d : Bool),
      (∀ (x : Fin N → ℕ), (∀ j, x j < M) → Counts N M (uniform N M) d mode x) ∧
      ∀ (H m p : ℕ) (A : Anchored.Family N M H m), Anchored.bits A p → FiveGap.solves d A →
        PosFree.cost (CubeModel.network d N M (uniform N M)) (CubeModel.precision (bitsFor N M)) <
          H*m*p := by
  filter_upwards [gap e,eventually_ge_atTop 48] with n hg hn
  intro _ m _ hm hu mode d
  refine ⟨(worst mode d).2,?_⟩
  intro h a p A hb hs
  rw [price_eq]
  have ht := (hg m (by omega) hu).trans_le (FiveGap.lower hn hm d A hb hs)
  omega

end DiversityGap
