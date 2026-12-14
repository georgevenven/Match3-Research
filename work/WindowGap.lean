import WindowModel
import DiversityGap

/-! Uniform separation at any prescribed diversity, or interval of
diversities, where the one-layer scale grows as a positive power. -/
noncomputable section
namespace WindowGap
open HistogramWindow DiversityModel DiversityBand Diversity Filter Finset
variable {N M A Z : ℕ}

theorem slots_le_root (ha : 1 ≤ A) (haz : A ≤ Z) (hn : Z ≤ N) (hm : Z ≤ M)
    (hk : 4 ≤ peak N M A Z) : slots M A Z ≤ ⌈Real.sqrt (peak N M A Z)⌉₊ := by
  let k := peak N M A Z
  let r := ⌈Real.sqrt k⌉₊
  have hr : k ≤ r^2 := by
    have hh : Real.sqrt k ≤ (r:ℝ) := Nat.le_ceil _
    exact_mod_cast (Real.sqrt_le_left (Nat.cast_nonneg _)).mp hh
  have h2 : 2 ≤ r := by
    change 4 ≤ k at hk
    by_contra! h
    have := Nat.pow_le_pow_left (show r ≤ 1 by omega) 2
    omega
  rw [← iff_all ha haz]
  intro D hA hZ
  have hd := (maximum haz hn hm).2 D hA hZ
  change min D (M+N-2*D) ≤ k at hd
  change D ≤ r^2 ∨ M ≤ r*D
  rcases min_le_iff.mp hd with h|h
  · exact .inl (h.trans hr)
  rcases le_total D k with h'|h'
  · exact .inl (h'.trans hr)
  · exact .inr ((show M ≤ 2*D by omega).trans (Nat.mul_le_mul_right D h2))

theorem price_gap (e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M A Z, M ≤ N^e → 1 ≤ A → A ≤ Z → Z ≤ N → Z ≤ M →
      (N:ℝ)^ε ≤ (peak N M A Z:ℝ) → 8192 * price N M (slots M A Z) < peak N M A Z := by
  filter_upwards [DiversityGap.rate e (ε/2) (by positivity),
    eventually_ge_atTop ⌈(12:ℝ)^(1/ε)⌉₊] with n h hn
  intro m a z hm ha haz hz hz' hk
  let k := peak n m a z
  have h12 : 12 ≤ k := by
    have ht := Real.rpow_le_rpow (by positivity) (Nat.ceil_le.mp hn) hε.le
    rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ hε.ne',Real.rpow_one] at ht
    exact_mod_cast ht.trans hk
  have hl : 1 ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ (k:ℝ) by exact_mod_cast (show 1 ≤ k by omega))
  have ht := h m hm (slots m a z) (Real.sqrt k) hl
    (slots_le_root ha haz hz hz' (by change 4 ≤ k; omega))
  have hu : (n:ℝ)^(ε/2) ≤ Real.sqrt k := by
    rw [Real.sqrt_eq_rpow,div_eq_mul_one_div ε,Real.rpow_mul (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow (by positivity) hk (by norm_num)
  have he := ht.trans_le (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [Real.mul_self_sqrt (by positivity)] at he
  exact_mod_cast he

theorem separation (e : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ M : ℕ, ∀ [NeZero M], ∀ A Z : ℕ,
      M ≤ N^e → 1 ≤ A → A ≤ Z → Z ≤ N → Z ≤ M →
      (N:ℝ)^ε ≤ (peak N M A Z:ℝ) → ∀ d : Bool,
      (∀ mode : FourierLayer.Mode, ModelOK N M (slots M A Z) d mode ∧
        ∀ x : Fin N → ℕ, allowed M A Z x → Counts N M (slots M A Z) d mode x) ∧
      ∀ {J G : Type} [Fintype J] [Fintype G] (L p : ℕ)
        (T : PosFree.Model J G), T.blocks.length = 1 →
        ∀ S : Finset ℝ, #S ≤ 2^p → TraceWords.Fits S
          (PosFree.outputGrid (PortWord.base L)) T N M →
        (∀ x : Fin N → ℕ, allowed M A Z x →
          PosFree.output (PosFree.outputGrid (PortWord.base L)) T x =
            CountOracle.spec (CountOracle.policy d) M x) →
        PosFree.cost (CubeModel.network d N M (slots M A Z))
          (CubeModel.precision (CountStage.bitsFor N M)) < PosFree.cost T p := by
  filter_upwards [price_gap e ε hε] with n h
  intro _ m _ a z hm ha haz hz hz' hk d
  constructor
  · intro mode
    obtain ⟨h1,h2⟩ := band (N:=n) (M:=m) mode d ha haz
    exact ⟨h1,fun x hx => h2 x hx.1 hx.2.1 hx.2.2⟩
  · intro J G _ _ L p T h1 S hp hs hc
    have ht := (h m a z hm ha haz hz hz' hk).trans_le
      (WindowModel.lower ha haz hz hz' d T h1 S hp hs hc)
    rw [price_eq]
    have hp' : 0 < price n m (slots m a z) := by
      unfold price PortCompiler.width PortCompiler.numHeads CubeModel.precision
      have := (CountStage.parameters n m).1
      positivity
    omega

end WindowGap
