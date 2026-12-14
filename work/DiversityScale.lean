import DiversityBand
import CubeGap

/-! Continuous envelopes of the exact integer slot counts. -/
noncomputable section
namespace DiversityScale
open Diversity
variable {N M D : ℕ}

def scale (m d : ℝ) := min (Real.sqrt d) (m/d)
def envelope (n m : ℝ) := min (Real.sqrt n) (m^((1:ℝ)/3))

theorem local_eq (M : ℕ) (hd : 0 < D) :
    localSlots M D = ⌈scale M D⌉₊ := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd
  have he (b : ℕ) : localSlots M D ≤ b ↔ ⌈scale M D⌉₊ ≤ b := by
    rw [local_le hd,Nat.ceil_le,scale,min_le_iff,Real.sqrt_le_left (Nat.cast_nonneg _),div_le_iff₀ hp]
    norm_cast
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem regime (M D : ℕ) (hd : 0 < D) :
    Real.sqrt D ≤ (M:ℝ)/D ↔ D^3 ≤ M^2 := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast hd
  rw [Real.sqrt_le_left (by positivity),div_pow,le_div_iff₀ (by positivity),
    ← pow_succ']
  norm_cast

theorem cube (m : ℝ) (hm : 0 ≤ m) : (m^((1:ℝ)/3))^3 = m := by
  rw [← Real.rpow_mul_natCast hm]
  norm_num

theorem upper (N M : ℕ) :
    uniform N M ≤ ⌈envelope N M⌉₊ := by
  let b := ⌈envelope N M⌉₊
  have h : min (Real.sqrt N) ((M:ℝ)^((1:ℝ)/3)) ≤ (b:ℝ) := Nat.le_ceil _
  rw [uniform_le]
  rcases min_le_iff.mp h with h | h
  · left
    exact_mod_cast (Real.sqrt_le_left (Nat.cast_nonneg b)).mp h
  · have hm : M ≤ b^3 := by
      have hc := pow_le_pow_left₀ (by positivity) h 3
      rw [cube M (Nat.cast_nonneg _)] at hc
      exact_mod_cast hc
    right
    exact hm.trans (by dsimp [b]; nlinarith)

theorem lower (N M : ℕ) :
    ⌈envelope N M⌉₊ ≤ uniform N M + 1 := by
  let b := uniform N M
  rw [Nat.ceil_le,envelope,min_le_iff]
  rcases (uniform_le (N:=N) (M:=M)).mp le_rfl with h|h
  · left
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast h.trans (Nat.pow_le_pow_left (Nat.le_succ b) 2)
  · right
    have hm : M ≤ (b+1)^3 := by apply h.trans; dsimp [b]; nlinarith
    by_contra! hh
    have hh' := pow_lt_pow_left₀ hh (by positivity) (by decide : (3:ℕ) ≠ 0)
    rw [cube M (Nat.cast_nonneg _)] at hh'
    exact (not_lt.mpr hm) (by exact_mod_cast hh')

theorem crossover_exact (M : ℕ) (hm : 0 < M) :
    let t := (M:ℝ)^((1:ℝ)/3)
    scale M (t^2) = t ∧ ∀ d : ℝ, 0 < d → scale M d ≤ t := by
  let t := (M:ℝ)^((1:ℝ)/3)
  have ht : 0 < t := by unfold t; positivity
  have he : t^3 = M := cube _ (by positivity)
  constructor
  · change min (Real.sqrt (t^2)) ((M:ℝ)/t^2) = t
    rw [Real.sqrt_sq ht.le,div_eq_of_eq_mul (pow_ne_zero 2 ht.ne')
      (show (M:ℝ) = t * t^2 by rw [← he];ring),min_self]
  · intro d hd
    rw [scale,min_le_iff,Real.sqrt_le_left ht.le,div_le_iff₀ hd]
    rcases le_total d (t^2) with h|h
    · exact .inl h
    · right
      exact (show (M:ℝ) = t*t^2 from he.symm.trans (by ring)).trans_le
        (mul_le_mul_of_nonneg_left h ht.le)

theorem power_min (n : ℝ) (hn : 1 ≤ n) (a b : ℝ) :
    min (n^a) (n^b) = n^(min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (Real.rpow_le_rpow_of_exponent_le hn h)]
  · rw [min_eq_right h,min_eq_right (Real.rpow_le_rpow_of_exponent_le hn h)]

theorem exponents (n : ℝ) (hn : 1 ≤ n) (α β : ℝ) :
    scale (n^α) (n^β) = n^(min (β/2) (α-β)) ∧
    envelope n (n^α) = n^(min (1/2) (α/3)) := by
  have hp : 0 < n := by linarith
  unfold scale envelope
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_sub hp,div_eq_mul_one_div β,div_eq_mul_one_div α]
  exact ⟨power_min n hn _ _,power_min n hn _ _⟩

end DiversityScale
