import SharedBank
import BlendMargins

/-!
Compress the synthesis pass by commuting the harmonic sum past the
source sum. Each source provides one complex value per head, regardless
of the number of harmonics. The public power-of-two scale prevents large
coefficients from entering the softmax weighted means.
-/
noncomputable section
namespace Blend
open Finset FourierLayer Balanced Grid SharedPhase SharedBank
variable {B P L N d : ℕ} {R : ℝ}

def scale (R : ℝ) := (R:ℂ)^132

def raw (R : ℝ) (L B : ℕ) (u : Fin (d+1) → ℂ) (h : ℕ) : ℂ :=
  ∑ t, wq R L B (t.val+1) h * u t

def value (R : ℝ) (L B : ℕ) (u : Fin (d+1) → ℂ) (h : ℕ) : ℂ :=
  qc R (raw R L B u h / scale R)

def target (z : ℂ) (u : Fin (d+1) → ℂ) : ℂ :=
  ∑ t, z^(t.val+1) * u t

def localSum (R : ℝ) (L B P T : ℕ) (u : Fin (d+1) → ℂ) : ℂ :=
  scale R * ∑ h ∈ range (48*L+1), (Real.exp (logit B P T h) : ℂ) * value R L B u h

def synth (mode : Mode) (g : Groups N) (R : ℝ) (L B P : ℕ)
    (T : Fin N → ℕ) (u : Fin N → Fin (d+1) → ℂ) : ℂ :=
  scale R * ∑ h ∈ range (48*L+1), sample mode g R B P T (fun j => value R L B (u j) h) h

theorem scale_norm (hr : 4 ≤ R) : ‖scale R‖ = R^132 := by
  simp [scale, abs_of_nonneg (by linarith : 0 ≤ R)]

theorem rate_le (ht : (d+1)*B ≤ L) (t : Fin (d+1)) : (t.val+1)*B ≤ L :=
  (Nat.mul_le_mul_right B t.isLt).trans ht

theorem le_sum {I : Type} (s : Finset I) {A b : ℝ} (hs : (#s:ℝ) ≤ A) (hb : 0 ≤ b)
    (f : I → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ A*b := by
  refine (norm_sum_le_of_le _ (n:=fun _ => b) hf).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hb

theorem card_terms (hk : (d:ℝ)+1 ≤ R) : (#(univ : Finset (Fin (d+1))) : ℝ) ≤ R := by
  simpa only [card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hk

theorem card_heads (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) :
    (#(range (48*L+1)):ℝ) ≤ R^5 := by rw [card_range,hR]; exact HeadError.card_le_pow_five hL

theorem value_bound (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (hk : (d:ℝ)+1 ≤ R)
    (ht : (d+1)*B ≤ L) (u : Fin (d+1) → ℂ) (hu : ∀ t, ‖u t‖ ≤ R)
    {h : ℕ} (hh : h ∈ range (48*L+1)) : ‖value R L B u h‖ ≤ 4*R^2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hs : ‖raw R L B u h‖ ≤ R*(R^130 * R) := by
    apply le_sum _ (card_terms hk) (by positivity)
    intro t _
    rw [norm_mul]
    exact mul_le_mul (wq_bound hL hR (rate_le ht t) hh) (hu t) (norm_nonneg _) (by positivity)
  have he := FixedRow.weight_err hr (raw R L B u h / scale R)
  have hy := (norm_sub_norm_le _ _).trans he
  rw [norm_div,scale_norm hr] at hy
  have hx := div_le_div_of_nonneg_right hs (show 0 ≤ R^132 by positivity)
  unfold value
  linarith only [hy,hx,BlendMargins.value hr]

theorem commute (hr : 4 ≤ R) (L B P T : ℕ) (u : Fin (d+1) → ℂ) :
    scale R * (∑ h ∈ range (48*L+1), (Real.exp (logit B P T h) : ℂ) *
      (raw R L B u h / scale R)) =
     ∑ t, gridCore R L B P (t.val+1) T * u t := by
  have hs : scale R ≠ 0 := norm_ne_zero_iff.mp (by rw [scale_norm hr]; positivity)
  simp only [gridCore, sum_mul]
  rw [sum_comm (s:=univ),mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_div_assoc, mul_div_cancel₀ _ hs]
  unfold raw
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem local_error [NeZero P] (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hk : (d:ℝ)+1 ≤ R) (hB : 0 < B) (ht : (d+1)*B ≤ L)
    {T : ℕ} (hT : T ≤ B*P) (u : Fin (d+1) → ℂ) (hu : ∀ t, ‖u t‖ ≤ R) :
    ‖localSum R L B P T u - target (ZMod.stdAddChar (T : ZMod P)) u‖ ≤ 1/R^7 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ t, gridCore R L B P (t.val+1) T * u t) _).trans ?_
  refine (add_le_add ?_ ?_).trans (BlendMargins.quant hr)
  · rw [← commute hr,localSum,← mul_sub, norm_mul,scale_norm hr,← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_sum _ (card_heads hL hR) (by positivity)
    intro h _
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul (exp_le _ _ _ _) (FixedRow.weight_err hr _) (norm_nonneg _)
      (by norm_num)).trans_eq (one_mul _)
  · rw [target,← sum_sub_distrib]
    apply le_sum _ (card_terms hk) (by positivity)
    intro t _
    rw [← sub_mul,norm_mul]
    exact mul_le_mul (grid_error hL hR hB (rate_le ht t) hT) (hu t) (norm_nonneg _) (by positivity)

theorem row_error [NeZero P] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hR : R = (2:ℝ)^L) (hn : (N:ℝ) ≤ R) (hk : (d:ℝ)+1 ≤ R)
    (hB : 0 < B) (hb : (B:ℝ) ≤ R) (hp : (P:ℝ) ≤ R) (ht : (d+1)*B ≤ L)
    (T : Fin N → ℕ) (hT : ∀ j, T j ≤ B*P)
    (u : Fin N → Fin (d+1) → ℂ) (hu : ∀ j t, ‖u j t‖ ≤ R) :
    ‖synth mode g R L B P T u -
      ∑ j, target (ZMod.stdAddChar (T j : ZMod P)) (u j)‖ ≤ 1/R^5 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ j, localSum R L B P (T j) (u j)) _).trans ?_
  refine (add_le_add ?_ ?_).trans (BlendMargins.row hr)
  · unfold synth localSum
    rw [← mul_sum, sum_comm (s:=univ),← mul_sub,norm_mul,scale_norm hr,← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_sum _ (card_heads hL hR) (by positivity)
    intro h hh
    exact sample_error mode g hL hR hn hb hp T hT _
      (fun j => value_bound hL hR hk ht (u j) (hu j) hh) h
  · rw [← sum_sub_distrib]
    have hc : (#(univ : Finset (Fin N)):ℝ) ≤ R := by simpa using hn
    exact le_sum _ hc (by positivity) _ (fun j _ => local_error hL hR hk hB ht (hT j) (u j) (hu j))
end Blend
