import OneLayer
import Transformer

/-!
Explicit size and depth comparison for N ≥ 2^48.
This threshold is only a convenient sufficient bound.
-/
noncomputable section
namespace Separation
open WireCount FixedMatch Balanced

variable {N M H m p L : ℕ}

def width (C L : ℕ) : ℕ :=
  max (Fintype.card (Feature C L))
    (max (Fintype.card (Inner L))
      (max (Fintype.card (Head C L)) (Fintype.card (Out C L))))

theorem near_linear [NeZero N] [NeZero M] (hn : 2 ≤ N) (h₁ : N < M) (h₂ : M ≤ 2*N)
    (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (Transformer.apply (halves hn) (bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  have he : 2*N ≤ 2 ^ bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact Transformer.all_moduli (L:=bits N) hn (le_max_left _ _) (by omega) (by omega) h₂ (by omega) x i

theorem upper [NeZero N] (hn : 2 ≤ N) :
    (∀ (x : Fin N → ZMod (2*N)) (i : Fin N),
      1/2 < (Transformer.apply (halves hn) (bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0) ∧
    width 2 (bits N) ≤ 600 * bits N ∧
    Fintype.card (Head 2 (bits N)) = 192 * bits N + 5 ∧
    width 2 (bits N) * (768*bits N) * Fintype.card (Head 2 (bits N)) * 2 ≤
      200000000 * (bits N)^3 := by
  have hl : 2 ≤ bits N := le_max_left _ _
  have hw := max_width (show 1 ≤ 2 by decide) hl
  refine ⟨Transformer.match3 hn, hw, ?_, ?_⟩
  · rw [card_head]
  · exact param_count_le (show 1 ≤ 2 by decide) hl hw le_rfl rfl

lemma cubic (hL : 49 ≤ L) : 2^31 * L^3 < 2^L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : 5*(n+1) ≤ 6*n := by omega
    have hf : (n+1)^3 ≤ 2*n^3 := by nlinarith [Nat.pow_le_pow_left he 3]
    rw [pow_succ 2 n]
    omega

lemma large (hn : 2^48 ≤ N) : 2^29 * (bits N)^3 < N := by
  have h1 : 48 < Nat.clog 2 (2*N) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have he := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < 2*N by omega)
  have hs : (Nat.clog 2 (2*N)).pred + 1 = bits N := by rw [Nat.pred_eq_sub_one]; unfold bits; omega
  have hlt := cubic (L:=bits N) (by unfold bits; omega)
  have hx : 2^(bits N) < 2*N*2 := by
    rw [← hs, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right he (by decide)
  omega

theorem too_small (hn : 2^48 ≤ N)
    (hm : m ≤ 600 * bits N) (hp : p ≤ 768 * bits N) (hh : H ≤ 192 * bits N + 5) :
    2 * H * (m+1) * (p + Nat.clog 2 N + 2) < Encoding.half N := by
  have hl : 2 ≤ bits N := le_max_left _ _
  have hc : Nat.clog 2 N ≤ bits N :=
    (Nat.clog_mono_right 2 (show N ≤ 2*N by omega)).trans (le_max_right _ _)
  have ht := large hn
  have hpos : 0 < (bits N)^3 := by positivity
  calc
    _ ≤ 2 * (195*bits N) * (601*bits N) * (770*bits N) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)
    _ = (2 * 195 * 601 * 770) * (bits N)^3 := by ring
    _ < Encoding.half N := by unfold Encoding.half; omega

/-- A single layer with the given width, number of heads, and word budget
fails on some sequence, even with arbitrary per-key scores and values at the
fixed output query, and even if all head outputs are shown to the decoder. -/
theorem one_layer_fails [NeZero N] (hn : 2^48 ≤ N)
    (hm : m ≤ 600 * bits N) (hp : p ≤ 768 * bits N) (hh : H ≤ 192 * bits N + 5)
    (R : ℝ) (t : OneLayer.Scores N H) (v : OneLayer.Values N H m)
    (out : (Fin H → Fin m → ℝ) → Prop)
    (massBound : ∀ x : Fin N → OneLayer.Token N, x 0 = 1 → ∀ h j,
      |OneLayer.E R t h j (x j)| ≤ (2:ℤ)^p)
    (termBound : ∀ x : Fin N → OneLayer.Token N, x 0 = 1 → ∀ h k j,
      |OneLayer.U R t v h k (OneLayer.denom R t x h) j (x j)| ≤ (2:ℤ)^p) :
    ∃ x : Fin N → OneLayer.Token N, x 0 = 1 ∧
      ¬ (out (OneLayer.result R t v x) ↔ ∃ j k, x 0 + x j + x k = 0) := by
  by_contra! h
  exact (Nat.not_le_of_gt (too_small hn hm hp hh))
    (OneLayer.lower (by omega) R t v out massBound termBound h)

end Separation
