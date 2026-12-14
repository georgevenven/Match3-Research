import BoundaryLayer

/-!
Second convention. The exact softmax weighted mean is rounded once on
output. All inputs to the shared row maps remain finite. Both conventions
use the same projections, coefficient and slope grids, heads and width.
See ExactMatch3 and DepthGap for matching one-layer lower bounds.
-/
noncomputable section
namespace BoundaryTransformer
open MatrixHeads WireCount Finset Balanced Grid BoundaryLayer BoundaryBank Packed

variable {N M L C : ℕ}

def middle [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  Transformer.second M g (attend g L (fun j => Transformer.first C j (x j)) i)

def apply [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  Transformer.last M g (attend g L (middle g L C x) i)

def coeff (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  bank g ((2:ℝ)^L) L r x (fun _ => 1)

def sq (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  qc ((2:ℝ)^L) ((coeff g L x r)^2)

def slot (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (i : Fin N) (c : Fin C) : ℂ :=
  bank g ((2:ℝ)^L) L (x i) (fun j => (indexOf j c : ZMod M))
    (fun j => if indexOf j c < M then sq g L x (indexOf j c : ZMod M) else 0)

theorem apply_eq [NeZero N] [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (hm : M ≤ 2^L) (C : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    apply g L C x i = qc ((2:ℝ)^L) ((∑ c : Fin C, slot g L x i c) / (M:ℂ)) := by
  have hp : ∀ j, (Transformer.first C j (x j)).pos = j := fun _ => rfl
  have ht : ∀ j, (Transformer.first C j (x j)).tok ≤ 2^L := (Reachable.first hm C x).tok
  have hp' : ∀ j, (middle g L C x j).pos = j := by
    intro j
    simp only [middle, Transformer.second, copy_position g _ hp _ hL hn, Transformer.address_val]
  simp only [apply, Transformer.last, read_bank g L _ hp']
  simp only [middle, Transformer.second, copy_position g _ hp _ hL hn,
    copy_token g _ hp _ hL hn ht, read_bank g L _ hp]
  simp only [Transformer.first, ZMod.natCast_zmod_val]
  rfl

theorem coeff_bound [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖coeff g L x r - TwoRound.first L x r‖ ≤ 2/((2:ℝ)^L)^24 := by
  have hr := HeadError.four_le_two_pow hL
  exact BoundaryBank.error g hL rfl hn hm r x _ (fun _ => by rw [norm_one]; nlinarith)

theorem size [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖sq g L x r‖ ≤ 4*((2:ℝ)^L)^2 := by
  let R := (2:ℝ)^L
  have hr := HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by unfold R; exact_mod_cast hn
  have hA : ‖coeff g L x r - Match3.spectrum x r‖ ≤ 1/R^8 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (TwoRound.first L x r) _).trans
    ((add_le_add (coeff_bound g hL hn hm x r)
      (TwoRound.first_error (by omega : 0 < L) hm x r)).trans (Margins.first hr hn'))
  have hnorm : ‖coeff g L x r‖ ≤ R + 1/R^8 := by
    linarith [Match3.spectrum_bound x r, norm_sub_norm_le (coeff g L x r) (Match3.spectrum x r)]
  have hq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hd := (norm_sub_norm_le (sq g L x r) ((coeff g L x r)^2)).trans
    ((qc_err hr _).trans (FixedRow.eps hr (show 8 ≤ 190 by decide)))
  rw [norm_pow] at hd
  change ‖sq g L x r‖ ≤ 4*R^2
  linarith [Margins.size hr]

theorem count_error [NeZero N] [NeZero M] (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖apply g L C x i - (Match3.count x i : ℂ)‖ < 1/2 := by
  have hr := HeadError.four_le_two_pow hL
  apply TwoRound.robust_count hL rfl hn hm x i (coeff g L x) (sq g L x)
  · exact coeff_bound g hL hn hm x
  · intro r
    exact (qc_err hr _).trans (FixedRow.eps hr (by decide))
  · apply Packed.merge hr hc hc' x i (sq g L x) (slot g L x i)
    · intro c
      apply BoundaryBank.error g hL rfl hn hm
      intro j
      split
      · exact size g hL hn hm x _
      · rw [norm_zero]; positivity
    · rw [apply_eq g hL hn hm]
      exact (qc_err hr _).trans ((FixedRow.eps hr (show 24 ≤ 190 by decide)).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

theorem match3 [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (apply (halves hn) (FixedMatch.bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  have hL : 2 ≤ FixedMatch.bits N := le_max_left _ _
  have hm : 2*N ≤ 2^FixedMatch.bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact Match3.threshold x i _ (count_error _ hL (by omega) hm le_rfl (by omega) x i)

end BoundaryTransformer
