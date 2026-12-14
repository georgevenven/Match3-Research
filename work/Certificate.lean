import Growth
import Reachable
import HeadWords
import ProjectionBounds
import RangeBudget

/-!
Entrypoint for the two-layer construction and bit bounds.
The one-layer comparison uses the same grid and the same two kinds of
bounded summands. It even allows arbitrary scalar scores for the fixed
target and access to each head separately.
-/
noncomputable section
namespace Certificate
open SparseLayer WireCount MatrixHeads Grid Balanced FixedMatch Separation

variable {N M L C : ℕ}

def logit (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (i : Fin N) (h : Head C L) (j : Fin N) : ℝ :=
  ∑ t : Inner L, project (embed g L (x i)) (Q M ((2:ℝ)^L) h t) *
    project (embed g L (x j)) (K h t)

def val (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (h : Head C L) (o : Out C L) (j : Fin N) : ℝ :=
  project (embed g L (x j)) (route W h o)

/-- Magnitudes in integer ticks on a 192L fractional-bit grid. -/
structure Within (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) : Prop where
  exponential : ∀ i h j,
    |OneLayer.mass ((2:ℝ)^L) (logit g L x i h j)| ≤ (2:ℤ)^(384*L)
  weighted : ∀ i h o j, |OneLayer.term ((2:ℝ)^L) (logit g L x i h j) (val g L x h o j)
    (∑ k, OneLayer.mass ((2:ℝ)^L) (logit g L x i h k))| ≤ (2:ℤ)^(384*L)
  output : ∀ i o, ∃ z : ℤ, |z| ≤ (2:ℤ)^(384*L) ∧
    run g L x i o = (z:ℝ)/((2:ℝ)^L)^192

theorem within (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) : Within g L x := by
  have hv (h : Head C L) (o : Out C L) (j : Fin N) :
      |val g L x h o j| ≤ 4*((2:ℝ)^L)^2 :=
    ProjectionBounds.val_bound g hL rfl hn (x j) (hx.tok j) (hx.val j) h o
  constructor
  · exact fun i h j => HeadWords.mass hL rfl (ProjectionBounds.nonpos g hL rfl (x i) (x j) h)
  · exact fun i h o j => HeadWords.term hL rfl (logit g L x i h) _ (hv h o) j
  · rintro i ⟨h,k⟩
    have he := HeadWords.output hL rfl hn (logit g L x i h) _ (hv h (h,k))
    unfold run
    rw [layer_route]
    have hev : val g L x h (h,k) = fun j => project (embed g L (x j)) (W h k) := by
      funext j
      simp [val, route]
    rw [hev] at he
    exact he

/-- The actual two-layer matrices fit the mass and term bounds used by
OneLayer.lower. The readout is within a half-unit of the ordered count. -/
theorem two_layers [NeZero N] [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L)
    (hn' : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) :
    Within (halves hn) L (fun i => Transformer.first C i (x i)) ∧
    Within (halves hn) L (Transformer.mid (halves hn) L C x) ∧
    ∀ i, ‖Transformer.apply (halves hn) L C x i - (Match3.count x i : ℂ)‖ < 1/2 ∧
      (1/2 < (Transformer.apply (halves hn) L C x i).re ↔ ∃ j k, x i + x j + x k = 0) := by
  refine ⟨within _ hL hn' _ (Reachable.first hm C x),
    within _ hL hn' _ (Reachable.second _ hL hn' hm C x), fun i =>
    ⟨Transformer.count_error hn hL hn' hm hc hc' x i,
      Transformer.all_moduli hn hL hn' hm hc hc' x i⟩⟩

/-- A uniform-in-input, subpolynomial-resource family at M = 2N.
The position is a public part of every input row. -/
theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ hn : 2 ≤ N, ∃ _nz : NeZero N,
      ((width 2 (bits N) * (768*bits N) * Fintype.card (Head 2 (bits N)) * 2 : ℕ) : ℝ)
        < (N:ℝ)^δ ∧
      ∀ (x : Fin N → ZMod (2*N)),
        Within (halves hn) (bits N) (fun i => Transformer.first 2 i (x i)) ∧
        Within (halves hn) (bits N) (Transformer.mid (halves hn) (bits N) 2 x) ∧
        ∀ i, 1/2 < (Transformer.apply (halves hn) (bits N) 2 x i).re ↔
          ∃ j k, x i + x j + x k = 0 := by
  filter_upwards [Growth.subpower δ hδ, Filter.eventually_ge_atTop 2] with N he hn
  letI : NeZero N := ⟨by omega⟩
  refine ⟨hn, inferInstance, lt_of_le_of_lt ?_ he, ?_⟩
  · exact_mod_cast (Separation.upper hn).2.2.2
  · intro x
    have hm : 2*N ≤ 2 ^ bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hw := two_layers (L:=bits N) (C:=2) hn (le_max_left _ _)
      (by omega) hm le_rfl (by omega) x
    exact ⟨hw.1, hw.2.1, fun i => (hw.2.2 i).2⟩

end Certificate
