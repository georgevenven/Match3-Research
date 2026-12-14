import Embedding
import RealPairs

/-! The pair window, exact real normalization, and only an output quantizer.
The public receiver is fixed at site zero. Both index conventions are included.
The two implications permit any treatment of witnesses with repeated indices.
-/
noncomputable section
namespace Triadic.RealPairs
open Triadic.Embedding

variable {N w p : ℕ} [NeZero N] {I : Type} [Fintype I]

def atTarget (E : I → Finset (Fin N × Fin N))
    (u d : I → LocalPair N (Token N)) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (x : Fin N → Token N) : Prop :=
  out (fun i => q i ((∑ e ∈ E i, u i e (x e.1) (x e.2)) /
                      ∑ e ∈ E i, d i e (x e.1) (x e.2)))

/-- A one-layer all-output solver needs this budget even at the first position. -/
theorem real_window_lower (hN : 4 ≤ N) (hw : w + 1 ≤ N)
    (E : I → Finset (Fin N × Fin N))
    (u d : I → LocalPair N (Token N)) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (he : ∀ i, ∀ e ∈ E i, inWindow w e.1 e.2)
    (hd : ∀ i, ∀ x : Fin N → Token N, x 0 = 1 → 0 < ∑ e ∈ E i, d i e (x e.1) (x e.2))
    (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, RatioProtocol.Fits
      (read (encode N w (halfGap N w)) (E i) (u i) (d i)) (q i) p)
    (hs : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → atTarget E u d q out x)
    (hr : ∀ x : Fin N → Token N, x 0 = 1 → atTarget E u d q out x → ReuseMatch N x 0) :
    N ≤ w + 2 + 512 * (Fintype.card I * p) := by
  let k := halfGap N w
  have hsep (i : I) : Separate (encode N w k) (E i) := by
    apply gap_separates (l := k+1) (w := w)
    · intro j hj a b b'
      have h : j.val ≤ k + w := by omega
      exact (encode_eq_leftTok a b j h).trans (encode_eq_leftTok a b' j h).symm
    · intro j hj a a' b
      exact (encode_eq_rightTok a b j hj).trans (encode_eq_rightTok a' b j hj).symm
    · exact fun e h => inWindow_iff.mp (he i e h)
  have hk : k ≤ 256 * (Fintype.card I * p) :=
    lower (encode N w k) E u d q out hsep (fun i a b => hd i _ (encode_target a b))
      hq hp (between_iff_intersects hN (two_mul_halfGap_add_le hw) (atTarget E u d q out) hs hr)
  have h0 := le_add_two_mul_halfGap N w
  unfold k at hk
  omega

#print axioms real_window_lower
end Triadic.RealPairs
