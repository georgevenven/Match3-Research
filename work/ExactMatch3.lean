import Visible
import AllEncoding

/-!
The linear lower bound, with arbitrary internal precision, for all
moduli M > N. The restriction is on the information made visible to
the readout, coordinate by coordinate.
-/
noncomputable section
namespace ExactMatch3
open Finset DisjointCounts AllEncoding RealLower Visible

variable {N M H m p : ℕ} [NeZero N] [NeZero M]

theorem lower (hN : 5 ≤ N) (hm : N < M) (L : Layer N M H m) (hb : L.bits p)
    (hs : ∀ x : Fin N → ZMod M, x 0 = 1 →
      (L.answers x ↔ ∃ j l, x 0 + x j + x l = 0)) :
    (N-3)/2 ≤ 256 * (H * m * p) := by
  let S := univ.filter (fun j : Fin N => j.val ≤ k N)
  have heq : assemble S (left N M) (right N M) = xs N M := by
    funext a b j
    simp [S, assemble, xs]
  refine Visible.reduction L hb S (left N M) (right N M) ?_ ?_
  · rw [heq]
    exact target hN hm
  · rw [heq]
    exact fun a b => (hs _ (target hN hm a b)).trans (correct hN hm a b)

theorem linear (hN : 8 ≤ N) (hm : N < M) (L : Layer N M H m) (hb : L.bits p)
    (hs : ∀ x : Fin N → ZMod M, x 0 = 1 →
      (L.answers x ↔ ∃ j l, x 0 + x j + x l = 0)) :
    N ≤ 1024 * (H * m * p) := by
  have h := lower (by omega) hm L hb hs
  omega

end ExactMatch3
