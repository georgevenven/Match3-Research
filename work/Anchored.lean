import Visible

/-!
A family of single-target layers indexed by the token at position zero.
When the token at position zero is held fixed across a split encoding,
the anchored layer obeys the same lower bound as a single visible layer.
-/
noncomputable section
namespace Anchored
open Finset DisjointCounts RealLower Visible

variable {N M H m p n : ℕ} [NeZero N]

abbrev Family (N M H m : ℕ) := ZMod M → Visible.Layer N M H m

def answers (A : Family N M H m) (x : Fin N → ZMod M) : Prop :=
  (A (x 0)).answers x

def bits (A : Family N M H m) (p : ℕ) : Prop :=
  ∀ z h o, ∃ s : Finset ℝ, #s ≤ 2^p ∧ ∀ x : Fin N → ZMod M, x 0 = z → (A z).coord x h o ∈ s

/-- A generic reduction from any split encoding with fixed token at position zero. -/
theorem reduction (A : Family N M H m) (hb : bits A p) (z : ZMod M)
    (S : Finset (Fin N)) (l r : Bits n → Fin N → ZMod M)
    (ht : ∀ a b, assemble S l r a b 0 = z)
    (hs : ∀ a b, answers A (assemble S l r a b) ↔ meets a b) :
    n ≤ 256 * (H * m * p) := by
  classical
  let L := A z
  let I := Fin H × Fin m
  let t := fun i : I => L.score i.1
  let v := fun i : I => L.val i.1 i.2
  let q := fun i : I => L.quant i.1 i.2
  let out := fun y : I → ℝ => L.out (fun h o => y (h, o))
  have hp : ∀ i, RatioProtocol.Fits
      (fun a b => mean (t i) (v i) (assemble S l r a b)) (q i) p := by
    intro i
    obtain ⟨s, hcard, hmem⟩ := hb z i.1 i.2
    apply le_trans _ hcard
    apply Finset.card_le_card
    intro y hy
    obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp hy
    exact hmem _ (ht a b)
  have hs' : ∀ a b, out (fun i => q i (mean (t i) (v i) (assemble S l r a b))) ↔ meets a b := by
    intro a b
    simpa [answers, ht a b, L, out, q, t, v, Layer.answers, Layer.coord] using hs a b
  have hl := RealLower.lower S l r t v q out (fun i => L.mono i.1 i.2) hp hs'
  simpa only [I, Fintype.card_prod, Fintype.card_fin] using hl

end Anchored
