import RealLower

/-!
A single target, with its own token fixed. Allow each score and each
value to be an arbitrary function of the position and the token there.
Thus positions, biases and arbitrary local preprocessing are covered.
-/
noncomputable section
namespace Visible
open Finset DisjointCounts RealLower

variable {N M H m p n : ℕ}

structure Layer (N M H m : ℕ) where
  score : Fin H → Fin N → ZMod M → ℝ
  val : Fin H → Fin m → Fin N → ZMod M → ℝ
  quant : Fin H → Fin m → ℝ → ℝ
  mono : ∀ h o, Monotone (quant h o)
  out : (Fin H → Fin m → ℝ) → Prop

def Layer.coord (L : Layer N M H m) (x : Fin N → ZMod M) (h : Fin H) (o : Fin m) :=
  L.quant h o (mean (L.score h) (L.val h o) x)

def Layer.answers (L : Layer N M H m) (x : Fin N → ZMod M) := L.out (L.coord x)

def Layer.bits [NeZero N] (L : Layer N M H m) (p : ℕ) :=
  ∀ h o, ∃ s : Finset ℝ, #s ≤ 2^p ∧ ∀ x : Fin N → ZMod M, x 0 = 1 → L.coord x h o ∈ s

/-- A generic reduction from any split encoding with target token one. -/
theorem reduction [NeZero N] (L : Layer N M H m) (hb : L.bits p)
    (S : Finset (Fin N)) (l r : Bits n → Fin N → ZMod M)
    (ht : ∀ a b, assemble S l r a b 0 = 1)
    (hs : ∀ a b, L.answers (assemble S l r a b) ↔ meets a b) :
    n ≤ 256 * (H * m * p) := by
  classical
  let I := Fin H × Fin m
  let t := fun i : I => L.score i.1
  let v := fun i : I => L.val i.1 i.2
  let q := fun i : I => L.quant i.1 i.2
  let out := fun y : I → ℝ => L.out (fun h o => y (h,o))
  have hp : ∀ i, RatioProtocol.Fits
      (fun a b => mean (t i) (v i) (assemble S l r a b)) (q i) p := by
    intro i
    obtain ⟨s,hcard,hmem⟩ := hb i.1 i.2
    apply le_trans _ hcard
    apply Finset.card_le_card
    intro z hz
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
    exact hmem _ (ht a b)
  have hl := RealLower.lower S l r t v q out (fun i => L.mono i.1 i.2) hp hs
  simpa only [I, Fintype.card_prod, Fintype.card_fin] using hl

end Visible
