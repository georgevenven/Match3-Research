import GT
import RankCode

/-!
An arbitrary monotone scalar quantizer with at most 2^p attained values
can be simulated by p comparisons on any finite input family. No bit cost
or boundedness assumption is imposed on the private real numbers.
-/
noncomputable section
namespace RatioProtocol
open Finset QueryTree DisjointCounts

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {n p : ℕ}

/-- A superlevel set is one comparison of two local reals. -/
def Comparable (y : X → Y → ℝ) : Prop :=
  ∀ b : ℝ, ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x z, b ≤ y x z ↔ g z ≤ f x

omit [Fintype X] [Fintype Y] in
theorem ratio (A C : X → ℝ) (B D : Y → ℝ) (h : ∀ x z, 0 < C x + D z) :
    Comparable (fun x z => (A x + B z) / (C x + D z)) := by
  intro b
  refine ⟨fun x => A x - b * C x, fun z => b * D z - B z, fun x z => ?_⟩
  rw [le_div_iff₀ (h x z)]
  constructor <;> intro hh <;> linarith

def Fits (y : X → Y → ℝ) (q : ℝ → ℝ) (p : ℕ) : Prop :=
  #(univ.image (fun z : X × Y => q (y z.1 z.2))) ≤ 2^p

theorem simulate (y : I → X → Y → ℝ) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hc : ∀ i, Comparable (y i)) (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, Fits (y i) (q i) p) :
    ∃ tree : Tree X Y Prop (Fintype.card I * p), ∀ x z,
      tree.run x z ↔ out (fun i => q i (y i x z)) := by
  choose v r hv hr ht using fun i => RankCode.code (fun a : X × Y => y i a.1 a.2)
    (q i) (hq i) p (hp i)
  have hu : ∀ i (t : ℕ), ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x z,
      t ≤ v i (x,z) ↔ g z ≤ f x := by
    intro i t
    obtain ⟨b,hb⟩ := ht i t
    obtain ⟨f,g,hfg⟩ := hc i b
    exact ⟨f,g,fun x z => (hb (x,z)).trans (hfg x z)⟩
  obtain ⟨tree,htr⟩ := QueryTree.simulate (fun i x z => v i (x,z)) p
    (fun i x z => hv i (x,z)) hu (fun a => out (fun i => r i (a i)))
  refine ⟨tree, fun x z => ?_⟩
  simpa only [hr] using htr x z

theorem lower (y : I → Bits n → Bits n → ℝ) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hc : ∀ i, Comparable (y i)) (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, Fits (y i) (q i) p)
    (hs : ∀ a b, out (fun i => q i (y i a b)) ↔ meets a b) :
    n ≤ 256 * (Fintype.card I * p) := by
  obtain ⟨t, ht⟩ := simulate y q out hc hq hp
  exact GT.lower t fun a b => (ht a b).trans (hs a b)

end RatioProtocol
