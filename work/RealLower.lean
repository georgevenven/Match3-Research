import RatioProtocol
import RealHead

/-!
Exact softmax with arbitrary real logits and values, followed by a
monotone scalar quantizer per exposed coordinate. The readout can be
arbitrary. The sequence in the reduction is assembled from two inputs
according to any fixed partition of its positions.
-/
noncomputable section
namespace RealLower
open Finset DisjointCounts RatioProtocol

variable {N n p : ℕ} {T I : Type}

def assemble (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (a b : Bits n) (j : Fin N) := if j ∈ S then l a j else r b j

def mean (t v : Fin N → T → ℝ) (x : Fin N → T) : ℝ :=
  (∑ j, Real.exp (t j (x j)) * v j (x j)) / ∑ j, Real.exp (t j (x j))

def sumAt (S : Finset (Fin N)) (u : Bits n → Fin N → T) (f : Fin N → T → ℝ)
    (a : Bits n) : ℝ := ∑ j ∈ S, f j (u a j)

theorem split (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (a b : Bits n) (f : Fin N → T → ℝ) :
    ∑ j, f j (assemble S l r a b j) = sumAt S l f a + sumAt Sᶜ r f b := by
  rw [← Finset.sum_add_sum_compl S]
  unfold sumAt
  congr 1
  · exact sum_congr rfl fun j hj => by simp [assemble, hj]
  · exact sum_congr rfl fun j hj => by simp [assemble, mem_compl.mp hj]

theorem comparable [NeZero N] (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (t v : Fin N → T → ℝ) :
    Comparable (fun a b => mean t v (assemble S l r a b)) := by
  let f := fun j u => Real.exp (t j u) * v j u
  let w := fun j u => Real.exp (t j u)
  have pos : ∀ a b, 0 < sumAt S l w a + sumAt Sᶜ r w b := by
    intro a b
    rw [← split]
    exact sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  have h := ratio (sumAt S l f) (sumAt S l w) (sumAt Sᶜ r f) (sumAt Sᶜ r w) pos
  change Comparable (fun a b =>
    (∑ j, f j (assemble S l r a b j)) / ∑ j, w j (assemble S l r a b j))
  simp_rw [split]
  exact h

theorem lower [NeZero N] [Fintype I] (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (t v : I → Fin N → T → ℝ) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, Fits (fun a b => mean (t i) (v i) (assemble S l r a b)) (q i) p)
    (hs : ∀ a b, out (fun i => q i (mean (t i) (v i) (assemble S l r a b))) ↔ meets a b) :
    n ≤ 256 * (Fintype.card I * p) :=
  RatioProtocol.lower _ q out (fun i => comparable S l r (t i) (v i)) hq hp hs

theorem monotone {R : ℝ} (hR : 0 < R) : Monotone (Grid.q R) := by
  intro x y h
  have hpow : 0 ≤ R^192 := (pow_pos hR _).le
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.floor_mono
    (mul_le_mul_of_nonneg_right h hpow))) hpow

/-- The grid-rounded exact weighted mean from the matrix upper bound. -/
theorem grid [NeZero N] [Fintype I] (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (R : ℝ) (hR : 0 < R) (t v : I → Fin N → T → ℝ) (out : (I → ℝ) → Prop)
    (hp : ∀ i, Fits (fun a b => mean (t i) (v i) (assemble S l r a b)) (Grid.q R) p)
    (hs : ∀ a b, out (fun i => RealHead.head R
      (fun j => t i j (assemble S l r a b j)) (fun j => v i j (assemble S l r a b j))) ↔
      meets a b) :
    n ≤ 256 * (Fintype.card I * p) :=
  lower S l r t v (fun _ => Grid.q R) out (fun _ => monotone hR) hp hs

end RealLower
