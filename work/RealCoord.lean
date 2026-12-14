import Network

noncomputable section
namespace RealCoord
open Finset Grid

def coord {N : ℕ} (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e v : Fin N → ℝ) : ℝ :=
  let D := b + ∑ j ∈ s, e j
  q R (b * q R ((∑ j ∈ s, e j * v j) / D) / q R (b / D))

theorem coord_err {N : ℕ} {R : ℝ} (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hN : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b) (hpos : 0 < (#s:ℝ))
    {t e v : Fin N → ℝ} (ht : ∀ j, t j ≤ 0) (hv : ∀ j, |v j| ≤ 4 * R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    |coord R s b e v - SoftmaxSums.unnormSum s t v| ≤ R^13/R^192 := by
  let D := b + ∑ j ∈ s, e j
  let p := fun j => e j / D
  let a := q R (b / D)
  let r := q R ((∑ j ∈ s, e j * v j) / D)
  have hRpos : 0 < R := by linarith
  have h1s : (1 : ℝ) ≤ (#s : ℝ) := by
    have hs : 0 < #s := Nat.cast_pos.mp hpos
    exact_mod_cast Nat.succ_le_of_lt hs
  refine Coord.bound (p := p) (a := a) (r := r) (e := e) hr hb hN hf
    (fun j _ => ht j) (fun j _ => hv j) (fun j _ => he0 j) (fun j _ => he j)
    ?_ ?_ ?_ (q_err hr _)
  · intro j _
    simp only [p, D, sub_self, abs_zero]
    positivity
  · exact (q_err hr (b / D)).trans (div_le_div_of_nonneg_right hb (by positivity))
  · have hsum : ∑ j ∈ s, p j * v j = (∑ j ∈ s, e j * v j) / D := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      dsimp [p]
      ring
    rw [hsum]
    exact (q_err hr _).trans (div_le_div_of_nonneg_right h1s (by positivity))

end RealCoord
