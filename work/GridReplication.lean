import FullHead

/-!
Replicating every token position `r` times in `FullHead.head` does NOT leave the
head output invariant on the unchanged `R^(-192)` grid. Instead, while the
exponentiated scores `q R (Real.exp (t j))` stay on the `R^(-192)` grid, both
the normalized attention weights and the weighted value terms are rounded with
`each r R`, which truncates to the coarser grid of step `r / R^192`
(scale `R^192 / r`).
-/

noncomputable section
open Grid Finset

namespace GridReplication

variable {n r : ℕ}

def each (r : ℕ) (R x : ℝ) : ℝ :=
  r * q R (x / r)

def compact (r : ℕ) (R : ℝ) (t v : Fin n → ℝ) : ℝ :=
  let e := fun j => q R (Real.exp (t j))
  let Z := ∑ j, e j
  ∑ j, each r R (each r R (e j / Z) * v j)

theorem replicate (hr : 0 < r) (R : ℝ) (t v : Fin n → ℝ)
    (π : Fin (n * r) → Fin n)
    (hπ : ∀ f : Fin n → ℝ, (∑ a, f (π a)) = (r : ℝ) * ∑ i, f i) :
    FullHead.head R (t ∘ π) (v ∘ π) = compact r R t v := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold FullHead.head compact
  dsimp only [Function.comp_apply]
  let e : Fin n → ℝ := fun j => q R (Real.exp (t j))
  let Z : ℝ := ∑ j, e j
  have hZ : (∑ a : Fin (n * r), q R (Real.exp (t (π a)))) = (r : ℝ) * Z := hπ e
  rw [hZ]
  have hsum :
      (∑ a : Fin (n * r), q R (q R (q R (Real.exp (t (π a))) / ((r : ℝ) * Z)) * v (π a))) =
        (r : ℝ) * ∑ j : Fin n, q R (q R (e j / ((r : ℝ) * Z)) * v j) :=
    hπ (fun j => q R (q R (e j / ((r : ℝ) * Z)) * v j))
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (r : ℝ) * q R (q R (e j / ((r : ℝ) * Z)) * v j) =
    each r R (each r R (e j / Z) * v j)
  unfold each
  have h1 : e j / Z / (r : ℝ) = e j / ((r : ℝ) * Z) := by
    rw [div_div, mul_comm]
  have h2 : (r : ℝ) * q R (e j / Z / (r : ℝ)) * v j / (r : ℝ) =
      q R (e j / ((r : ℝ) * Z)) * v j := by
    rw [h1, mul_assoc, mul_div_cancel_left₀ _ hr0]
  rw [h2]

theorem scale (hr : 0 < r) (R x : ℝ) :
    each r R x = (⌊x * (R ^ 192 / r)⌋ : ℝ) / (R ^ 192 / r) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold each q
  have harg : x / (r : ℝ) * R ^ 192 = x * (R ^ 192 / (r : ℝ)) := by ring
  rw [harg]
  by_cases hR : R ^ 192 = 0
  · simp [hR]
  · field_simp [hr0, hR]

end GridReplication
