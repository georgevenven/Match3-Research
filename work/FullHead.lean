import FixedMatch

/-!
Finite-precision softmax attention head over all `N` token positions, and its
exact equivalence under a disjoint partition `(g, r)` of `univ` to the masked
coordinate formula `FixedHeads.coord`.
-/

noncomputable section
open Grid Finset FixedHeads

namespace FullHead

def head {N : ℕ} (R : ℝ) (t v : Fin N → ℝ) : ℝ :=
  let e := fun j => q R (Real.exp (t j))
  let Z := ∑ j, e j
  ∑ j, q R (q R (e j / Z) * v j)

private theorem q_zero (R : ℝ) : q R 0 = 0 := by
  simp [q]

private theorem q_idem {R : ℝ} (h : q R 1 = 1) (x : ℝ) : q R (q R x) = q R x := by
  have hR : R ^ 192 ≠ 0 := by
    intro h0
    simp [q, h0] at h
  unfold q
  rw [div_mul_cancel₀ _ hR, Int.floor_intCast]

theorem grid_one (L : ℕ) : q ((2:ℝ)^L) 1 = 1 := by
  unfold q
  rw [one_mul]
  have hint : ((2 : ℝ) ^ L) ^ 192 = (((2 ^ L) ^ 192 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hint, Int.floor_natCast, Int.cast_natCast]
  exact div_self (by positivity)

theorem masked {N : ℕ} (R : ℝ) (h : q R 1 = 1) (g r : Finset (Fin N))
    (hd : Disjoint g r) (hc : g ∪ r = univ) (t v : Fin N → ℝ) :
    let s := fun j => if j ∈ g then t j else 0
    let b : ℝ := (r.card : ℝ)
    q R (b * head R s (fun j => if j ∈ g then v j else 0) /
      head R s (fun j => if j ∈ g then 0 else 1)) =
    FixedHeads.coord R g b (fun j => q R (Real.exp (t j))) v := by
  intro s b
  let e : Fin N → ℝ := fun j => q R (Real.exp (t j))
  let es : Fin N → ℝ := fun j => q R (Real.exp (s j))
  let D : ℝ := b + ∑ j ∈ g, e j
  have hes_g : ∀ j ∈ g, es j = e j := by
    intro j hj
    simp [es, e, s, hj]
  have hes_r : ∀ j ∈ r, es j = 1 := by
    intro j hj
    have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
    simp [es, s, hjg, h]
  have hZ : ∑ j : Fin N, es j = D := by
    rw [← hc, sum_union hd, sum_congr rfl hes_g, sum_congr rfl hes_r, sum_const,
      nsmul_eq_mul, mul_one, add_comm]
  have hnum : head R s (fun j => if j ∈ g then v j else 0) =
      ∑ j ∈ g, q R (q R (e j / D) * v j) := by
    unfold head
    change ∑ j : Fin N, q R (q R (es j / ∑ k : Fin N, es k) * (if j ∈ g then v j else 0)) = _
    rw [hZ, ← hc, sum_union hd]
    have hg : ∑ j ∈ g, q R (q R (es j / D) * (if j ∈ g then v j else 0)) =
        ∑ j ∈ g, q R (q R (e j / D) * v j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hes_g j hj, if_pos hj]
    have hr : ∑ j ∈ r, q R (q R (es j / D) * (if j ∈ g then v j else 0)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
      rw [if_neg hjg, mul_zero, q_zero]
    rw [hg, hr, add_zero]
  have hden : head R s (fun j => if j ∈ g then 0 else 1) = b * q R (1 / D) := by
    unfold head
    change ∑ j : Fin N, q R (q R (es j / ∑ k : Fin N, es k) * (if j ∈ g then 0 else 1)) = _
    rw [hZ, ← hc, sum_union hd]
    have hg : ∑ j ∈ g, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [if_pos hj, mul_zero, q_zero]
    have hr : ∑ j ∈ r, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = b * q R (1 / D) := by
      have hterm : ∀ j ∈ r, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = q R (1 / D) := by
        intro j hj
        have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
        rw [hes_r j hj, if_neg hjg, mul_one, q_idem h]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    rw [hg, hr, zero_add]
  rw [hnum, hden]
  rfl

end FullHead
