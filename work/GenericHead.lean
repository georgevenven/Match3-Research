import FourierLayer

/-!
A generic masked-softmax head and balanced two-piece moment recovery,
shared across both arithmetic modes (`fixed` and `boundary`).
-/
noncomputable section
namespace GenericHead
open Finset Grid Balanced FourierLayer

def head {N : ℕ} (mode : Mode) (R : ℝ) (t v : Fin N → ℝ) : ℝ :=
  match mode with
  | .fixed => FullHead.head R t v
  | .boundary => RealHead.head R t v

def expVal (mode : Mode) (R z : ℝ) : ℝ :=
  match mode with
  | .fixed => q R (Real.exp z)
  | .boundary => Real.exp z

def piece {N : ℕ} (mode : Mode) (R : ℝ) (s r : Finset (Fin N)) (t : Fin N → ℝ)
    (v : Fin N → ℂ) : ℂ :=
  let score := fun j => if j ∈ s then t j else 0
  let flag := head mode R score (fun j => if j ∈ s then 0 else 1)
  let re := q R ((#r : ℝ) * head mode R score (fun j => if j ∈ s then (v j).re else 0) / flag)
  let im := q R ((#r : ℝ) * head mode R score (fun j => if j ∈ s then (v j).im else 0) / flag)
  (re : ℂ) + (im : ℂ) * Complex.I

def moment {N : ℕ} (mode : Mode) (g : Groups N) (R : ℝ) (t : Fin N → ℝ) (v : Fin N → ℂ) : ℂ :=
  piece mode R g.left g.right t v + piece mode R g.right g.left t v

private theorem boundary_coord {N : ℕ} {s r : Finset (Fin N)} (hd : Disjoint s r)
    (hc : s ∪ r = univ) (R : ℝ) (t v : Fin N → ℝ) :
    let score := fun j => if j ∈ s then t j else 0
    q R ((#r : ℝ) * RealHead.head R score (fun j => if j ∈ s then v j else 0) /
      RealHead.head R score (fun j => if j ∈ s then 0 else 1)) =
    RealCoord.coord R s (#r) (fun j => Real.exp (t j)) v := by
  have hr : (fun j => if j ∈ s then (0 : ℝ) else 1) = (fun j => if j ∈ r then 1 else 0) := by
    funext j
    have hu : j ∈ s ∪ r := hc.symm ▸ mem_univ j
    rcases mem_union.mp hu with hs | hr
    · simp [hs, disjoint_left.mp hd hs]
    · simp [hr, disjoint_right.mp hd hr]
  dsimp only
  rw [hr]
  unfold RealHead.head
  rw [← hc, SoftmaxSums.softmaxValue_eq_union_sum hd, SoftmaxSums.softmaxRef_eq_union_sum hd]
  rfl

private theorem piece_fixed {N : ℕ} {R : ℝ} (ho : q R 1 = 1) {s r : Finset (Fin N)}
    (hd : Disjoint s r) (hc : s ∪ r = univ) (u : Fin N → ℝ) (v : Fin N → ℂ) :
    piece .fixed R s r u v =
      FixedHeads.side R s (#r) (fun j => expVal .fixed R (u j)) v := by
  unfold piece head expVal FixedHeads.side
  dsimp only
  rw [FullHead.masked R ho s r hd hc u (fun j => (v j).re),
    FullHead.masked R ho s r hd hc u (fun j => (v j).im)]

private theorem piece_boundary {N : ℕ} {R : ℝ} {s r : Finset (Fin N)}
    (hd : Disjoint s r) (hc : s ∪ r = univ) (u : Fin N → ℝ) (v : Fin N → ℂ) :
    piece .boundary R s r u v =
      BoundaryBank.halfMoment R s (#r) (fun j => expVal .boundary R (u j)) v := by
  unfold piece head expVal BoundaryBank.halfMoment
  dsimp only
  rw [boundary_coord hd hc R u (fun j => (v j).re),
    boundary_coord hd hc R u (fun j => (v j).im)]

private theorem piece_err {N : ℕ} {R : ℝ} (mode : Mode) (hr : 4 ≤ R) (ho : q R 1 = 1)
    {s r : Finset (Fin N)} (hd : Disjoint s r) (hc : s ∪ r = univ)
    (hs : 0 < (#s : ℝ)) (hr' : 0 < (#r : ℝ))
    (hn : (#s : ℝ) + (#r : ℝ) ≤ R) (hf : ((#s : ℝ) + (#r : ℝ)) / 3 ≤ (#r : ℝ))
    (t u : Fin N → ℝ) (v : Fin N → ℂ) (ht : ∀ j, t j ≤ 0) (hv : ∀ j, ‖v j‖ ≤ 4 * R ^ 2)
    (he : ∀ j, |expVal mode R (u j) - Real.exp (t j)| ≤ R ^ 3 / R ^ 192) :
    ‖piece mode R s r u v - Transforms.recovered s t v (#r)‖ ≤
      R ^ 13 / R ^ 192 + R ^ 13 / R ^ 192 := by
  cases mode with
  | fixed =>
    rw [piece_fixed ho hd hc]
    exact FixedHeads.side_err hr (one_le hr') hn hf ht hv
      (fun j => q_nonneg hr (Real.exp_pos _).le) he
  | boundary =>
    rw [piece_boundary hd hc]
    exact BoundaryBank.halfMoment_err hr hs (one_le hr') hn hf ht hv
      (fun j => (Real.exp_pos _).le) he

theorem error {N : ℕ} {R : ℝ} (mode : Mode) (g : Groups N) (hr : 4 ≤ R) (ho : q R 1 = 1)
    (hn : (N : ℝ) ≤ R) (t u : Fin N → ℝ) (v : Fin N → ℂ) (ht : ∀ j, t j ≤ 0)
    (hv : ∀ j, ‖v j‖ ≤ 4 * R ^ 2)
    (he : ∀ j, |expVal mode R (u j) - Real.exp (t j)| ≤ R ^ 3 / R ^ 192) :
    ‖moment mode g R u v - ∑ j, (Real.exp (t j) : ℂ) * v j‖ ≤ 1 / R ^ 170 := by
  have hp : 0 < R := by linarith
  have hc : (#g.left : ℝ) + #g.right = (N : ℝ) := by exact_mod_cast card_pair g
  have hl : (N : ℝ) ≤ 3 * (#g.left : ℝ) := by exact_mod_cast g.left_big
  have hr' : (N : ℝ) ≤ 3 * (#g.right : ℝ) := by exact_mod_cast g.right_big
  have hu := piece_err mode hr ho g.disjoint g.cover g.leftpos g.rightpos
    (by linarith) (by linarith) t u v ht hv he
  have hw := piece_err mode hr ho g.disjoint.symm (by rw [union_comm]; exact g.cover)
    g.rightpos g.leftpos (by linarith) (by linarith) t u v ht hv he
  have hsum : Transforms.recovered g.left t v (#g.right) +
      Transforms.recovered g.right t v (#g.left) = ∑ j, (Real.exp (t j) : ℂ) * v j := by
    rw [Transforms.recovered_eq _ _ _ g.rightpos, Transforms.recovered_eq _ _ _ g.leftpos,
      ← sum_union g.disjoint, g.cover]
  rw [← hsum]
  unfold moment
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hu hw).trans ?_)
  have h9 : 4 ≤ R ^ 9 := hr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by decide))
  field_simp
  linarith

end GenericHead
