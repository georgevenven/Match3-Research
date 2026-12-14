import FullHead

/-!
End-to-end formula for the two rounds. All communication is via FullHead.head,
which takes an N-vector of dot-product scores and an N-vector of values.
Real heads with identical scores are coordinates of one vector-valued head.
The stored position may equivalently be copied along with the original token.

Fixed-point grid truncation is exact in this formalization. The conversion
to matrices, allocation of coordinates, and integer range count are described
in the accompanying note.
-/
noncomputable section
open Finset Grid FullHead FixedScores BinaryPhase Balanced Packed
namespace Network
variable {N M C L : ℕ} {R : ℝ}

def logits (g : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (j : Fin N) : ℝ :=
  ∑ t ∈ range L,
    (q R (slope L M h) * (bit a.val t : ℝ)) *
    (if j ∈ g then (((2^t * (b j).val) % M : ℕ) : ℝ) else 0)

theorem logits_eq (g : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) :
    logits g R L h a b = fun j => if j ∈ g then score R L a (b j) h else 0 := by
  funext j
  by_cases hj : j ∈ g <;> simp [logits, hj, FixedScores.dot]

/-- A coordinate of one normalized head followed by row-local recovery. -/
def component (g r : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℝ) : ℝ :=
  let t := logits g R L h a b
  let z := head R t (fun j => if j ∈ g then 0 else 1)
  let y := head R t (fun j => if j ∈ g then v j else 0)
  q R ((#r:ℝ) * y / z)

def pair (g r : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  (component g r R L h a b (fun j => (v j).re) : ℂ) +
  (component g r R L h a b (fun j => (v j).im) : ℂ) * Complex.I

theorem pair_eq (g r : Finset (Fin N)) (hd : Disjoint g r) (hc : g ∪ r = univ)
    (ho : q R 1 = 1) (L h : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    pair g r R L h a b v = FixedHeads.side R g (#r)
      (fun j => mass R L a (b j) h) v := by
  have he : ∀ u : Fin N → ℝ, component g r R L h a b u = FixedHeads.coord R g (#r)
      (fun j => mass R L a (b j) h) u := by
    intro u
    unfold component
    rw [logits_eq]
    exact masked R ho g r hd hc (fun j => score R L a (b j) h) u
  simp only [pair, he, FixedHeads.side]

def bank (g : Groups N) (R : ℝ) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), qc R (PhaseKernel.weight L h) *
    (pair g.left g.right R L h a b v + pair g.right g.left R L h a b v))

theorem bank_eq (g : Groups N) (ho : q R 1 = 1) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    bank g R L a b v = FixedRow.run g R L a b v := by
  have hswap : g.right ∪ g.left = univ := by rw [union_comm, g.cover]
  simp only [bank, pair_eq _ _ g.disjoint g.cover ho,
    pair_eq _ _ g.disjoint.symm hswap ho, FixedRow.run, FixedHeads.approxMoment]

def keep (L : ℕ) (i : Fin N) (x : Fin N → ℕ) : ℕ :=
  ⌊head ((2:ℝ)^L) (fun j : Fin N => -192 * (L:ℝ) * ((i.val:ℝ) - j.val)^2)
      (fun j => (x j:ℝ))⌋₊

theorem truncate_nat (L a : ℕ) : q ((2:ℝ)^L) a = a := by
  unfold q
  have he : ((2:ℝ)^L)^192 = (((2^L)^192 : ℕ) : ℝ) := by push_cast; rfl
  rw [he, ← Nat.cast_mul, Int.floor_natCast, Int.cast_natCast, Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]

theorem keep_eq (hL : 2 ≤ L) (i : Fin N) (x : Fin N → ℕ) : keep L i x = x i := by
  simp only [keep, head, q_exp_indicator hL rfl, Fin.val_inj]
  have hz : q ((2:ℝ)^L) 0 = 0 := by simp [q]
  simp only [sum_ite_eq, mem_univ, if_true, div_one]
  rw [sum_eq_single i]
  · simp [grid_one, truncate_nat]
  · intro j _ h
    simp [Ne.symm h, hz]
  · simp

/-- A real-data row with C frequency slots. The square is local. -/
def middle (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (p : Fin N) (c : Fin C) : ℂ :=
  let R := (2:ℝ)^L
  let r := keep L p Fin.val + c.val * N
  if r < M then qc R ((bank g R L (indexOf p c : ZMod M) x (fun _ => 1))^2) else 0

/-- The 2nd bank uses only locally retained data and first-layer results. -/
def compute (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  let R := (2:ℝ)^L
  let a : ZMod M := (keep L i (fun j => (x j).val) : ZMod M)
  qc R ((∑ c : Fin C, bank g R L a
    (fun p => ((keep L p Fin.val + c.val * N : ℕ) : ZMod M))
    (fun p => middle g L x p c)) / (M:ℂ))

theorem compute_eq [NeZero M] (g : Groups N) (hL : 2 ≤ L)
    (x : Fin N → ZMod M) (i : Fin N) :
    compute g L C x i = FixedMatch.result g ((2:ℝ)^L) L C x i := by
  simp only [compute, middle, keep_eq hL, ZMod.natCast_zmod_val, bank_eq g (grid_one L),
    FixedMatch.result, FixedMatch.stageTwo, FixedMatch.square, FixedMatch.stageOne, indexOf]

theorem all_moduli [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L) (hn' : N ≤ 2^L)
    (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (compute (halves hn) L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [compute_eq _ hL]
  exact FixedMatch.decision _ hL rfl hn' hm hc hc' x i

/-- Main theorem. Two frequency slots at every position suffice for modulus 2N. -/
theorem match3 [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (compute (halves hn) (FixedMatch.bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  rw [compute_eq _ (show 2 ≤ FixedMatch.bits N from le_max_left _ _)]
  exact FixedMatch.two_slots hn x i

end Network
