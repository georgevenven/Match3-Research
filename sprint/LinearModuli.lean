import FiniteGroups

/-!
An explicit corollary of Volume I for Boolean Match3 with public row indices.
The same fixed slot count C works uniformly on the range N < M ≤ C * N.
The two rounding modes are quantified separately inside FiniteGroups.Good.
The input to SharedNetwork.first includes a position even on repeated symbols.
-/
noncomputable section
namespace LinearModuli
open OrderBudget FiniteGroups SharedCertificate Filter

/-- The actual two-layer resource product m p H times the depth 2. -/
def resources (N M C : ℕ) : ℕ :=
  cost (Fin (base N M)) C (bits N M 2)

theorem precision {N M C : ℕ} (hn : 3 ≤ N) (hc : C ≤ N) (hm : M ≤ C*N) :
    bits N M 2 ≤ 6 * FixedMatch.bits N := by
  have hb : 2 ≤ FixedMatch.bits N := le_max_left ..
  have hpow : 2*N ≤ 2^FixedMatch.bits N :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  have hm' : max M (N+3) ≤ 2^(2 * FixedMatch.bits N) := by
    rw [mul_comm, pow_mul]
    refine le_trans (b := (2*N)^2) ?_ (Nat.pow_le_pow_left hpow _)
    have := hm.trans (Nat.mul_le_mul_right N hc)
    exact max_le (by nlinarith) (by nlinarith)
  have hu : base N M ≤ 2 * FixedMatch.bits N := max_le (by omega)
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm')
  unfold bits
  omega

/-- The order-three, reuse-allowed bit at every row, with both rounding modes.
The Good certificate additionally contains the exact counts and safety bounds. -/
theorem linear_range {N M C : ℕ} [NeZero M] [NeZero N] (hn : 3 ≤ N)
    (hc : C ≤ N) (hlo : N < M) (hhi : M ≤ C*N) :
    Good (N:=N) (CyclicChart.chart M _ (base_le N M)) C 2 (Equiv.refl _) ∧
    resources N M C ≤ 10800000000 * C^2 * (FixedMatch.bits N)^3 ∧
    ∀ (mode : FourierLayer.Mode) (x : Fin N → ZMod M) (i : Fin N),
      1/2 < (SharedNetwork.network (CyclicChart.chart M _ (base_le N M))
        mode (Balanced.halves (by omega : 2 ≤ N)) (bits N M 2) C
        (Equiv.refl _) (SharedRepeat.rule (bits N M 2) 2) x i).re ↔
        ∃ j k, x i + x j + x k = 0 := by
  have hg := FiniteGroups.cyclic hhi (hc.trans hlo.le) 2
  refine ⟨hg, hg.2.1.trans ?_, ?_⟩
  · calc
      _ ≤ 50000000 * C^2 * (6 * FixedMatch.bits N)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (precision hn hc hhi) 3)
      _ = _ := by ring
  · obtain ⟨s, _, hs⟩ := hg.2.2
    intro mode x i
    rw [((hs mode (Balanced.halves (by omega : 2 ≤ N)) x).2.2.2 i).2.2]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j 0, j 1, ?_⟩
      simpa [Fin.sum_univ_two, add_assoc] using hj
    · rintro ⟨j, k, hjk⟩
      refine ⟨![j, k], ?_⟩
      simpa [Fin.sum_univ_two, add_assoc] using hjk

/-- One threshold for every modulus in the interval, for each fixed C and δ.
There is no positional encoding supplied by a function of the symbol alone. -/
theorem subpower (C : ℕ) (hC : 2 ≤ C) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (M : ℕ) [NeZero M], N < M → M ≤ C*N →
      Good (N:=N) (CyclicChart.chart M _ (base_le N M)) C 2 (Equiv.refl _) ∧
      (resources N M C : ℝ) < (N : ℝ)^δ := by
  filter_upwards [OrderBudget.subpower hd, eventually_ge_atTop 3,
    eventually_ge_atTop C, eventually_ge_atTop (2^(6*C))] with N hg hn hc ht
  intro _ M _ hlo hhi
  have hbits : 6*C+1 ≤ FixedMatch.bits N :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) |>.mpr
      (show 2^(6*C) < 2*N by omega)).trans_le (le_max_right ..)
  have hb : base N (2*N) = FixedMatch.bits N := by
    unfold base FixedMatch.bits
    rw [show max (2*N) (N+3) = 2*N by omega]
  obtain ⟨good, costBound, _⟩ := linear_range hn hc hlo hhi
  refine ⟨good, lt_of_le_of_lt ?_ (hg (6*C) hbits)⟩
  have bound : resources N M C ≤ 200000000 * (bits N (2*N) (6*C))^3 := by
    refine costBound.trans ?_
    rw [bits, hb, mul_pow]
    have hc3 : C^2 ≤ C^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have ht3 : (6*C)^3 ≤ (6*C+1)^3 := Nat.pow_le_pow_left (by omega) _
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    nlinarith
  exact_mod_cast bound

#print axioms LinearModuli.linear_range
#print axioms LinearModuli.subpower
end LinearModuli
