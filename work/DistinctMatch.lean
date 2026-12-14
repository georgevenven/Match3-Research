import DistinctLayer

/-!
The full finite-precision proof for unordered witnesses on distinct
indices. The target i is removed once, even when many x_j equal x_i.
-/
noncomputable section
namespace DistinctMatch
open Finset Balanced MatrixHeads FourierLayer DistinctIdentity DistinctLayer Grid

variable {N M C d L : ℕ} {R : ℝ}

theorem estimate_error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) (t : ℕ) (ht : t < d) :
    ‖estimate mode g L d x r t - Newton.p univ (wave (cyclic M) x r) t‖ ≤
      1/((2:ℝ)^L)^8 := by
  have he : Newton.p univ (wave (cyclic M) x r) t =
      Transforms.exact (shift t r) x (fun _ => 1) := by
    simp only [Newton.p, shift_power, Transforms.exact, mul_one]
    refine sum_congr rfl fun j _ => ?_
    unfold shift
    congr 1
    ring
  rw [estimate, if_pos (by omega), he]
  exact FourierLayer.unit mode g hL hn hm _ _ _ (fun _ => by simp)

theorem coeff_error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (x : Fin N → ZMod M)
    (t : Fin (d+1)) (r : ZMod M) :
    ‖coeff mode g L d x t r‖ ≤ 4*((2:ℝ)^L)^2 ∧
    ‖coeff mode g L d x t r - Elementary.e univ (wave (cyclic M) x r) (d-t.val)‖ ≤
      1/((2:ℝ)^L)^7 := by
  have hr := HeadError.four_le_two_pow hL
  have he := NewtonError.stable hr (wave (cyclic M) x r)
    (fun j => ((cyclic M).norm r (x j)).le) (estimate mode g L d x r)
    (d:=d) (by exact_mod_cast hd) (estimate_error mode g hL hn hm x r) (Nat.sub_le d t.val)
  exact ⟨he.1.trans (by nlinarith), he.2⟩

theorem ports_valid [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L)
    (C : ℕ) (x : Fin N → ZMod M) : Reachable.Valid L (middle mode g L d C x) := by
  rw [middle_eq mode g hL hn hm]
  refine ⟨fun _ => rfl,fun i => (ZMod.val_lt (x i)).le.trans hm,?_⟩
  intro j s
  simp only [ports]
  split
  · exact (coeff_error mode g hL hn hm hd x _ _).1
  · rw [norm_zero]; positivity

theorem read_error [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) (t : Fin (d+1)) :
    ‖read M g d C (attend mode g L (middle mode g L d C x) i) t - term (cyclic M) x d i t‖ ≤
    1/((2:ℝ)^L)^5 + 1/((2:ℝ)^L)^7 := by
  let a := fun j => shift t.val (x j)
  let B := coeff mode g L d x t
  have hb := coeff_error mode g hL hn hm hd x t
  have hr := HeadError.four_le_two_pow hL
  let y := read M g d C (attend mode g L (middle mode g L d C x) i) t
  have hy : ‖y - TwoRound.last L a i B‖ ≤ 2/((2:ℝ)^L)^23 := by
    apply Packed.merge hr hc hc' a i B (Spectral.slot mode g L (a i) B)
    · intro c
      apply FourierLayer.error mode g hL hn hm
      intro j
      split
      · exact (hb _).1
      · rw [norm_zero]; positivity
    · unfold y
      rw [read_eq mode g hL hn hm]
      exact (qc_err hr _).trans ((FixedRow.eps hr (show 24 ≤ 190 by decide)).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hs : ‖y - Match3.readout B (a i)‖ ≤ 1/((2:ℝ)^L)^5 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (TwoRound.last L a i B) _).trans
      ((add_le_add hy (TwoRound.last_error (by omega : 0 < L) hm a i B _
        (fun r => (hb r).1))).trans (Margins.second hr))
  rw [cyclic_term]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Match3.readout B (a i)) _).trans
    (add_le_add hs (Match3.readout_stable _ _ (fun r => (hb r).2)))

theorem order_le (hd : (N+3)^d ≤ 2^L) : d+1 ≤ 2^L :=
  (Nat.lt_two_pow_self (n:=d)).trans_le ((Nat.pow_le_pow_left (by omega : 2 ≤ N+3) d).trans hd)

theorem margin (hr : 4 ≤ R) (hk : (d:ℝ)+1 ≤ R) :
    ((d:ℝ)+1) * (1/R^5 + 1/R^7) < 1/2 := by
  have hR : 0 < R := by linarith
  have h1 : 1/R^7 ≤ 1/R^5 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
  have h2 : 4 < R^4 := lt_of_lt_of_le (by norm_num : (4:ℝ) < 4^4)
    (pow_le_pow_left₀ (by norm_num) hr _)
  calc
    _ ≤ R * (1/R^5+1/R^5) :=
      mul_le_mul hk (add_le_add le_rfl h1) (by positivity) hR.le
    _ = 2/R^4 := by field_simp; ring
    _ < 1/2 := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

theorem alternating (hr : 4 ≤ R) (hk : (d:ℝ)+1 ≤ R) (a b : Fin (d+1) → ℂ)
    (h : ∀ t, ‖a t-b t‖ ≤ 1/R^5+1/R^7) :
    ‖(∑ t, (-1:ℂ)^t.val*a t) - ∑ t, (-1:ℂ)^t.val*b t‖ < 1/2 := by
  rw [← sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (margin hr hk)
  have he : (∑ _ : Fin (d+1), (1/R^5+1/R^7)) = ((d:ℝ)+1) * (1/R^5+1/R^7) := by simp [mul_add]
  rw [← he]
  apply norm_sum_le_of_le
  intro t _
  rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h t

theorem count_error [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hd : (N+3)^d ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖result mode g L d C x i - (count x d i : ℂ)‖ < 1/2 := by
  rw [← exclusion (cyclic M)]
  exact alternating (HeadError.four_le_two_pow hL) (by exact_mod_cast order_le hd)
    _ _ (read_error mode g hL hn hm hd hc hc' x i)

/-- Counts subsets, never ordered tuples. Each subset has size d,
excludes i, and has sum -x_i. No assumption that d < N is needed. -/
theorem two_layers [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) (x : Fin N → ZMod M) (i : Fin N) :
    let L := OrderBudget.bits N M d
    let y := result mode (halves hN) L d C x i
    ⌊y.re+1/2⌋₊ = count x d i ∧
    (1/2 < y.re ↔ ∃ u : Finset (Fin N), #u = d ∧ i ∉ u ∧ x i + ∑ j ∈ u, x j = 0) := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  have h := count_error mode (halves hN) hL hn hm hd hc hc' x i
  exact ⟨MatchK.nearest _ _ h, (MatchK.threshold _ _ h).trans (positive x d i)⟩

theorem interfaces [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hC : 1 ≤ C) (d : ℕ) (x : Fin N → ZMod M) :
    let L := OrderBudget.bits N M d
    let g := halves hN
    OrderCertificate.cost (lanes d C) L ≤ 50000000 * ((d+1)*C)^2 * L^3 ∧
    OrderCertificate.safe mode g L (fun j => start d C j (x j)) ∧
    OrderCertificate.safe mode g L (middle mode g L d C x) := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  exact ⟨OrderCertificate.budget (show 1 ≤ lanes d C from Nat.mul_pos (Nat.succ_pos _) hC) hL,
    OrderCertificate.safe_of_valid mode _ hL hn _ (start_valid hL hm d C x),
    OrderCertificate.safe_of_valid mode _ hL hn _ (ports_valid mode _ hL hn hm hd C x)⟩

end DistinctMatch
