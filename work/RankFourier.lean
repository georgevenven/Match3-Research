import RankPacking
import RankMargins

/-!
Value channels indexed by c. The base frequency and its query are
identical across channels. All replicas of one source share a return
value whose total equals one copy up to the explicit error budget.
-/
noncomputable section
namespace RankFourier
open Finset Grid RankPacking RankCenter FourierLayer Multiplicity
variable {N M L B : ℕ} [NeZero M] [NeZero N] {R : ℝ}

structure Fits (N M L B : ℕ) (R : ℝ) : Prop where
  large : 2 ≤ L
  rate : R = (2:ℝ)^L
  tokens : N ≤ 2^L
  symbols : M ≤ 2^L
  slots : B ≤ 2^L

omit [NeZero M] [NeZero N] in
theorem four (h : Fits N M L B R) : 4 ≤ R := h.rate.symm ▸ HeadError.four_le_two_pow h.large
omit [NeZero M] [NeZero N] in
theorem rows (h : Fits N M L B R) : (N:ℝ) ≤ R := by rw [h.rate]; exact_mod_cast h.tokens

omit [NeZero N] in
theorem stable (u : ZMod M) (b : Fin N → ZMod M) (f g : Fin N → ℂ) (ε : ℝ)
    (he : ∀ j, ‖f j - g j‖ ≤ ε) :
    ‖Transforms.exact u b f - Transforms.exact u b g‖ ≤ N*ε := by
  unfold Transforms.exact
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => ε) (fun j _ => ?_)).trans (by simp))
  rw [← mul_sub,norm_mul,Match3.character_norm,one_mul]
  exact he j

theorem bank (mode : Mode) (h : Fits N M L B R) (u : ZMod M)
    {b : Fin N → ZMod M} {a : Fin N → ℝ} (ha : AnchorBank.Reference b a)
    (v g : Fin N → ℂ) (V ε : ℝ) (hv : ∀ j, ‖v j‖ ≤ V) (hV : V ≤ 4*R^2)
    (he : ∀ j, ‖v j-g j‖ ≤ ε) :
    ‖AnchorBank.run mode R L u b a v - Transforms.exact u b g‖ ≤
      2/R^24 + N*(1/R^10 * V) + N*ε :=
  (norm_sub_le_norm_sub_add_norm_sub _ (Transforms.exact u b v) _).trans
    (add_le_add (AnchorBank.error mode h.large h.rate h.tokens h.symbols u ha v V hv hV)
      (stable u b v g ε he))

def signal (R : ℝ) (z : ZMod M) (s : Row) (c : Fin B) :=
  qc R (wave z (offset c s))

def forward (mode : Mode) (R : ℝ) (L : ℕ) (x : Fin N → ℕ)
    (z : Fin N → ZMod M) (i : Fin N) (c : Fin B) :=
  AnchorBank.run mode R L ((row x i).info.address : ZMod M) z (ref ∘ row x)
    (fun j => signal R (z j) (row x j) c)

theorem forward_error (mode : Mode) (h : Fits N M L B R) (x : Fin N → ℕ)
    (z : Fin N → ZMod M) (hz : ∀ i, x i = center x → z i = 0)
    (i : Fin N) (c : Fin B) :
    ‖forward mode R L x z i c - Match3.spectrum z (freq c (row x i))‖ ≤ 1/R^7 := by
  have hr := four h
  rw [← RankPacking.write x z c i]
  exact (bank mode h _ (reference x z hz) _ _ 2 (1/R^10)
      (fun j => RankMargins.unit hr (RankPacking.unit _ _)) (by nlinarith)
      (fun j => RankMargins.tick hr _)).trans (RankMargins.forward hr (rows h))

def act (sq : Bool) (y : ℂ) := if sq then y^2 else y

def poly (sq : Bool) (z : Fin N → ZMod M) (r : ZMod M) := act sq (Match3.spectrum z r)

omit [NeZero N] in
theorem poly_le (h : Fits N M L B R) (sq : Bool) (z : Fin N → ZMod M) (r : ZMod M) :
    ‖poly sq z r‖ ≤ R^2 := by
  have hr := four h
  have hu := (Match3.spectrum_bound z r).trans (rows h)
  unfold poly act
  split
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hu _
  · exact hu.trans (le_self_pow₀ (by linarith) (by decide))

theorem approx_act (hr : 4 ≤ R) (sq : Bool) {y f : ℂ} (hf : ‖f‖ ≤ R) (he : ‖y-f‖ ≤ 1/R^7) :
    ‖act sq y-act sq f‖ ≤ (1/R^7)*(2*R+1/R^7) := by
  have hp : 0 < R := by linarith
  unfold act
  split
  · exact Match3.square_stable hf he
  · exact he.trans (le_mul_of_one_le_right (by positivity) (by linarith [show 0 < 1/R^7 by positivity]))

def send (M : ℕ) (R : ℝ) (sq : Bool) (s : Row) (c : Fin B) (y : ℂ) :=
  qc R ((if freq c s < M then act sq y else 0) / (s.info.copies:ℂ))

def pending (mode : Mode) (R : ℝ) (L : ℕ) (x : Fin N → ℕ) (sq : Bool)
    (z : Fin N → ZMod M) (c : Fin B) (i : Fin N) :=
  send M R sq (row x i) c (forward mode R L x z i c)

omit [NeZero N] in
theorem copies (x : Fin N → ℕ) (i : Fin N) : (1:ℝ) ≤ (row x i).info.copies := by
  exact_mod_cast Multiplicity.positive x (x i) (BlockIndex.mem x i)

omit [NeZero N] in
theorem allocated (h : Fits N M L B R) (x : Fin N → ℕ) (sq : Bool)
    (z : Fin N → ZMod M) (c : Fin B) (j : Fin N) :
    ‖alloc (poly sq z) c (row x j)‖ ≤ R^2 := by
  rw [alloc,norm_div,Complex.norm_natCast]
  refine (div_le_self (norm_nonneg _) (copies x j)).trans ?_
  split
  · exact poly_le h sq z _
  · rw [norm_zero]; positivity

theorem payload (mode : Mode) (h : Fits N M L B R) (x : Fin N → ℕ) (sq : Bool)
    (z : Fin N → ZMod M) (hz : ∀ i, x i = center x → z i = 0) (c : Fin B) (i : Fin N) :
    ‖pending mode R L x sq z c i - alloc (poly sq z) c (row x i)‖ ≤ 1/R^5 ∧
    ‖pending mode R L x sq z c i‖ ≤ 4*R^2 := by
  have hr := four h
  have hp : 0 < R := by linarith
  have he : ‖pending mode R L x sq z c i - alloc (poly sq z) c (row x i)‖ ≤ 1/R^5 := by
    unfold pending send alloc
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (RankMargins.tick hr _) ?_).trans (by rw [add_comm]; exact RankMargins.middle hr))
    rw [← sub_div,norm_div,Complex.norm_natCast]
    refine (div_le_self (norm_nonneg _) (copies x i)).trans ?_
    split
    · exact approx_act hr sq ((Match3.spectrum_bound _ _).trans (rows h)) (forward_error mode h x z hz i c)
    · rw [sub_self,norm_zero]; positivity
  refine ⟨he,?_⟩
  have he' := (norm_sub_norm_le _ _).trans he
  have ht : 1/R^5 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by linarith))
  nlinarith [allocated h x sq z c i]

end RankFourier
