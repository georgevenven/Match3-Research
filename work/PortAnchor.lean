import PortStage
import AnchorMatrix

/-! Word bounds for each projection of the anchor-based Fourier layer. -/
noncomputable section
namespace PortAnchor
open AnchorMatrix PortWord Grid SparseLayer FourierLayer
variable {N M L P : ℕ} {A : Type}

def ComplexWord (L : ℕ) (z : ℂ) : Prop :=
  grid L z.re ∧ grid L z.im ∧ ‖z‖ ≤ 4*(base L)^2

theorem quant {z : ℂ} (hz : ‖qc (base L) z‖ ≤ 4*(base L)^2) :
    ComplexWord L (qc (base L) z) := by
  refine ⟨?_,?_,hz⟩
  · simpa [qc] using q_grid L z.re
  · simpa [qc] using q_grid L z.im

structure Well (L : ℕ) (z : AnchorMatrix.Port A M P) : Prop where
  tag : z.tag ≤ 2^L
  info : ∀ k, z.metaData k ≤ 2^L
  flag : 0 ≤ z.marker ∧ z.marker ≤ 1
  vals : ∀ c, ComplexWord L (z.signal c)

theorem send (hl : 2 ≤ L) {z : AnchorMatrix.Port A M P} (hz : Well L z)
    (o : AnchorMatrix.O A P) : value L (payload L z o) := by
  have hr : 4 ≤ base L := HeadError.four_le_two_pow hl
  rcases o with _|k|⟨c,f⟩
  · refine ⟨q_grid _ _,?_⟩
    rw [payload,abs_of_nonneg (q_nonneg hr hz.flag.1)]
    exact (q_le hr _).trans (hz.flag.2.trans (by nlinarith))
  · exact (small_nat hl (hz.info k)).2
  · cases f
    · exact ⟨(hz.vals c).1,(Complex.abs_re_le_norm _).trans (hz.vals c).2.2⟩
    · exact ⟨(hz.vals c).2.1,(Complex.abs_im_le_norm _).trans (hz.vals c).2.2⟩

variable [NeZero M]

theorem slope (M : ℕ) [NeZero M] (hl : 2 ≤ L) (h : Fin (48*L+1)) :
    query L (q (base L) (FixedScores.slope L M h.val)) := by
  have hr : 4 ≤ base L := HeadError.four_le_two_pow hl
  have hM : (1:ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hL : (2:ℝ) ≤ L := by exact_mod_cast hl
  have hv : (h.val:ℝ) ≤ 48*(L:ℝ) := by exact_mod_cast Nat.le_of_lt_succ h.isLt
  have hs : -(12:ℝ) ≤ FixedScores.slope L M h.val := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 4 * L * M)).2
    nlinarith
  have he := (abs_le.mp (q_err hr (FixedScores.slope L M h.val))).1
  have ht : (1:ℝ)/(base L)^192 ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by linarith)) |>.trans (by norm_num)
  have ha : (13:ℝ) ≤ (base L)^10 :=
    (show (13:ℝ) ≤ (4:ℝ)^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hr _)
  refine ⟨q_grid L _,abs_le.mpr ⟨by linarith,?_⟩⟩
  exact (q_le hr _).trans ((FixedScores.slope_nonpos _ _ _).trans (by linarith))

variable [Fintype A]
open scoped Classical
def port (L : ℕ) (z : AnchorMatrix.Port A M P) (h : H L) :
    PortWord.Port (J L) (O A P) :=
  ⟨fun t => project (embed L z) (Q M L h t),fun t => project (embed L z) (K L h t),
    payload L z⟩

theorem good (hl : 2 ≤ L) (hm : M ≤ 2^L) {z : AnchorMatrix.Port A M P} (hz : Well L z)
    (h : H L) : Good L (port L z h) := by
  refine ⟨?_,?_,send hl hz⟩
  · cases h with
    | none =>
      rintro (t|t)
      · simpa only [port,Q,project_zero] using (small_zero L).1
      · simpa only [port,Q,project_select,embed,mul_one] using gatherQ hl hz.tag t
    | some h =>
      rintro (t|t)
      · have ht : BinaryPhase.bit z.ask.val t.val = 0 ∨ BinaryPhase.bit z.ask.val t.val = 1 := by
          unfold BinaryPhase.bit; omega
        rcases ht with ht|ht
        · simpa only [port,Q,project_select,embed,ht,Nat.cast_zero,zero_mul] using (small_zero L).1
        · simpa only [port,Q,project_select,embed,ht,Nat.cast_one,one_mul] using slope M hl h
      · simpa only [port,Q,project_zero] using (small_zero L).1
  · cases h with
    | none =>
      rintro (t|t)
      · simpa only [port,K,project_zero] using (small_zero L).2.1
      · simpa only [port,K,project_select,embed,mul_one] using gatherK hl hz.tag true t
    | some h =>
      rintro (t|t)
      · have ht := (Nat.mod_lt (2^t.val * z.src.val) (Nat.pos_of_ne_zero (NeZero.ne M))).le.trans hm
        simpa only [port,K,project_select,embed,mul_one] using (small_nat hl ht).1
      · simpa only [port,K,project_zero] using (small_zero L).2.1

omit [NeZero M] in
theorem realize (mode : Mode) (L : ℕ) (x : Fin N → AnchorMatrix.Port A M P) :
    pass mode L (port L ∘ x) = AnchorMatrix.run mode L x := by
  funext i ⟨h,o⟩
  rw [AnchorMatrix.run,SharedMatrix.route_eq]
  simp only [Function.comp_apply,W,project_select,embed,mul_one]
  rfl

end PortAnchor
