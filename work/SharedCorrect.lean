import SharedRows

/-!
Composition theorem for a locally computed family of harmonic weights.
All count statements below refer to the integer read from the actual
second attention pass.
-/
noncomputable section
namespace SharedCorrect
open Finset CharacterChart DistinctIdentity Balanced FourierLayer SharedRows Grid

variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P N L B C d : ℕ} [NeZero M] [NeZero P] {R : ℝ}

def synth (S : System A (ZMod M) M) (a : A) (U : ZMod M → Fin (d+1) → ℂ) : ℂ :=
  (∑ r, Blend.target (S.char r a) (U r)) / (M:ℂ)

theorem normalize {I : Type} [Fintype I] (hm : Fintype.card I ≤ M) (u v : I → ℂ)
    (ε : ℝ) (he : 0 ≤ ε) (h : ∀ i, ‖u i - v i‖ ≤ ε) :
    ‖(∑ i, u i) / (M:ℂ) - (∑ i, v i) / (M:ℂ)‖ ≤ ε := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hp,mul_comm]
  have hi : (#(univ : Finset I) : ℝ) ≤ (M:ℝ) := by rw [card_univ]; exact_mod_cast hm
  exact Blend.le_sum _ hi he _ (fun i _ => h i)

theorem stable (S : System A (ZMod M) M) (a : A)
    (U V : ZMod M → Fin (d+1) → ℂ) (hr : 4 ≤ R) (hk : (d:ℝ)+1 ≤ R)
    (h : ∀ r t, ‖U r t - V r t‖ ≤ 1/R^7) :
    ‖synth S a U - synth S a V‖ ≤ R*(1/R^7) := by
  apply normalize (ZMod.card M).le _ _ _ (by positivity)
  intro r
  rw [Blend.target,Blend.target,← sum_sub_distrib]
  apply Blend.le_sum _ (Blend.card_terms hk) (by positivity)
  intro t _
  rw [← mul_sub,norm_mul,norm_pow,S.norm,one_pow,one_mul]
  exact h r t

theorem pack_eq (F : Chart A J M P B) (hc : M ≤ C*N) (a : A)
    (U : ZMod M → Fin (d+1) → ℂ) :
    (∑ c : Fin C, idealSlot F a U c N) / (M:ℂ) = synth F.sys a U := by
  unfold idealSlot synth
  rw [sum_comm, Packing.sum_zmod_packed hc]
  rfl

theorem recover [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (hc : M ≤ C*N) (hc' : C ≤ M)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A)
    (hu : ∀ r t, ‖intermediate F mode g L φ x r t‖ ≤ (2:ℝ)^L)
    (V : ZMod M → Fin (d+1) → ℂ)
    (he : ∀ r t, ‖intermediate F mode g L φ x r t - V r t‖ ≤ 1/((2:ℝ)^L)^7) (i : Fin N) :
    ‖SharedRows.apply F mode g L C code φ x i - synth F.sys (x i) V‖ < 1/2 := by
  let R := (2:ℝ)^L
  let U := intermediate F mode g L φ x
  let y := (∑ c : Fin C, slot F mode g L code φ x i c) / (M:ℂ)
  have hr := HeadError.four_le_two_pow h.length
  have hm : Fintype.card (Fin C) ≤ M := by simpa using hc'
  have ha : ‖y - synth F.sys (x i) U‖ ≤ 1/R^5 := by
    rw [← pack_eq F hc (x i) U]
    exact normalize hm _ _ _ (by positivity) (slot_error F mode g h code φ x hu i)
  have hb := stable F.sys (x i) U V hr h.terms he
  refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans_lt ?_
  have hq : ‖SharedRows.apply F mode g L C code φ x i - y‖ ≤ 1/R^190 := FixedRow.weight_err hr y
  exact (add_le_add hq ((norm_sub_le_norm_sub_add_norm_sub _ (synth F.sys (x i) U) _).trans
    (add_le_add ha hb))).trans_lt (BlendMargins.final hr)

/-- The local Newton rule for unordered witnesses excluding the target. -/
def noRepeat (L d : ℕ) : Rule d :=
  fun P t => (-1:ℂ)^t.val * Newton.compute ((2:ℝ)^L) P (d-t.val)

def elementary (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ)
    (r : ZMod M) (t : Fin (d+1)) : ℂ :=
  (-1:ℂ)^t.val * Elementary.e univ (wave S x r) (d-t.val)

theorem distinct_identity (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    synth S (x i) (elementary S x d) = (count x d i : ℂ) := by
  rw [← exact_count S x d i]
  unfold synth
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Newton.weighted_exclude univ _ i (mem_univ i)]
  unfold Blend.target elementary wave
  exact sum_congr rfl fun t _ => by ring

theorem accuracy (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (x : Fin N → A) (r : ZMod M) (t : Fin (d+1)) :
    ‖intermediate F mode g L (noRepeat L d) x r t‖ ≤ (2:ℝ)^L ∧
    ‖intermediate F mode g L (noRepeat L d) x r t - elementary F.sys x d r t‖ ≤
      1/((2:ℝ)^L)^7 := by
  have hz : ∀ j, ‖wave F.sys x r j‖ ≤ 1 := fun j => (F.sys.norm r (x j)).le
  have he := NewtonError.stable (HeadError.four_le_two_pow h.length) (wave F.sys x r) hz
    (spectrum F mode g L x r) (d:=d) (by exact_mod_cast h.order)
    (fun j hj => spec_error F mode g h x r j hj.le) (Nat.sub_le d t.val)
  unfold intermediate noRepeat elementary
  rw [← mul_sub,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,one_mul]
  exact he

theorem distinct [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (hc : M ≤ C*N) (hc' : C ≤ M)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) :
    let y := SharedRows.apply F mode g L C code (noRepeat L d) x i
    ⌊y.re+1/2⌋₊ = count x d i ∧ (1/2 < y.re ↔ matchAt x d i) := by
  have ha := accuracy F mode g h x
  have he := recover F mode g h hc hc' code (noRepeat L d) x
    (fun r t => (ha r t).1) (elementary F.sys x d) (fun r t => (ha r t).2) i
  rw [distinct_identity] at he
  exact ⟨MatchK.nearest _ _ he,(MatchK.threshold _ _ he).trans (positive x d i)⟩

end SharedCorrect
