import SharedCorrect

/-!
The same shared banks, with a simpler local rule, count ordered tuples
with repetition in any group that has a character chart.
-/
noncomputable section
namespace SharedRepeat
open Finset Balanced FourierLayer CharacterChart DistinctIdentity SharedRows SharedCorrect
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P N L B C d : ℕ} [NeZero M] [NeZero P] {R : ℝ}

def tuples (x : Fin N → A) (d : ℕ) (i : Fin N) : ℕ :=
  ∑ j : Fin d → Fin N, if x i + ∑ t, x (j t) = 0 then 1 else 0

theorem positive (x : Fin N → A) (d : ℕ) (i : Fin N) :
    0 < tuples x d i ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0 := by
  simp only [tuples,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,true_and]
  simp [Nat.pos_iff_ne_zero]

def atZero (d : ℕ) (z : ℂ) (t : Fin (d+1)) : ℂ := if t = 0 then z else 0

theorem atZero_eval (w z : ℂ) :
    Blend.target w (atZero d z) = w*z := by simp [Blend.target,atZero]

def rule (L d : ℕ) : Rule d := fun P => atZero d (RoundedPower.power ((2:ℝ)^L) (P 0) d)

def ideal (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ) (r : ZMod M) :=
  atZero d ((∑ j, wave S x r j)^d)

theorem tuple_identity (S : System A (ZMod M) M) (x : Fin N → A) (d : ℕ) (i : Fin N) :
    synth S (x i) (ideal S x d) = (tuples x d i:ℂ) := by
  have hp (r : ZMod M) : (∑ j, wave S x r j)^d =
      ∑ j : Fin d → Fin N, S.char r (∑ t, x (j t)) := by
    calc
      _ = ∏ _ : Fin d, ∑ j, wave S x r j := by simp
      _ = ∑ j : Fin d → Fin N, ∏ t, wave S x r (j t) :=
        Fintype.prod_sum (fun (_ : Fin d) (j : Fin N) => wave S x r j)
      _ = _ := sum_congr rfl fun j _ => DistinctIdentity.product S (fun t => x (j t)) r univ
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [synth,ideal,atZero_eval,hp,mul_sum,← S.add]
  rw [div_eq_iff hm,sum_comm]
  unfold tuples
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [S.orth]
  split <;> simp

theorem power_size (hr : 4 ≤ R) (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (n:ℝ)+1) (d : ℕ) :
    ‖RoundedPower.power R z d‖ ≤ ((n:ℝ)+3)^d := by
  induction d with
  | zero => simp [RoundedPower.power]
  | succ j ih =>
    have hq := FixedRow.weight_err hr (RoundedPower.power R z j * z)
    have hl := (norm_sub_norm_le _ _).trans hq
    rw [norm_mul] at hl
    have hx := mul_le_mul ih hz (norm_nonneg _) (by positivity)
    rw [RoundedPower.power,pow_succ]
    have hy : 1 ≤ ((n:ℝ)+3)^j :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith only [hl,hx,hy,RoundedPower.inv_small hr 190]

theorem accuracy (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (x : Fin N → A) (r : ZMod M) (t : Fin (d+1)) :
    ‖intermediate F mode g L (rule L d) x r t‖ ≤ (2:ℝ)^L ∧
    ‖intermediate F mode g L (rule L d) x r t - ideal F.sys x d r t‖ ≤ 1/((2:ℝ)^L)^7 := by
  have hr := HeadError.four_le_two_pow h.length
  let z := ∑ j, wave F.sys x r j
  let a := spectrum F mode g L x r 0
  have hz : ‖z‖ ≤ (N:ℝ) := by
    simpa using (norm_sum_le_of_le univ (f:=wave F.sys x r) (n:=fun _ => (1:ℝ))
      (fun j _ => (F.sys.norm r (x j)).le))
  have he : ‖a-z‖ ≤ 1/((2:ℝ)^L)^8 := by
    simpa [a,z,Newton.p] using spec_error F mode g h x r 0 (Nat.zero_le _)
  have hd : ((N:ℝ)+3)^d ≤ (2:ℝ)^L := by exact_mod_cast h.order
  have ha : ‖a‖ ≤ (N:ℝ)+1 := by linarith [norm_sub_norm_le a z,RoundedPower.inv_small hr 8]
  unfold intermediate rule ideal atZero
  split
  · exact ⟨(power_size hr N a ha d).trans hd,(RoundedPower.stable hr hz he hd).1⟩
  · simp

theorem repeat_count [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (hc : M ≤ C*N) (hc' : C ≤ M)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) :
    let y := SharedRows.apply F mode g L C code (rule L d) x i
    ⌊y.re+1/2⌋₊ = tuples x d i ∧
      (1/2 < y.re ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0) := by
  have ha := accuracy F mode g h x
  have he := recover F mode g h hc hc' code (rule L d) x
    (fun r t => (ha r t).1) (ideal F.sys x d) (fun r t => (ha r t).2) i
  rw [tuple_identity] at he
  exact ⟨MatchK.nearest _ _ he,(MatchK.threshold _ _ he).trans (positive x d i)⟩

end SharedRepeat
