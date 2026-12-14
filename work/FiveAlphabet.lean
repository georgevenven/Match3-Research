import FiveWire
import RealWords

/-!
Finite output alphabet bound for `FiveWire.layer` in both arithmetic modes.
-/
noncomputable section
namespace FiveAlphabet
open Finset FiveWire FourierLayer
variable {N L : ℕ}

def small {W : ℕ} (L : ℕ) (z : FiveWire.Port W) : Prop :=
  z.query ≤ 2^L ∧ z.key ≤ 2^L ∧ ∀ o, z.value o ≤ 2^L

theorem alphabet [NeZero N] (hl : 2 ≤ L) (hn : N ≤ 2^L) :
    ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧
      ∀ (H X : Type) [Fintype H] [DecidableEq H] (W : ℕ) (mode : Mode)
        (enc : X → H → FiveWire.Port W) (x : Fin N → X),
        (∀ j h, small L (enc (x j) h)) →
        ∀ i o, FiveWire.layer mode L enc x i o ∈ s := by
  classical
  let B : ℤ := (2 : ℤ) ^ (384 * L)
  let R : ℝ := (2 : ℝ) ^ L
  refine ⟨(Icc (-B) B).image (fun z : ℤ => (z : ℝ) / R ^ 192), ?_, ?_⟩
  · have hcard : #(Icc (-B) B) = 2 * 2 ^ (384 * L) + 1 := by
      rw [Int.card_Icc]
      have hcast : B + 1 - -B = ((2 * 2 ^ (384 * L) + 1 : ℕ) : ℤ) := by
        dsimp [B]
        push_cast
        ring
      rw [hcast, Int.toNat_natCast]
    have hpow : 1 ≤ 2 ^ (384 * L) := Nat.one_le_two_pow
    have hle : 2 * 2 ^ (384 * L) + 1 ≤ 2 ^ (384 * L + 2) := by
      have hmul : 2 ^ (384 * L + 2) = 4 * 2 ^ (384 * L) := by
        rw [pow_add]
        ring
      omega
    exact card_image_le.trans (hcard.trans_le hle)
  · intro H X _ _ W mode enc x hs i ⟨h, c⟩
    rw [FiveWire.coord]
    unfold MeanOps.read
    let t := ExactGather.logits L (enc (x i) h).query
      (fun j => (enc (x j) h).key) (fun j => (enc (x j) h).live)
    let v : Fin N → ℝ := fun j => ((enc (x j) h).value c : ℝ)
    have hR4 : (4 : ℝ) ≤ R := HeadError.four_le_two_pow hl
    have hR1 : (1 : ℝ) ≤ R := by linarith
    have hv0 : ∀ j, 0 ≤ v j := fun j => Nat.cast_nonneg _
    have hvR : ∀ j, v j ≤ R := fun j => by
      dsimp [v, R]
      exact_mod_cast (hs j h).2.2 c
    cases mode with
    | fixed =>
      have hv : ∀ j, |v j| ≤ 4 * R ^ 2 := fun j => by
        rw [abs_of_nonneg (hv0 j)]
        nlinarith [hvR j]
      obtain ⟨z, hz, heq⟩ := HeadWords.output hl (rfl : R = (2 : ℝ) ^ L) hn t v hv
      exact mem_image.mpr ⟨z, mem_Icc.mpr (abs_le.mp hz), heq.symm⟩
    | boundary =>
      change RealHead.head R t v ∈ _
      unfold RealHead.head Grid.q
      set m : ℝ := (∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)
      refine mem_image.mpr ⟨⌊m * R ^ 192⌋, mem_Icc.mpr ?_, rfl⟩
      have hZ : 0 < ∑ j : Fin N, Real.exp (t j) :=
        sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
      have hm0 : 0 ≤ m :=
        div_nonneg (sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (hv0 j)) hZ.le
      have hmR : m ≤ R := by
        rw [div_le_iff₀ hZ]
        calc ∑ j : Fin N, Real.exp (t j) * v j
            ≤ ∑ j : Fin N, Real.exp (t j) * R :=
              sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvR j) (Real.exp_pos _).le
          _ = R * ∑ j : Fin N, Real.exp (t j) := by rw [← sum_mul, mul_comm]
      have hfl0 : 0 ≤ ⌊m * R ^ 192⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hm0 (by positivity))
      have hB0 : (0 : ℤ) ≤ B := by positivity
      refine ⟨by omega, ?_⟩
      rw [← Int.cast_le (R := ℝ)]
      have hpow : R ^ 384 = (B : ℝ) := by
        dsimp [R, B]
        rw [← pow_mul, mul_comm L 384]
        push_cast
        rfl
      calc (⌊m * R ^ 192⌋ : ℝ)
          ≤ m * R ^ 192 := Int.floor_le _
        _ ≤ R * R ^ 192 := mul_le_mul_of_nonneg_right hmR (by positivity)
        _ = R ^ 193 := by ring
        _ ≤ R ^ 384 := pow_le_pow_right₀ hR1 (by norm_num)
        _ = (B : ℝ) := hpow

end FiveAlphabet
