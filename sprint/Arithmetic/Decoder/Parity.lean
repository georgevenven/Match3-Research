import Scalar
import Mathlib.Algebra.Ring.GeomSum

/-!
The last broadcast mean has a different behavior when rounded *after*
summing. On an infinite family its lowest tick carries the zero test.
-/
noncomputable section
namespace Arithmetic.Decoder
open Finset ArithmeticCycle PosFree BucketNet

variable {n l L c : ℕ}

theorem zero_count (w : Word n) :
    count w = 0 ↔ (wordEquiv n w).1 = (wordEquiv n w).2.1 ∧
      (wordEquiv n w).1 = (wordEquiv n w).2.2 := by
  simp only [count,nonunanimousBits,card_eq_zero,filter_eq_empty_iff,mem_univ,
    not_not,true_implies,wordEquiv,Equiv.coe_fn_mk,funext_iff,forall_and]

theorem floor_identity {s N D c : ℕ} (hs : 2*s < N) (he : D+1 = N*c) :
    1 + (⌊(2 * (s:ℝ) / N) * D⌋ : ℝ) =
      (if s = 0 then 1 else 0) + 2 * ((c * s : ℕ) : ℝ) := by
  by_cases h : s = 0
  · simp [h]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hs0 : 0 < 2*(s:ℝ) := by positivity
  have hsN : 2*(s:ℝ) < N := by exact_mod_cast hs
  have hD : (D:ℝ) + 1 = N * (c:ℝ) := by exact_mod_cast he
  have eq : (2 * (s:ℝ) / N) * D = 2 * (c:ℝ) * s - 2*s/N := by
    rw [show (D:ℝ) = N * (c:ℝ) - 1 by linarith]
    field_simp
  have heq : ⌊(2 * (s:ℝ) / N) * D⌋ = 2 * (c:ℤ) * s - 1 := by
    have h1 := (div_lt_one hN).mpr hsN
    have h2 := div_pos hs0 hN
    rw [Int.floor_eq_iff,eq]
    push_cast
    constructor <;> linarith
  rw [heq,if_neg h]
  push_cast
  ring

def ticks (L : ℕ) : ℕ := (2^L)^192

def affine (L : ℕ) (x : ℝ) : ℝ := 1 + ticks L * x

theorem linear_parity (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (hd : ticks L + 1 = N n l * c)
    (w : Word n) :
    affine L (lastScalar (outputGrid ((2:ℝ)^L)) l L w) =
      (if count w = 0 then 1 else 0) + 2 * ((c * count w : ℕ) : ℝ) := by
  have hc : count w ≤ n := by
    unfold count nonunanimousBits
    exact (card_filter_le _ _).trans (by simp)
  have hlt : 2*count w < N n l := by unfold N; omega
  have hD : (ticks L:ℝ) = ((2:ℝ)^L)^192 := by simp [ticks]
  have hpos : (ticks L:ℝ) ≠ 0 := by rw [hD]; positivity
  rw [affine,at_grid hN hl hL hn,Grid.q,← hD, mul_div_cancel₀ _ hpos]
  exact floor_identity hlt hd

/-- The same illustration works for arbitrary positive modular precision
at the cost of taking the `q`th power of the affine decoder. -/
theorem power_modular (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (hd : ticks L + 1 = N n l * c)
    {q : ℕ} (hq : 1 ≤ q) (w : Word n) :
    affine L (lastScalar (outputGrid ((2:ℝ)^L)) l L w) ^ q =
      (if count w = 0 then 1 else 0) + 2^q * (((c * count w)^q : ℕ) : ℝ) := by
  rw [linear_parity hN hl hL hn hd]
  by_cases h : count w = 0
  · simp [h, show q ≠ 0 by omega]
  · rw [if_neg h,zero_add,zero_add,mul_pow,Nat.cast_pow]

theorem legal_family (v : ℕ) (hv : 1 ≤ v) :
    ∃ n l c : ℕ, 10 ≤ N n l ∧ l ≤ 2 ∧ N n l = 2^(64*v)+1 ∧
      2 ≤ 65*v ∧ N n l ≤ 2^(65*v) ∧ ticks (65*v) + 1 = N n l * c := by
  let u := 2^(64*v)
  have hu : 16 ≤ u := by
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ 64*v)
  have eq : N (u/3) (u%3) = u+1 := by unfold N; omega
  have hd : u + 1 ∣ ticks (65*v) + 1 := by
    have h : Odd 195 := ⟨97,rfl⟩
    rw [ticks,← pow_mul,show 65*v*192 = 64*v*195 by omega,pow_mul]
    simpa only [u,one_pow] using h.nat_add_dvd_pow_add_pow u 1
  obtain ⟨c,hc⟩ := hd
  refine ⟨u/3,u%3,c,?_,by omega,eq,by omega,?_,?_⟩
  · omega
  · rw [eq]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 64*v < 65*v)
  · rw [eq,hc]

#print axioms Arithmetic.Decoder.zero_count
#print axioms Arithmetic.Decoder.floor_identity
#print axioms Arithmetic.Decoder.linear_parity
#print axioms Arithmetic.Decoder.power_modular
#print axioms Arithmetic.Decoder.legal_family
end Arithmetic.Decoder
