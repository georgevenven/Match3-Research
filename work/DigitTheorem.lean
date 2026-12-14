import DigitStack
import DigitBudget

/-!
One network for every chosen upper bound K on the number of high
digits, with a prime fixed before the input is known. The two optional
precomputations use the same input in parallel.
-/
noncomputable section
namespace DigitTheorem
open Balanced FourierLayer DigitCounts DigitJob ChannelIdentity
open Finset

variable {N Q K : ℕ}

def base (N Q K : ℕ) := max 2 (Nat.clog 2 (max N (max Q K)))
def bits (N Q K : ℕ) := 6 * base N Q K

def modulus (N Q K : ℕ) :=
  Classical.choose (PalettePrime.choose (B:=base N Q K) (le_max_left _ _))

structure Size (N Q K L p : ℕ) : Prop where
  large : 2 ≤ L
  low : 3*N ≤ 2^L
  product : N*Q ≤ 2^L
  width : (K+1)*(N+1) ≤ 2^L
  prime : p.Prime
  rows : N < p
  alphabet : Q ≤ p
  fits : p ≤ 2^L

theorem size (N Q K : ℕ) : Size N Q K (bits N Q K) (modulus N Q K) := by
  let B := base N Q K
  have hb : 2 ≤ B := le_max_left _ _
  have m : max N (max Q K) ≤ 2^B :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  obtain ⟨hn,hq,hk⟩ := (show N ≤ 2^B ∧ Q ≤ 2^B ∧ K ≤ 2^B from by omega)
  obtain ⟨h₁,h₂,h₃⟩ := PalettePrime.bounds hb hn hq hk
  obtain ⟨hp,hg,hs⟩ := Classical.choose_spec (PalettePrime.choose hb)
  exact ⟨by change 2 ≤ 6*B; omega,h₁,h₂,h₃,hp,hn.trans_lt hg,hq.trans hg.le,hs⟩

def full [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (Q K : ℕ) [NeZero K]
    (x : Fin N → ℕ) :=
  let L := bits N Q K
  DigitStack.run mode g d L Q (UniqueRank.pos mode L x)
    (DigitNetwork.collect mode L Q K (modulus N Q K) x)

def positioned [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (Q K : ℕ) [NeZero K]
    (x : Fin N → ℕ) :=
  DigitStack.run mode g d (bits N Q K) Q id
    (DigitNetwork.collect mode (bits N Q K) Q K (modulus N Q K) x)

def two [NeZero N] [NeZero K] (mode : Mode) (g : Groups N) (d : Bool) (Q : ℕ)
    (D : Fin K → ℕ) (x : Fin N → ℕ) :=
  DigitStack.run mode g d (bits N Q K) Q (DigitNetwork.residue x) (fun j => pack (x j) D)

def small (K : ℕ) (x : Fin N → ℕ) := #(univ.image (high N ∘ x)) ≤ K

theorem two_layers [NeZero N] [NeZero K] (mode : Mode) (hn : 2 ≤ N) (d : Bool)
    (hq : 0 < Q) (D : Fin K → ℕ) (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q)
    (hi : Function.Injective (fun i => x i % N)) (hd : Palette.covers D (high N ∘ x) Q) :
    two mode (halves hn) d Q D x = CountOracle.spec (CountOracle.policy d) (N*Q) x := by
  have h := size N Q K
  rw [two,DigitStack.eq_solve]
  exact funext (DigitNetwork.two mode _ d h.large h.low h.width hq h.product x hx hi D hd)

theorem no_positions [NeZero N] [NeZero K] (mode : Mode) (hn : 2 ≤ N) (d : Bool)
    (hq : 0 < Q) (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q)
    (hs : small K x) (hi : Function.Injective x) :
    full mode (halves hn) d Q K x = CountOracle.spec (CountOracle.policy d) (N*Q) x := by
  have h := size N Q K
  letI : Fact (modulus N Q K).Prime := ⟨h.prime⟩
  simp only [full,DigitStack.eq_solve]
  exact funext (DigitNetwork.injective mode _ d h.large h.low h.width hq h.product
    h.rows h.alphabet h.fits x hx hs hi)

theorem with_positions [NeZero N] [NeZero K] (mode : Mode) (hn : 2 ≤ N) (d : Bool)
    (hq : 0 < Q) (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q) (hs : small K x) :
    positioned mode (halves hn) d Q K x = CountOracle.spec (CountOracle.policy d) (N*Q) x := by
  have h := size N Q K
  letI : Fact (modulus N Q K).Prime := ⟨h.prime⟩
  rw [positioned,DigitStack.eq_solve]
  exact funext (DigitNetwork.discovered mode _ d h.large h.low h.width hq h.product
    h.rows h.alphabet h.fits id Function.bijective_id x hx hs)

theorem budget (N Q K : ℕ) :
    DigitBudget.cost K (bits N Q K) ≤ 10800000000000 * (K+1) * base N Q K ^ 3 := by
  refine (DigitBudget.bound K _ (size N Q K).large).trans ?_
  unfold bits
  exact le_of_eq (by ring)

/-- Fixed before seeing any input. For polynomial Q, base grows logarithmically. -/
theorem cube [NeZero N] [NeZero K] (mode : Mode) (hn : 2 ≤ N) (d : Bool)
    (hq : 0 < Q) (hk : K^3 ≤ N) (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q)
    (hs : small K x) :
    DigitBudget.cost K (bits N Q K) ^ 3 ≤
      21600000000000^3 * N * (base N Q K)^9 ∧
    positioned mode (halves hn) d Q K x = CountOracle.spec (CountOracle.policy d) (N*Q) x ∧
    (Function.Injective x →
      full mode (halves hn) d Q K x = CountOracle.spec (CountOracle.policy d) (N*Q) x) := by
  refine ⟨?_, with_positions mode hn d hq x hx hs, no_positions mode hn d hq x hx hs⟩
  have hpos := NeZero.pos K
  calc
    _ ≤ (10800000000000 * (K+1) * base N Q K^3)^3 := Nat.pow_le_pow_left (budget _ _ _) _
    _ ≤ (10800000000000 * (2*K) * base N Q K^3)^3 := by gcongr; omega
    _ = 21600000000000^3 * K^3 * base N Q K^9 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)

end DigitTheorem
