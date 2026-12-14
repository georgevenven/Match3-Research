import MomentBudget
import MomentSize

/-! Exact matching from sparse conditional sums, without a high-digit dictionary. -/
noncomputable section
namespace MomentTheorem
open FourierLayer Balanced CountOracle MomentDecode

variable {N M S : ℕ}

def base (N M S : ℕ) := max 2 (Nat.clog 2 (max N (max M S)))
def bits (N M S : ℕ) := 30 * base N M S

theorem prime_exists (N M S : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 2^(2*base N M S) < p ∧ p ≤ 2^(12*base N M S) := by
  have hb : 2 ≤ base N M S := le_max_left _ _
  simpa only [← Nat.mul_assoc] using
    PalettePrime.choose (B:=2*base N M S) (by omega)

def modulus (N M S : ℕ) := Classical.choose (prime_exists N M S)

theorem size (S : ℕ) (hd : N ∣ M) :
    (modulus N M S).Prime ∧ MomentMatch.Config N M (modulus N M S) S (bits N M S) ∧
    M ≤ 2^bits N M S ∧ N+1 ≤ 2^bits N M S := by
  have hb : 2 ≤ base N M S := le_max_left _ _
  have m : max N (max M S) ≤ 2^base N M S :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  obtain ⟨hp,hlo,hhi⟩ := Classical.choose_spec (prime_exists N M S)
  exact ⟨hp,MomentSize.valid hb (by omega) (by omega) (by omega) hlo hhi hd⟩

def positioned [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (M S : ℕ)
    (x : Fin N → ℕ) :=
  MomentStack.run mode g d M (bits N M S) (modulus N M S) S id x

def two [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (M S : ℕ)
    (x : Fin N → ℕ) :=
  MomentStack.run mode g d M (bits N M S) (modulus N M S) S (DigitNetwork.residue x) x

def full [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (M S : ℕ)
    (x : Fin N → ℕ) :=
  let L := bits N M S
  MomentStack.run mode g d M L (modulus N M S) S (UniqueRank.pos mode L x)
    (fun j => (UniqueRank.run mode L x j).tok)

theorem with_positions [NeZero N] (mode : Mode) (hn : 2 ≤ N) (d : Bool)
    (hd : N ∣ M) (x : Fin N → ℕ) (hx : ∀ j, x j < M) (hs : small S x) :
    positioned mode (halves hn) d M S x = spec (policy d) M x := by
  obtain ⟨hp,cfg,_⟩ := size S hd
  letI : Fact (modulus N M S).Prime := ⟨hp⟩
  rw [positioned,MomentStack.eq_solve]
  exact MomentMatch.correct mode _ d cfg id Function.bijective_id x hx hs

theorem two_layers [NeZero N] (mode : Mode) (hn : 2 ≤ N) (d : Bool)
    (hd : N ∣ M) (x : Fin N → ℕ) (hx : ∀ j, x j < M) (hs : small S x)
    (hi : Function.Injective (fun i => x i % N)) :
    two mode (halves hn) d M S x = spec (policy d) M x := by
  obtain ⟨hp,cfg,_⟩ := size S hd
  letI : Fact (modulus N M S).Prime := ⟨hp⟩
  rw [two,MomentStack.eq_solve]
  exact MomentMatch.correct mode _ d cfg _ (DigitNetwork.residues x hi) x hx hs

theorem no_positions [NeZero N] (mode : Mode) (hn : 2 ≤ N) (d : Bool)
    (hd : N ∣ M) (x : Fin N → ℕ) (hx : ∀ j, x j < M) (hs : small S x)
    (hi : Function.Injective x) :
    full mode (halves hn) d M S x = spec (policy d) M x := by
  obtain ⟨hp,cfg,hm,hN⟩ := size S hd
  letI : Fact (modulus N M S).Prime := ⟨hp⟩
  have h := fun j => (hx j).trans_le hm
  have ht : (fun j => (UniqueRank.run mode (bits N M S) x j).tok) = x := by
    rw [UniqueRank.correct mode cfg.size.large hN x h hi]
    rfl
  simp only [full,MomentStack.eq_solve,ht]
  exact MomentMatch.correct mode _ d cfg _ (UniqueRank.bijective mode cfg.size.large hN x h hi)
    x hx hs

theorem budget (N M S : ℕ) :
    MomentBudget.cost S (bits N M S) ≤ 32400000000000 * (S+1) * base N M S ^ 3 := by
  have := show 2 ≤ base N M S from le_max_left _ _
  refine (MomentBudget.bound S _ (show 2 ≤ bits N M S by unfold bits; omega)).trans ?_
  unfold bits
  exact le_of_eq (by ring)

theorem cube [NeZero N] (mode : Mode) (hn : 2 ≤ N) (d : Bool) (hd : N ∣ M)
    (hS : S^3 ≤ N) (x : Fin N → ℕ) (hx : ∀ j, x j < M) (hs : small S x) :
    MomentBudget.cost S (bits N M S) ^ 3 ≤
      64800000000000^3 * N * (base N M S)^9 ∧
    positioned mode (halves hn) d M S x = spec (policy d) M x ∧
    (Function.Injective x → full mode (halves hn) d M S x = spec (policy d) M x) := by
  refine ⟨?_,with_positions mode hn d hd x hx hs,no_positions mode hn d hd x hx hs⟩
  have hmax : (max S 1)^3 ≤ N := by
    rcases le_total S 1 with h|h
    · rw [max_eq_right h]; simpa using (show 1 ≤ N by omega)
    · rwa [max_eq_left h]
  calc
    _ ≤ (32400000000000 * (S+1) * base N M S^3)^3 := Nat.pow_le_pow_left (budget _ _ _) _
    _ ≤ (32400000000000 * (2*max S 1) * base N M S^3)^3 := by gcongr; omega
    _ = 64800000000000^3 * (max S 1)^3 * base N M S^9 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax)

end MomentTheorem
