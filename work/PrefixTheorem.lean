import PrefixBudget

/-! Deterministic abstention on precisely the rows outside the stated
support limit. No global promise and no seed. -/
noncomputable section
namespace PrefixTheorem
open PrefixCheck Balanced FourierLayer CountOracle MomentDecode Finset
variable {N M S : ℕ} [NeZero N]

def levels (N M S : ℕ) := MomentTheorem.base N M (cap S)
def bits (N M S : ℕ) := 30 * levels N M S

def net (mode : Mode) (g : Groups N) (d : Bool) (M S : ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) :=
  PrefixStack.run mode g d M (bits N M S) (MomentTheorem.modulus N M (cap S)) S
    (levels N M S) pos x

def ranked (mode : Mode) (g : Groups N) (d : Bool) (M S : ℕ)
    (x : Fin N → ℕ) :=
  net mode g d M S (UniqueRank.pos mode (bits N M S) x)
    (fun i => (UniqueRank.run mode (bits N M S) x i).tok)

def answer (d : Bool) (M S : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  if #(support x i) ≤ S then some (spec (policy d) M x i) else none

theorem exact (mode : Mode) (hn : 2 ≤ N) (d : Bool) (hd : N ∣ M) (S : ℕ)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) :
    net mode (halves hn) d M S pos x = answer d M S x := by
  obtain ⟨h,cfg,_⟩ := MomentTheorem.size (cap S) hd
  letI : Fact (MomentTheorem.modulus N M (cap S)).Prime := ⟨h⟩
  have hm : M ≤ 2^levels N M S := by
    have hg : max N (max M (cap S)) ≤ 2^levels N M S :=
      (Nat.le_pow_clog (by decide : 1<2) _).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    omega
  exact funext (PrefixStack.correct mode _ d cfg hm pos hp x hx)

theorem no_positions (mode : Mode) (hn : 2 ≤ N) (d : Bool) (hd : N ∣ M) (S : ℕ)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (hi : Function.Injective x) :
    ranked mode (halves hn) d M S x = answer d M S x := by
  obtain ⟨_,cfg,hm,hN⟩ := MomentTheorem.size (cap S) hd
  have h := fun j => (hx j).trans_le hm
  have ht : (fun j => (UniqueRank.run mode (bits N M S) x j).tok) = x := by
    rw [show bits N M S = MomentTheorem.bits N M (cap S) from rfl,
      UniqueRank.correct mode cfg.size.large hN x h hi]
    rfl
  rw [ranked,ht]
  exact PrefixTheorem.exact mode hn d hd S _
    (UniqueRank.bijective mode cfg.size.large hN x h hi) x hx

omit [NeZero N] in
theorem bound (N M S : ℕ) :
    PrefixBudget.cost S (levels N M S) (bits N M S) ≤
      388800000000000 * (S+1) * (levels N M S)^4 := by
  have h : 2 ≤ levels N M S := le_max_left _ _
  have hl : 2 ≤ bits N M S := by unfold bits; omega
  refine (PrefixBudget.bound S _ _ hl).trans ?_
  unfold bits
  calc
    _ ≤ 7200000000*(S+1)*(2*levels N M S)*(30*levels N M S)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem cube (mode : Mode) (hn : 2 ≤ N) (d : Bool) (hd : N ∣ M)
    (hS : S^3 ≤ N) (x : Fin N → ℕ) (hx : ∀ j, x j < M) :
    PrefixBudget.cost S (levels N M S) (bits N M S) ^ 3 ≤
      777600000000000^3 * N * (levels N M S)^12 ∧
    net mode (halves hn) d M S id x = answer d M S x ∧
    (Function.Injective x → ranked mode (halves hn) d M S x = answer d M S x) ∧
    (Function.Injective (fun j => x j % N) →
      net mode (halves hn) d M S (DigitNetwork.residue x) x = answer d M S x) := by
  refine ⟨?_, PrefixTheorem.exact mode hn d hd S id Function.bijective_id x hx,
    no_positions mode hn d hd S x hx,
    fun hi => PrefixTheorem.exact mode hn d hd S _ (DigitNetwork.residues x hi) x hx⟩
  have hmax : (max S 1)^3 ≤ N := by
    rcases le_total S 1 with h|h
    · rw [max_eq_right h]; simpa using (show 1 ≤ N by omega)
    · rwa [max_eq_left h]
  calc
    _ ≤ (388800000000000 * (S+1) * levels N M S^4)^3 :=
      Nat.pow_le_pow_left (bound _ _ _) _
    _ ≤ (388800000000000 * (2*max S 1) * levels N M S^4)^3 := by gcongr; omega
    _ = 777600000000000^3 * (max S 1)^3 * levels N M S^12 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax)

end PrefixTheorem
