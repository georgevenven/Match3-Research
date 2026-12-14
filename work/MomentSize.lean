import MomentMatch
import PalettePrime

/-! A fixed prime and a fixed logarithmic grid suffice for all inputs of each size. -/
namespace MomentSize
variable {N M S B p : ℕ}

theorem valid (hb : 2 ≤ B) (hn : N ≤ 2^B) (hm : M ≤ 2^B) (hs : S ≤ 2^B)
    (hp : 2^(2*B) < p) (hpu : p ≤ 2^(12*B)) (hd : N ∣ M) :
    MomentMatch.Config N M p S (30*B) ∧ M ≤ 2^(30*B) ∧ N+1 ≤ 2^(30*B) := by
  have mono {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  have pad {m k : ℕ} (h : m ≤ 2^k) : m+1 ≤ 2^(k+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos k
    omega
  have pair : N*p ≤ 2^(13*B) := by
    refine (Nat.mul_le_mul hn hpu).trans ?_
    rw [← pow_add, show B + 12*B = 13*B by omega]
  have ch : 2*S+1 ≤ 2^(B+1+1) :=
    pad (by rw [pow_succ]; omega)
  have size : (2*S+1)*p*(N*p+1) ≤ 2^(30*B) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul ch hpu) (pad pair)).trans ?_
    rw [← pow_add, ← pow_add]
    exact mono (by omega)
  refine ⟨⟨⟨by omega,hn.trans (mono (by omega)),le_rfl,hpu.trans (mono (by omega)),
    pair.trans (mono (by omega)),size⟩,hd,?_,?_⟩,hm.trans (mono (by omega)),
    (pad hn).trans (mono (by omega))⟩
  · refine le_trans ?_ hp.le
    calc
      _ ≤ 2^B * 2 := by omega
      _ = 2^(B+1) := (pow_succ _ _).symm
      _ ≤ _ := mono (by omega)
  · refine (Nat.pow_le_pow_left hn 2).trans_lt ?_
    rw [← pow_mul, Nat.mul_comm B 2]
    exact hp

end MomentSize
