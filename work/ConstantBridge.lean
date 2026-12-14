import TaggedOracle

/-!
A constant-factor modulus bridge using a single tagged count oracle.
Combining residues modulo coprime `b` and `p` recovers exact triple sums
below `b * p`, allowing `reduce` to simulate a modulus-`B` count oracle
using a modulus-`C` count oracle whenever `3 * B ≤ b * p` and `90 * b ≤ C`.
-/
noncomputable section
namespace ConstantBridge
open CountOracle TaggedOracle Finset

def reduce {N : ℕ} (O : Oracle N) (C B b p : ℕ) : Oracle N :=
  fun x i => ∑ w : Fin 3, refineCount O C b (w.val*B) p x i

private theorem crt_eq {b p a t : ℕ} (cop : Nat.Coprime b p)
    (ha : a < b * p) (ht : t < b * p)
    (hb : a % b = t % b) (hp : a % p = t % p) : a = t := by
  have hmod : a ≡ t [MOD b * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨hb, hp⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ht] at hmod
  exact hmod

theorem transfer {N B C b p : ℕ} {r : Rule N} {O : Oracle N}
    (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C) (hp : 0 < p)
    (cop : Nat.Coprime b p) (hr : 3*B ≤ b*p) :
    implements r B (reduce O C B b p) := by
  intro x hx
  funext i
  unfold reduce
  have hB : 0 < B := (Nat.zero_le _).trans_lt (hx i)
  have hterm (w : Fin 3) : refineCount O C b (w.val*B) p x i = exactAt r x (w.val*B) i := by
    rw [refine_eq ho hb hc (w.val*B) p hp x]
    unfold both exactAt
    congr 2
    funext l j k
    have ha : CountOracle.add x l j k < b * p := by
      unfold CountOracle.add
      have hl := hx l
      have hj := hx j
      have hk := hx k
      omega
    have ht : w.val * B < b * p := by
      have hw : w.val * B < 3 * B := Nat.mul_lt_mul_of_pos_right w.isLt hB
      omega
    exact propext ⟨fun ⟨h1, h2⟩ => crt_eq cop ha ht h1 h2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  simp_rw [hterm]
  exact wraps r x hx i

theorem choose {C B : ℕ} (hc : 360 ≤ C) (hB : B ≤ 32*C) :
    ∃ b : ℕ, 0 < b ∧ 90*b ≤ C ∧ Nat.Coprime b 32768 ∧ 3*B ≤ b*32768 := by
  refine ⟨2*(C/180) - 1, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hodd : (2*(C/180) - 1) % 2 = 1 := by omega
    have hcop2 : Nat.Coprime (2*(C/180) - 1) 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hpow : Nat.Coprime (2*(C/180) - 1) (2^15) := hcop2.pow_right 15
    exact hpow
  · have hC : C ≤ 180 * (2*(C/180) - 1) := by omega
    omega

end ConstantBridge
