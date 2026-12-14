import OrbitPacking
import CarryExceptional

/-!
Every false ordered triple passes at most a 5/B fraction of the seeds.
A uniform seed u in ZMod M selects 2u+1, sampling each odd multiplier
twice. No independence between the witnesses is used.
-/
noncomputable section
namespace HashCollision
open Finset Carry
open scoped Classical
variable {M B K : ℕ} [NeZero M] [NeZero B]

def hits (B K : ℕ) (x y z : ZMod M) : Finset (ZMod M) :=
  univ.filter (fun u => test B K u x y z)

omit [NeZero B] in
theorem mem (u x y z : ZMod M) : u ∈ hits B K x y z ↔ test B K u x y z := by
  simp [hits]

structure Size (M B K : ℕ) : Prop where
  base : ∃ b : ℕ, B = 2^b
  radix : ∃ k : ℕ, K = 2^k
  product : M = K*B

omit [NeZero M] [NeZero B] in
theorem Size.modulus (s : Size M B K) : ∃ m : ℕ, M = 2^m := by
  obtain ⟨b,hb⟩ := s.base
  obtain ⟨k,hk⟩ := s.radix
  exact ⟨k+b,by rw [s.product,hk,hb,pow_add]⟩

omit [NeZero M] [NeZero B] in
theorem Size.positive (s : Size M B K) : 0 < K := by
  obtain ⟨k,hk⟩ := s.radix
  rw [hk]; positivity

theorem bound (s : Size M B K) (x y z : ZMod M) (h : x+y+z ≠ 0) :
    #(hits B K x y z) * B ≤ 5*M := by
  let A := hits B K x y z
  have hmem (u : ZMod M) (hu : u ∈ A) := (mem u x y z).mp hu
  have hk := s.positive
  rcases DyadicSplit.split s.modulus s.radix (x+y+z) with ⟨a,ha⟩ | hex
  · exact OrbitPacking.count A (x+y+z) (↑(2*K:ℕ)) a ha hk s.product
      (fun u hu => window s.base s.product hk u x y z (hmem u hu))
  by_cases h4 : 4 ∣ B
  · have hpow : ∃ k, 4*K = 2^k := by
      obtain ⟨k,hk'⟩ := s.radix
      exact ⟨2+k,by rw [hk',pow_add]; norm_num⟩
    rcases DyadicSplit.split s.modulus hpow (x+y+z) with ⟨a,ha⟩ | hdiv
    · obtain ⟨o,ho⟩ := CarryExceptional.short s.modulus s.base s.product hk x y z hex
      obtain ⟨D,hD⟩ := h4
      have he : M = 4*K*D := by rw [s.product,hD]; ring
      have hco := OrbitPacking.count (L:=1) A (x+y+z) o a ha (by omega) he
        (fun u hu => by simpa only [one_mul] using ho u (hmem u hu))
      change #A * B ≤ _
      calc
        _ = 4*(#A*D) := by rw [hD]; ring
        _ ≤ 5*M := by omega
    · have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
        CarryExceptional.avoid s.modulus s.base s.product hk h4 x y z h hdiv u (hmem u hu)
      change #A * B ≤ _
      simp [he]
  · have hb : B ≤ 5 := by
      obtain ⟨b,hb'⟩ := s.base
      have hsmall : b < 2 := by
        by_contra! h'
        exact h4 (by rw [hb']; exact Nat.pow_dvd_pow 2 h')
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> norm_num at hb' <;> omega
    have hc : #A ≤ M := (card_le_univ _).trans_eq (ZMod.card M)
    rw [mul_comm 5]
    exact Nat.mul_le_mul hc hb

end HashCollision
