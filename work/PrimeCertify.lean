import PrimeBridge

namespace PrimeCertify
open Finset CountOracle
variable {N L : ℕ} {Q : Finset ℕ}

private theorem qty_lt {r f g : Rule N} {i : Fin N}
    (hle : ∀ j k, f i j k → g i j k)
    {j k : Fin N} (hr : r i j k) (hf : ¬ f i j k) (hg : g i j k) :
    qty r f i < qty r g i := by
  unfold qty
  refine sum_lt_sum (fun j' _ => sum_le_sum fun k' _ => ?_) ⟨j, mem_univ j, ?_⟩
  · by_cases h : r i j' k' ∧ f i j' k'
    · rw [if_pos h, if_pos ⟨h.1, hle j' k' h.2⟩]
    · rw [if_neg h]; exact Nat.zero_le _
  · refine sum_lt_sum (fun k' _ => ?_) ⟨k, mem_univ k, ?_⟩
    · by_cases h : r i j k' ∧ f i j k'
      · rw [if_pos h, if_pos ⟨h.1, hle j k' h.2⟩]
      · rw [if_neg h]; exact Nat.zero_le _
    · rw [if_neg (fun h => hf h.2), if_pos ⟨hr, hg⟩]
      omega

theorem refine_le (r : Rule N) (x : Fin N → ℕ) (t b p q : ℕ) (i : Fin N) :
    both r x t b (p * q) i ≤ both r x t b p i := by
  refine mono (fun i' j k h => ⟨h.1, ?_⟩) i
  have h2 := congrArg (· % p) h.2
  simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right p q)] using h2

theorem iff_exact (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q) (r : Rule N)
    (x : Fin N → ℕ) (hx : ∀ i j k, CountOracle.add x i j k < 2 ^ L)
    (t b p : ℕ) (ht : t < 2 ^ L) (i : Fin N) :
    (∀ q ∈ Q, both r x t b (p * q) i = both r x t b p i) ↔
      both r x t b p i = exactAt r x t i := by
  constructor
  · intro hall
    by_cases hex : ∃ j k, r i j k ∧
        CountOracle.add x i j k % b = t % b ∧
        CountOracle.add x i j k % p = t % p ∧
        CountOracle.add x i j k ≠ t
    · obtain ⟨j, k, hr, hb, hp, hne⟩ := hex
      set a := CountOracle.add x i j k
      set D := max a t - min a t
      have hd : 0 < D := by omega
      have hL : D < 2 ^ L := by
        have ha : a < 2 ^ L := hx i j k
        omega
      have hfew : #(Q.filter (fun q => q ∣ D)) ≤ L := PrimePool.few hd hL Q hq
      have hnotall : ∃ q ∈ Q, ¬ (q ∣ D) := by
        by_contra h
        push_neg at h
        have hfilt : Q.filter (fun q => q ∣ D) = Q := filter_true_of_mem h
        rw [hfilt] at hfew
        omega
      obtain ⟨q, hqQ, hndvd⟩ := hnotall
      have hmod_pq : a % (p * q) ≠ t % (p * q) := by
        intro hmod
        have hqmod : a ≡ t [MOD q] := by
          have h1 := congrArg (· % q) hmod
          simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left q p)] using h1
        apply hndvd
        by_cases hle : a ≤ t
        · have hD : D = t - a := by omega
          rw [hD]
          exact (Nat.modEq_iff_dvd' hle).mp hqmod
        · have hle' : t ≤ a := by omega
          have hD : D = a - t := by omega
          rw [hD]
          exact (Nat.modEq_iff_dvd' hle').mp hqmod.symm
      have hlt : both r x t b (p * q) i < both r x t b p i := by
        refine qty_lt (fun j' k' h => ⟨h.1, ?_⟩) hr (fun h => hmod_pq h.2) ⟨hb, hp⟩
        have hc := congrArg (· % p) h.2
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right p q)] using hc
      exact (ne_of_lt hlt (hall q hqQ)).elim
    · push_neg at hex
      unfold both exactAt qty
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      by_cases h : r i j k ∧ (CountOracle.add x i j k % b = t % b ∧
          CountOracle.add x i j k % p = t % p)
      · rw [if_pos h, if_pos ⟨h.1, hex j k h.1 h.2.1 h.2.2⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by simp [h'.2]⟩)]
  · intro he q _
    exact le_antisymm (refine_le r x t b p q i) (he ▸ exact_le r x t b (p * q) i)

end PrimeCertify
