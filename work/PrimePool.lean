import Mathlib.Data.Nat.Choose.Factorization

namespace PrimePool

open Finset

def pool (R : ℕ) : Finset ℕ := (range (R + 1)).filter Nat.Prime

private theorem two_pow_le_centralBinom (n : ℕ) : 2 ^ n ≤ Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * 2 ^ (n + 1) ≤ (n + 1) * Nat.centralBinom (n + 1) := by
      rw [Nat.succ_mul_centralBinom_succ]
      calc
        (n + 1) * 2 ^ (n + 1) = 2 * (n + 1) * 2 ^ n := by ring
        _ ≤ 2 * (2 * n + 1) * Nat.centralBinom n := by
          exact Nat.mul_le_mul (by omega) ih
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos n)

private theorem centralBinom_le_pow_pool {n : ℕ} (hn : 1 ≤ n) :
    Nat.centralBinom n ≤ (2 * n) ^ #(pool (2 * n)) := by
  have hprod :
      ∏ p ∈ pool (2 * n), p ^ (Nat.centralBinom n).factorization p = Nat.centralBinom n := by
    rw [pool]
    conv_rhs => rw [← Nat.prod_pow_factorization_centralBinom n]
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose! h
    rw [Nat.factorization_eq_zero_of_non_prime (Nat.centralBinom n) h, pow_zero]
  rw [← hprod]
  calc
    ∏ p ∈ pool (2 * n), p ^ (Nat.centralBinom n).factorization p
      ≤ ∏ _ ∈ pool (2 * n), (2 * n) := by
        refine Finset.prod_le_prod' fun p _ => ?_
        exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ #(pool (2 * n)) := Finset.prod_const _

theorem supply {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * n ≤ 2 ^ k) : n ≤ k * #(pool (2 * n)) := by
  have hpow : 2 ^ n ≤ 2 ^ (k * #(pool (2 * n))) := by
    calc
      2 ^ n ≤ Nat.centralBinom n := two_pow_le_centralBinom n
      _ ≤ (2 * n) ^ #(pool (2 * n)) := centralBinom_le_pow_pool hn
      _ ≤ (2 ^ k) ^ #(pool (2 * n)) := Nat.pow_le_pow_left hk _
      _ = 2 ^ (k * #(pool (2 * n))) := (pow_mul 2 k _).symm
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

private theorem prod_primes_dvd_of_forall_dvd {D : ℕ} {Q : Finset ℕ}
    (hprime : ∀ p ∈ Q, Nat.Prime p) (hdvd : ∀ p ∈ Q, p ∣ D) :
    (∏ p ∈ Q, p) ∣ D := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : Nat.Prime p := hprime p (mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      have hall : ∀ q ∈ s, Nat.Coprime p q := fun q hq =>
        (Nat.coprime_primes hp_prime (hprime q (mem_insert_of_mem hq))).2 (fun h => hp (h ▸ hq))
      clear hp hprime hdvd ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert q t hq iht =>
        rw [Finset.prod_insert hq]
        exact (hall q (mem_insert_self q t)).mul_right
          (iht fun r hr => hall r (mem_insert_of_mem hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih (fun q hq => hprime q (mem_insert_of_mem hq))
          (fun q hq => hdvd q (mem_insert_of_mem hq)))

theorem few {D L : ℕ} (hd : 0 < D) (hL : D < 2 ^ L) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) : #(P.filter (fun p => p ∣ D)) ≤ L := by
  let Q := P.filter (fun p => p ∣ D)
  have hQ_prime : ∀ p ∈ Q, Nat.Prime p := fun p hq => hp p (mem_filter.mp hq).1
  have hQ_dvd : ∀ p ∈ Q, p ∣ D := fun p hq => (mem_filter.mp hq).2
  have hprod_dvd : (∏ p ∈ Q, p) ∣ D := prod_primes_dvd_of_forall_dvd hQ_prime hQ_dvd
  have hprod_le : ∏ p ∈ Q, p ≤ D := Nat.le_of_dvd hd hprod_dvd
  have hpow_le : 2 ^ #Q ≤ ∏ p ∈ Q, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hq => (hQ_prime p hq).two_le
  have hpow_lt : 2 ^ #Q < 2 ^ L := (hpow_le.trans hprod_le).trans_lt hL
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt)

end PrimePool
