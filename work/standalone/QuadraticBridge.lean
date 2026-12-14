import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic reduction to quadratic and cubic modular triple counting

Lean and mathlib 4.24.0. Standalone file.
Start with QuadraticBridge.transfer, .cubic, .quartic, and RetryWire.algorithm.
The earlier cubic-oracle variant is Deterministic.transfer.
The oracle returns an exact ordered pair count at every input row.
The same input length, fixed oracle modulus, index rule and unweighted count
interface suffice for every query. This theorem is conditional on the
count oracle. The number of queries is subpolynomial in N.
The method of greedily selecting primes follows Lemma 11 of
Deterministic 3SUM-Hardness (ITCS 2024), DOI 10.4230/LIPIcs.ITCS.2024.49.
-/

-- ===== PrimePool.lean =====
section UnitPrimePool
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

end UnitPrimePool

-- ===== PrimeBudget.lean =====
section UnitPrimeBudget
namespace PrimeBudget

open PrimePool Finset

def R (a : ℕ) := 2 ^ (a ^ 2 - 1)
def Q (a : ℕ) := 2 ^ (64 * a ^ 2)
def steps (a : ℕ) := 3 * a
def bits (a : ℕ) := 4 * (a + 1) ^ 3 + 2

private theorem add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    calc
      n + 1 + 1 ≤ 2 * (n + 1) := by linarith
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

private theorem pow_le_mul_pool {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k ≤ (2 * k) * #(pool (2 ^ k)) := by
  have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk]
    ring
  have hsup : 2 ^ (k - 1) ≤ k * #(pool (2 * 2 ^ (k - 1))) :=
    supply (Nat.one_le_pow _ _ (by decide)) (le_of_eq h2)
  rw [h2] at hsup
  calc
    2 ^ k = 2 * 2 ^ (k - 1) := h2.symm
    _ ≤ 2 * (k * #(pool (2 ^ k))) := Nat.mul_le_mul_left 2 hsup
    _ = (2 * k) * #(pool (2 ^ k)) := by ring

theorem room {a N : ℕ} (ha : 3 ≤ a) (hN : 2 ^ (a ^ 3) ≤ N) :
    90 * R a ^ steps a ≤ N ^ 3 := by
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel ha2
  have hexp : 7 + (a ^ 2 - 1) * (3 * a) ≤ 3 * a ^ 3 := by nlinarith
  calc
    90 * R a ^ steps a
      = 90 * (2 ^ (a ^ 2 - 1)) ^ (3 * a) := rfl
    _ ≤ 2 ^ 7 * (2 ^ (a ^ 2 - 1)) ^ (3 * a) :=
      Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (7 + (a ^ 2 - 1) * (3 * a)) := by
      rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (3 * a ^ 3) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ (a ^ 3)) ^ 3 := by rw [← pow_mul]; ring_nf
    _ ≤ N ^ 3 := Nat.pow_le_pow_left hN 3

theorem final {a N : ℕ} (ha : 3 ≤ a) (hN : N < 2 ^ ((a + 1) ^ 3)) :
    N ^ 3 * bits a ^ (steps a + 1) < #(pool (Q a)) * #(pool (R a)) ^ steps a := by
  have ha_pow : a + 1 ≤ 2 ^ a := add_one_le_two_pow a
  have ha_le : a ≤ 2 ^ a := le_trans (Nat.le_succ a) ha_pow
  have hbits : bits a ≤ 2 ^ (3 * a + 3) := by
    have hpos : 1 ≤ (a + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos a)
    have h1 : 4 * (a + 1) ^ 3 + 2 ≤ 8 * (a + 1) ^ 3 := by linarith
    calc
      bits a = 4 * (a + 1) ^ 3 + 2 := rfl
      _ ≤ 8 * (a + 1) ^ 3 := h1
      _ ≤ 8 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ha_pow 3)
      _ = 2 ^ (3 * a + 3) := by
        rw [← pow_mul]
        have : 8 = 2 ^ 3 := by decide
        rw [this, ← pow_add]
        congr 1
        ring
  have hQ_coef : 2 * (64 * a ^ 2) ≤ 2 ^ (7 + 2 * a) := by
    calc
      2 * (64 * a ^ 2) = 2 ^ 7 * a ^ 2 := by ring
      _ ≤ 2 ^ 7 * (2 ^ a) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha_le 2)
      _ = 2 ^ (7 + 2 * a) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
  have hR_coef : 2 * (a ^ 2 - 1) ≤ 2 ^ (2 * a + 1) := by
    calc
      2 * (a ^ 2 - 1) ≤ 2 * a ^ 2 := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      _ ≤ 2 * (2 ^ a) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha_le 2)
      _ = 2 ^ (2 * a + 1) := by
        rw [← pow_mul, show 2 * a + 1 = a * 2 + 1 by ring, pow_succ']
  have hQ_sup : Q a ≤ 2 ^ (7 + 2 * a) * #(pool (Q a)) := by
    have h1 : 1 ≤ 64 * a ^ 2 := by nlinarith
    exact le_trans (pow_le_mul_pool h1) (Nat.mul_le_mul_right _ hQ_coef)
  have hR_sup : R a ≤ 2 ^ (2 * a + 1) * #(pool (R a)) := by
    have h1 : 1 ≤ a ^ 2 - 1 := by
      have : 2 ≤ a ^ 2 := by nlinarith
      omega
    exact le_trans (pow_le_mul_pool h1) (Nat.mul_le_mul_right _ hR_coef)
  have hR_pow : R a ^ steps a ≤ (2 ^ (2 * a + 1)) ^ steps a * #(pool (R a)) ^ steps a := by
    calc
      R a ^ steps a ≤ (2 ^ (2 * a + 1) * #(pool (R a))) ^ steps a :=
        Nat.pow_le_pow_left hR_sup _
      _ = (2 ^ (2 * a + 1)) ^ steps a * #(pool (R a)) ^ steps a := mul_pow _ _ _
  let M := 2 ^ (7 + 2 * a) * (2 ^ (2 * a + 1)) ^ steps a
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hN3 : N ^ 3 < (2 ^ ((a + 1) ^ 3)) ^ 3 := Nat.pow_lt_pow_left hN (by decide)
  have hbits_pow : bits a ^ (steps a + 1) ≤ (2 ^ (3 * a + 3)) ^ (steps a + 1) :=
    Nat.pow_le_pow_left hbits _
  have hlhs_lt : N ^ 3 * bits a ^ (steps a + 1) <
      (2 ^ ((a + 1) ^ 3)) ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1) := by
    calc
      N ^ 3 * bits a ^ (steps a + 1)
        ≤ N ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1) := Nat.mul_le_mul_left _ hbits_pow
      _ < (2 ^ ((a + 1) ^ 3)) ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1) :=
        Nat.mul_lt_mul_of_pos_right hN3 (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel (by nlinarith)
  have hexp :
      7 + 2 * a + (2 * a + 1) * (3 * a) + ((a + 1) ^ 3 * 3 + (3 * a + 3) * (3 * a + 1)) ≤
        64 * a ^ 2 + (a ^ 2 - 1) * (3 * a) := by
    nlinarith
  have hchain :
      M * (N ^ 3 * bits a ^ (steps a + 1)) < M * (#(pool (Q a)) * #(pool (R a)) ^ steps a) := by
    calc
      M * (N ^ 3 * bits a ^ (steps a + 1))
        < M * ((2 ^ ((a + 1) ^ 3)) ^ 3 * (2 ^ (3 * a + 3)) ^ (steps a + 1)) :=
          Nat.mul_lt_mul_of_pos_left hlhs_lt hM_pos
      _ = 2 ^ (7 + 2 * a + (2 * a + 1) * (3 * a) + ((a + 1) ^ 3 * 3 + (3 * a + 3) * (3 * a + 1))) := by
        dsimp only [M, steps]
        simp only [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (64 * a ^ 2 + (a ^ 2 - 1) * (3 * a)) :=
        Nat.pow_le_pow_right (by decide) hexp
      _ = Q a * R a ^ steps a := by
        dsimp only [Q, R, steps]
        rw [← pow_mul, ← pow_add]
      _ ≤ (2 ^ (7 + 2 * a) * #(pool (Q a))) *
            ((2 ^ (2 * a + 1)) ^ steps a * #(pool (R a)) ^ steps a) :=
          Nat.mul_le_mul hQ_sup hR_pow
      _ = M * (#(pool (Q a)) * #(pool (R a)) ^ steps a) := by
        dsimp only [M]
        ring
  exact Nat.lt_of_mul_lt_mul_left hchain

end PrimeBudget

end UnitPrimeBudget

-- ===== PrimeGrowth.lean =====
section UnitPrimeGrowth
namespace PrimeGrowth

open Filter

def scale (N : ℕ) : ℕ :=
  Nat.findGreatest (fun a => 2 ^ (a ^ 3) ≤ N) N

theorem sandwich {N : ℕ} (hn : 2 ^ 27 ≤ N) :
    3 ≤ scale N ∧ 2 ^ (scale N ^ 3) ≤ N ∧ N < 2 ^ ((scale N + 1) ^ 3) := by
  have h3N : 3 ≤ N := le_trans (by decide : 3 ≤ 2 ^ 27) hn
  have hP3 : 2 ^ (3 ^ 3) ≤ N := by simpa using hn
  have h3 : 3 ≤ scale N := Nat.le_findGreatest h3N hP3
  have hle : 2 ^ (scale N ^ 3) ≤ N :=
    Nat.findGreatest_spec (P := fun a => 2 ^ (a ^ 3) ≤ N) h3N hP3
  have ha_le_cube : scale N ≤ scale N ^ 3 := Nat.le_self_pow (by decide) _
  have ha1_le_pow : scale N + 1 ≤ 2 ^ scale N := Nat.lt_two_pow_self
  have ha1_le_N : scale N + 1 ≤ N :=
    le_trans ha1_le_pow (le_trans (Nat.pow_le_pow_right (by decide) ha_le_cube) hle)
  have hnot : ¬ (2 ^ ((scale N + 1) ^ 3) ≤ N) :=
    Nat.findGreatest_is_greatest (P := fun a => 2 ^ (a ^ 3) ≤ N)
      (Nat.lt_succ_self (scale N)) ha1_le_N
  exact ⟨h3, hle, Nat.lt_of_not_ge hnot⟩

theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((2 : ℝ) ^ (210 * scale N ^ 2)) < (N : ℝ) ^ δ := by
  let c : ℕ := max 3 (Nat.floor (210 / δ) + 1)
  have hc3 : 3 ≤ c := le_max_left _ _
  have hc_gt : 210 / δ < (c : ℝ) := by
    have hfl : 210 / δ < (Nat.floor (210 / δ) : ℝ) + 1 := Nat.lt_floor_add_one (210 / δ)
    have hle : (Nat.floor (210 / δ) + 1 : ℕ) ≤ c := le_max_right _ _
    have hleR : (Nat.floor (210 / δ) : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hle
    exact lt_of_lt_of_le hfl hleR
  filter_upwards [eventually_ge_atTop (2 ^ (c ^ 3))] with N hN
  have h27 : 2 ^ 27 ≤ N := by
    have hcube : 27 ≤ c ^ 3 := Nat.pow_le_pow_left hc3 3
    exact le_trans (Nat.pow_le_pow_right (by decide) hcube) hN
  obtain ⟨h3, hle, hlt⟩ := sandwich h27
  have hc_le : c ≤ scale N := by
    by_contra h
    push_neg at h
    have h1 : scale N + 1 ≤ c := h
    have h2 : (scale N + 1) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left h1 3
    have h3' : 2 ^ ((scale N + 1) ^ 3) ≤ 2 ^ (c ^ 3) := Nat.pow_le_pow_right (by decide) h2
    omega
  have ha_gt : 210 / δ < (scale N : ℝ) := lt_of_lt_of_le hc_gt (by exact_mod_cast hc_le)
  have ha_mul : (210 : ℝ) < (scale N : ℝ) * δ := (div_lt_iff₀ hd).mp ha_gt
  have ha_pos : (0 : ℝ) < (scale N : ℝ) := by exact_mod_cast (by omega : 0 < scale N)
  have hexp : ((210 * scale N ^ 2 : ℕ) : ℝ) < ((scale N ^ 3 : ℕ) : ℝ) * δ := by
    push_cast
    nlinarith [sq_pos_of_pos ha_pos]
  have hleR : ((2 : ℝ) ^ (scale N ^ 3)) ≤ (N : ℝ) := by exact_mod_cast hle
  calc
    ((2 : ℝ) ^ (210 * scale N ^ 2))
        = (2 : ℝ) ^ ((210 * scale N ^ 2 : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) _).symm
    _ < (2 : ℝ) ^ (((scale N ^ 3 : ℕ) : ℝ) * δ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    _ = ((2 : ℝ) ^ ((scale N ^ 3 : ℕ) : ℝ)) ^ δ := Real.rpow_mul (by norm_num) _ _
    _ = ((2 : ℝ) ^ (scale N ^ 3)) ^ δ := by rw [Real.rpow_natCast]
    _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hleR hd.le

end PrimeGrowth

end UnitPrimeGrowth

-- ===== PrimeCalls.lean =====
section UnitPrimeCalls
namespace PrimeCalls

open PrimeBudget Filter

def calls (a : ℕ) := steps a * (9*(R a+1)) + 90*(Q a+1)^3

theorem bound {a : ℕ} (ha : 3 ≤ a) : calls a ≤ 2^(210*a^2) := by
  have ha_pow : a ≤ 2 ^ a := le_of_lt Nat.lt_two_pow_self
  have hsteps : steps a ≤ 2 ^ (a + 2) := by
    calc
      steps a = 3 * a := rfl
      _ ≤ 4 * 2 ^ a := Nat.mul_le_mul (by decide) ha_pow
      _ = 2 ^ (a + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_comm]
  have hR1 : R a + 1 ≤ 2 ^ (a ^ 2 + 1) := by
    have hRpos : 1 ≤ R a := Nat.one_le_pow _ _ (by decide)
    have hRle : R a ≤ 2 ^ (a ^ 2) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    calc
      R a + 1 ≤ 2 * R a := by omega
      _ ≤ 2 * 2 ^ (a ^ 2) := Nat.mul_le_mul_left 2 hRle
      _ = 2 ^ (a ^ 2 + 1) := by ring
  have hterm1 : steps a * (9 * (R a + 1)) ≤ 2 ^ (209 * a ^ 2) := by
    have hexp1 : a + 2 + 4 + (a ^ 2 + 1) ≤ 209 * a ^ 2 := by nlinarith
    calc
      steps a * (9 * (R a + 1))
          ≤ 2 ^ (a + 2) * (2 ^ 4 * 2 ^ (a ^ 2 + 1)) :=
            Nat.mul_le_mul hsteps (Nat.mul_le_mul (by decide) hR1)
      _ = 2 ^ (a + 2 + 4 + (a ^ 2 + 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
      _ ≤ 2 ^ (209 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp1
  have hQ1 : Q a + 1 ≤ 2 ^ (64 * a ^ 2 + 1) := by
    have hQpos : 1 ≤ Q a := Nat.one_le_pow _ _ (by decide)
    calc
      Q a + 1 ≤ 2 * Q a := by omega
      _ = 2 * 2 ^ (64 * a ^ 2) := rfl
      _ = 2 ^ (64 * a ^ 2 + 1) := by ring
  have hterm2 : 90 * (Q a + 1) ^ 3 ≤ 2 ^ (209 * a ^ 2) := by
    have hexp2 : 7 + (64 * a ^ 2 + 1) * 3 ≤ 209 * a ^ 2 := by nlinarith
    calc
      90 * (Q a + 1) ^ 3
          ≤ 2 ^ 7 * (2 ^ (64 * a ^ 2 + 1)) ^ 3 :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hQ1 3)
      _ = 2 ^ (7 + (64 * a ^ 2 + 1) * 3) := by
            rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (209 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp2
  have hexp3 : 209 * a ^ 2 + 1 ≤ 210 * a ^ 2 := by nlinarith
  calc
    calls a = steps a * (9 * (R a + 1)) + 90 * (Q a + 1) ^ 3 := rfl
    _ ≤ 2 ^ (209 * a ^ 2) + 2 ^ (209 * a ^ 2) := Nat.add_le_add hterm1 hterm2
    _ = 2 ^ (209 * a ^ 2 + 1) := by ring
    _ ≤ 2 ^ (210 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp3

theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (calls (PrimeGrowth.scale N) : ℝ) < (N : ℝ) ^ δ := by
  filter_upwards [eventually_ge_atTop (2 ^ 27), PrimeGrowth.subpower δ hd] with N hN hsub
  have h3 : 3 ≤ PrimeGrowth.scale N := (PrimeGrowth.sandwich hN).1
  have hbdR : (calls (PrimeGrowth.scale N) : ℝ) ≤ (2 : ℝ) ^ (210 * PrimeGrowth.scale N ^ 2) := by
    exact_mod_cast bound h3
  exact lt_of_le_of_lt hbdR hsub

end PrimeCalls

end UnitPrimeCalls

-- ===== CountOracle.lean =====
/-!
The reduction only changes input symbols, never the number or identity of
rows. Its oracle gives exact counts for ordered pairs and a fixed policy
on indices. The two standard policies permit repetition or require three
different indices. No oracle observation of a particular witness is needed.
-/
noncomputable section UnitCountOracle
namespace CountOracle
open Finset
open scoped Classical
variable {N C : ℕ}

abbrev Rule (N : ℕ) := Fin N → Fin N → Fin N → Prop
abbrev Oracle (N : ℕ) := (Fin N → ℕ) → Fin N → ℕ

def policy (d : Bool) : Rule N := fun i j k => d = true → i ≠ j ∧ i ≠ k ∧ j ≠ k

def qty (r f : Rule N) (i : Fin N) := ∑ j, ∑ k, if r i j k ∧ f i j k then 1 else (0:ℕ)
def add (x : Fin N → ℕ) (i j k : Fin N) := x i + x j + x k

def spec (r : Rule N) (M : ℕ) (x : Fin N → ℕ) :=
  qty r (fun i j k => add x i j k % M = 0)

def implements (r : Rule N) (C : ℕ) (O : Oracle N) :=
  ∀ x : Fin N → ℕ, (∀ i, x i < C) → O x = spec r C x

def exactAt (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :=
  qty r (fun i j k => add x i j k = t)

def hits (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b)

def both (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b ∧ add x i j k % p = t % p)

theorem qty_union {I : Type} (U : Finset I) (r : Rule N) (f : I → Rule N) (g : Rule N)
    (i : Fin N) (he : ∀ j k, g i j k ↔ ∃! a, a ∈ U ∧ f a i j k) 
    (hf : ∀ a ∈ U, ∀ j k, f a i j k → g i j k) :
    ∑ a ∈ U, qty r (f a) i = qty r g i := by
  unfold qty
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  by_cases hr : r i j k
  · by_cases hg : g i j k
    · obtain ⟨a,⟨ha,ha'⟩,hu⟩ := (he j k).mp hg
      rw [sum_eq_single_of_mem a ha]
      · simp [hg,hr,ha']
      intro a' ha' he'
      exact if_neg fun h => he' (hu a' ⟨ha',h.2⟩)
    · rw [if_neg (fun h => hg h.2)]
      exact sum_eq_zero fun a ha => if_neg fun h => hg (hf a ha j k h.2)
  · simp [hr]

theorem mono {r f g : Rule N} (h : ∀ i j k, f i j k → g i j k)
    (i : Fin N) : qty r f i ≤ qty r g i := by
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro k _
  by_cases hf : r i j k ∧ f i j k
  · rw [if_pos hf,if_pos ⟨hf.1,h i j k hf.2⟩]
  · rw [if_neg hf]; exact Nat.zero_le _

theorem exact_le (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) (i : Fin N) :
    exactAt r x t i ≤ both r x t b p i :=
  mono (fun _ _ _ h => by simp only [h,and_self]) i

theorem wraps {M : ℕ} (r : Rule N) (x : Fin N → ℕ) (hx : ∀ j, x j < M)
    (i : Fin N) : ∑ w : Fin 3, exactAt r x (w.val*M) i = spec r M x i := by
  refine qty_union univ r (fun w : Fin 3 => fun i j k => add x i j k = w.val*M)
    (fun i j k => add x i j k % M = 0) i ?_ ?_
  · intro j k
    have hp : 0 < M := (Nat.zero_le _).trans_lt (hx i)
    have hv : add x i j k < 3*M := by unfold add; have := hx i; have := hx j; have := hx k; omega
    constructor
    · intro h
      have ha := Nat.div_add_mod (add x i j k) M
      rw [h,add_zero,mul_comm] at ha
      refine ⟨⟨add x i j k/M, (Nat.div_lt_iff_lt_mul hp).mpr hv⟩,⟨mem_univ _,ha.symm⟩,?_⟩
      intro b hb
      exact Fin.ext (mul_right_cancel₀ hp.ne' (hb.2.symm.trans ha.symm))
    · rintro ⟨a,⟨_,he⟩,_⟩
      simp [he]
  · intro w _ j k hw; simp [hw]

end CountOracle

end UnitCountOracle

-- ===== CubicTags.lean =====
section UnitCubicTags
namespace CubicTags

def encode (C b t c h x s : ℕ) := (3*(x%b + 3*b*s) + C - (t%b+c*b + 3*b*h)) % C

theorem test {C b t c h x y z r s u : ℕ} (hb : 0 < b) (hc : 90*b ≤ C) (h₁ : c < 3) (h₂ : h < 10)
    (hr : r ≤ 3) (hs : s ≤ 3) (hu : u ≤ 3) :
    (encode C b t c h x r + encode C b t c h y s + encode C b t c h z u) % C = 0 ↔
      x%b + y%b + z%b = t%b + c*b ∧ r+s+u = h := by
  have hx := Nat.mod_lt x hb
  have hy := Nat.mod_lt y hb
  have hz := Nat.mod_lt z hb
  have ht := Nat.mod_lt t hb
  have hcb : c * b ≤ 2 * b := Nat.mul_le_mul_right b (by omega)
  have hhb : 3 * b * h ≤ 3 * b * 9 := Nat.mul_le_mul_left (3 * b) (by omega)
  have hrb : 3 * b * r ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hr
  have hsb : 3 * b * s ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hs
  have hub : 3 * b * u ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hu
  let px := x % b + 3 * b * r
  let py := y % b + 3 * b * s
  let pz := z % b + 3 * b * u
  let q := t % b + c * b + 3 * b * h
  have hq : q < 30 * b := by dsimp only [q]; omega
  have hpx : px < 10 * b := by dsimp only [px]; omega
  have hpy : py < 10 * b := by dsimp only [py]; omega
  have hpz : pz < 10 * b := by dsimp only [pz]; omega
  have hL : 3 * (px + py + pz) < C := by omega
  have hR : 3 * q < C := by omega
  have hmod :
      encode C b t c h x r + encode C b t c h y s + encode C b t c h z u ≡
        (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) [MOD C] := by
    unfold encode
    exact ((Nat.mod_modEq _ C).add (Nat.mod_modEq _ C)).add (Nat.mod_modEq _ C)
  have hsum :
      (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) + 3 * q =
        3 * (px + py + pz) + 3 * C := by omega
  constructor
  · intro h0
    have h0' : encode C b t c h x r + encode C b t c h y s + encode C b t c h z u ≡ 0 [MOD C] := by
      simpa [Nat.ModEq] using h0
    have hS0 : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) ≡ 0 [MOD C] :=
      hmod.symm.trans h0'
    have hadd : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) + 3 * q ≡ 0 + 3 * q [MOD C] :=
      hS0.add_right (3 * q)
    rw [hsum, Nat.zero_add] at hadd
    have hLR : 3 * (px + py + pz) ≡ 3 * q [MOD C] := by
      have h3C : 3 * (px + py + pz) + 3 * C ≡ 3 * (px + py + pz) [MOD C] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact h3C.symm.trans hadd
    have heqLR : 3 * (px + py + pz) = 3 * q := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hR] at hLR
      exact hLR
    have heq : x % b + y % b + z % b + 3 * b * (r + s + u) = t % b + c * b + 3 * b * h := by
      dsimp only [px, py, pz, q] at heqLR
      have hmul : 3 * b * (r + s + u) = 3 * b * r + 3 * b * s + 3 * b * u := by
        rw [Nat.mul_add, Nat.mul_add]
      omega
    have hrsu : r + s + u = h := by
      rcases lt_trichotomy (r + s + u) h with hlt | heq' | hgt
      · have hle : 3 * b * (r + s + u + 1) ≤ 3 * b * h := Nat.mul_le_mul_left (3 * b) hlt
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      · exact heq'
      · have hle : 3 * b * (h + 1) ≤ 3 * b * (r + s + u) := Nat.mul_le_mul_left (3 * b) hgt
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
    refine ⟨?_, hrsu⟩
    rw [hrsu] at heq
    omega
  · rintro ⟨hxyz, hrsu⟩
    have hmul : 3 * b * (r + s + u) = 3 * b * r + 3 * b * s + 3 * b * u := by
      rw [Nat.mul_add, Nat.mul_add]
    have hpeq : px + py + pz = q := by
      dsimp only [px, py, pz, q]
      rw [← hrsu]
      omega
    have hS : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) = 3 * C := by omega
    rw [Nat.ModEq] at hmod
    rw [hmod, hS, Nat.mul_mod_left]

theorem carry {b : ℕ} (hb : 0 < b) (x y z t : ℕ) :
    (x+y+z)%b = t%b ↔ ∃ c : Fin 3, x%b + y%b + z%b = t%b + c.val*b := by
  have hmod : (x + y + z) % b = (x % b + y % b + z % b) % b :=
    (((Nat.mod_modEq x b).add (Nat.mod_modEq y b)).add (Nat.mod_modEq z b)).symm
  rw [hmod]
  constructor
  · intro heq
    have hx := Nat.mod_lt x hb
    have hy := Nat.mod_lt y hb
    have hz := Nat.mod_lt z hb
    have hlt : (x % b + y % b + z % b) / b < 3 :=
      Nat.div_lt_of_lt_mul (by omega)
    refine ⟨⟨(x % b + y % b + z % b) / b, hlt⟩, ?_⟩
    have hdiv := Nat.div_add_mod (x % b + y % b + z % b) b
    rw [heq, Nat.mul_comm] at hdiv
    dsimp only
    omega
  · rintro ⟨c, hc⟩
    rw [hc, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem unique {b : ℕ} (hb : 0 < b) (x y z t : ℕ) (c d : Fin 3)
    (hc : x%b + y%b + z%b = t%b + c.val*b) (hd : x%b + y%b + z%b = t%b + d.val*b) : c = d := by
  have hmul : c.val * b = d.val * b := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hb hmul)

end CubicTags

end UnitCubicTags

-- ===== TaggedOracle.lean =====
/-!
A single unweighted count oracle with modulus C does all the work.
For fixed b, t and labels, three small-sum cases and ten label sums
cover the whole input. The labels never change the witness policy.
-/
noncomputable section UnitTaggedOracle
namespace TaggedOracle
open Finset CountOracle
open scoped Classical
variable {N C b : ℕ} {r : Rule N} {O : Oracle N}

def ask (O : Oracle N) (C b t : ℕ) (x s : Fin N → ℕ) (h : ℕ) (i : Fin N) :=
  ∑ c : Fin 3, O (fun j => CubicTags.encode C b t c.val h (x j) (s j)) i

theorem ask_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t : ℕ) (x s : Fin N → ℕ) (hs : ∀ j, s j ≤ 3) (h : ℕ) (hh : h < 10) (i : Fin N) :
    ask O C b t x s h i =
      qty r (fun i j k => CountOracle.add x i j k % b = t%b ∧ CountOracle.add s i j k = h) i := by
  let f := fun c : Fin 3 => fun i j k : Fin N =>
    x i%b + x j%b + x k%b = t%b+c.val*b ∧ CountOracle.add s i j k = h
  have hone (c : Fin 3) : O (fun j => CubicTags.encode C b t c.val h (x j) (s j)) i =
      qty r (f c) i := by
    rw [ho (fun j => CubicTags.encode C b t c.val h (x j) (s j)) (fun j => Nat.mod_lt _ (by omega : 0 < C))]
    unfold spec
    congr 1
    funext l j k
    exact propext (CubicTags.test hb hc c.isLt hh (hs l) (hs j) (hs k))
  unfold ask
  simp_rw [hone]
  refine qty_union univ r f _ i ?_ ?_
  · intro j k
    simp only [CountOracle.add,CubicTags.carry hb,mem_univ,true_and,f]
    constructor
    · rintro ⟨⟨c,he⟩,hg⟩
      exact ⟨c,⟨he,hg⟩,fun d hd => CubicTags.unique hb _ _ _ _ d c hd.1 he⟩
    · rintro ⟨c,⟨he,hg⟩,_⟩
      exact ⟨⟨c,he⟩,hg⟩
  · intro c _ j k he
    exact ⟨(CubicTags.carry hb _ _ _ _).mpr ⟨c,he.1⟩,he.2⟩

def probe (O : Oracle N) (C b t : ℕ) (x : Fin N → ℕ) :=
  ask O C b t x (fun _ => 0) 0

theorem probe_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t : ℕ) (x : Fin N → ℕ) : probe O C b t x = hits r x t b := by
  funext i
  rw [probe,ask_eq ho hb hc _ _ _ (fun _ => by decide) _ (by decide)]
  simp [hits,CountOracle.add]

def code (u v y : ℕ) := if y = u then 1 else if y = v then 3 else 0
def target (u v : ℕ) := if u = v then 2 else 4

theorem pair (u v a b : ℕ) (hu : u ≤ v) :
    code u v a + code u v b = target u v ↔ min a b = u ∧ max a b = v := by
  unfold code target
  split_ifs <;> omega

theorem code_bound (u v y : ℕ) : code u v y ≤ 3 := by unfold code; split_ifs <;> decide

def pairs (p : ℕ) := ((range p) ×ˢ (range p)).filter fun z => z.1 ≤ z.2

def tags (x : Fin N → ℕ) (p : ℕ) (z : ℕ × ℕ) (j : Fin N) := code z.1 z.2 (x j%p)

def bucket (x : Fin N → ℕ) (t b p : ℕ) (z : ℕ × ℕ) : Rule N := fun i j k =>
  (x i + z.1 + z.2)%p = t%p ∧ CountOracle.add x i j k % b = t%b ∧
  min (x j%p) (x k%p) = z.1 ∧ max (x j%p) (x k%p) = z.2

/-- Each row uses its own label to choose one of the ten precomputed
outputs. There are at most 30 oracle calls per pair of residue classes. -/
def entry (O : Oracle N) (C b t p : ℕ) (x : Fin N → ℕ) (z : ℕ × ℕ) (i : Fin N) :=
  if (x i+z.1+z.2)%p = t%p then
    ask O C b t x (tags x p z) (tags x p z i + target z.1 z.2) i else 0

theorem entry_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t p : ℕ) (x : Fin N → ℕ) (z : ℕ × ℕ) (hz : z ∈ pairs p) (i : Fin N) :
    entry O C b t p x z i = qty r (bucket x t b p z) i := by
  have hu := (mem_filter.mp hz).2
  have hs (j) : tags x p z j ≤ 3 := code_bound _ _ _
  have hh : tags x p z i + target z.1 z.2 < 10 := by
    have := hs i; unfold target; split <;> omega
  unfold entry
  split
  · rename_i h
    rw [ask_eq ho hb hc t x _ hs _ hh]
    unfold qty
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    have he : CountOracle.add (tags x p z) i j k = tags x p z i + target z.1 z.2 ↔
        min (x j%p) (x k%p) = z.1 ∧ max (x j%p) (x k%p) = z.2 := by
      rw [CountOracle.add,add_assoc,add_right_inj]
      exact pair _ _ _ _ hu
    simp only [he,bucket,h,true_and]
  · rename_i h; simp [qty,bucket,h]

def refineCount (O : Oracle N) (C b t p : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  ∑ z ∈ pairs p, entry O C b t p x z i

theorem sum_sorted (x y z p : ℕ) :
    (x + min (y%p) (z%p) + max (y%p) (z%p)) % p = (x+y+z)%p := by
  rw [add_assoc,min_add_max,← add_assoc]
  exact ((Nat.ModEq.refl _).add (Nat.mod_modEq y p)).add (Nat.mod_modEq z p)

theorem refine_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t p : ℕ) (hp : 0 < p) (x : Fin N → ℕ) : refineCount O C b t p x = both r x t b p := by
  funext i
  unfold refineCount
  rw [sum_congr (s₂:=pairs p) rfl (g:=fun z => qty r (bucket x t b p z) i)
    (fun z hz => entry_eq ho hb hc _ _ x z hz i)]
  have ret (z) (j k) (h : bucket x t b p z i j k) : CountOracle.add x i j k % b = t%b ∧
      CountOracle.add x i j k % p = t%p := by
    refine ⟨h.2.1,?_⟩
    rw [CountOracle.add,← sum_sorted, h.2.2.1,h.2.2.2]
    exact h.1
  refine qty_union (pairs p) r (bucket x t b p) _ i ?_ (fun z _ j k => ret z j k)
  intro j k
  constructor
  · rintro ⟨h₁,h₂⟩
    let a := x j%p
    let b' := x k%p
    refine ⟨(min a b',max a b'),⟨?_,?_,h₁,rfl,rfl⟩,?_⟩
    · have ha : a < p := Nat.mod_lt _ hp
      have hb' : b' < p := Nat.mod_lt _ hp
      simp only [pairs,mem_filter,mem_product,mem_range]
      omega
    · exact (sum_sorted _ _ _ _).trans h₂
    · intro z hz; exact Prod.ext hz.2.2.2.1.symm hz.2.2.2.2.symm
  · rintro ⟨z,⟨_,h⟩,_⟩; exact ret z j k h

end TaggedOracle

end UnitTaggedOracle

-- ===== PrimeLoss.lean =====
noncomputable section UnitPrimeLoss
namespace PrimeLoss
open Finset CountOracle
open scoped Classical
variable {N L : ℕ}

def bad (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :=
  ∑ i, qty r (fun i j k => CountOracle.add x i j k % b = t % b ∧ CountOracle.add x i j k ≠ t) i

def extra (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :=
  ∑ i, qty r (fun i j k =>
    CountOracle.add x i j k % b = t % b ∧
    CountOracle.add x i j k ≠ t ∧
    CountOracle.add x i j k % p = t % p) i

theorem shrink (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hx : ∀ i j k, CountOracle.add x i j k < 2 ^ L)
    (ht : t < 2 ^ L) :
    ∑ p ∈ P, extra r x t b p ≤ bad r x t b * L := by
  unfold extra bad qty
  dsimp only
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  set a := CountOracle.add x i j k
  by_cases h : r i j k ∧ (a % b = t % b ∧ a ≠ t)
  · rw [if_pos h, one_mul]
    set D := max a t - min a t
    have hd : 0 < D := by
      have hne : a ≠ t := h.2.2
      omega
    have hL : D < 2 ^ L := by
      have ha : a < 2 ^ L := hx i j k
      omega
    refine le_trans ?_ (PrimePool.few hd hL P hp)
    rw [card_filter]
    refine sum_le_sum fun p _ => ?_
    by_cases hp' : a % p = t % p
    · have hdvd : p ∣ D := by
        have hmod : a ≡ t [MOD p] := hp'
        by_cases hle : a ≤ t
        · have hD : D = t - a := by omega
          rw [hD]
          exact (Nat.modEq_iff_dvd' hle).mp hmod
        · have hle' : t ≤ a := by omega
          have hD : D = a - t := by omega
          rw [hD]
          exact (Nat.modEq_iff_dvd' hle').mp hmod.symm
      simp [h.1, h.2.1, h.2.2, hp', hdvd]
    · simp [hp']
  · rw [if_neg h, zero_mul]
    refine Nat.le_of_eq (sum_eq_zero fun p _ => ?_)
    exact if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩

theorem weak (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :
    bad r x t (b * p) ≤ extra r x t b p := by
  unfold bad extra
  refine sum_le_sum fun i _ => mono ?_ i
  intro i' j k h
  refine ⟨?_, h.2, ?_⟩
  · have h1 := congrArg (· % b) h.1
    simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right b p)] using h1
  · have h2 := congrArg (· % p) h.1
    simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left p b)] using h2

end PrimeLoss

end UnitPrimeLoss

-- ===== CountGreedy.lean =====
/-!
The input to each choice is the array of observed counts. The additive
contribution from genuine triples is independent of the modulus. A tie
always goes to the numerically smallest prime in the given pool.
-/
noncomputable section UnitCountGreedy
namespace CountGreedy
open Finset CountOracle TaggedOracle PrimeLoss
open scoped Classical
variable {N C b L R : ℕ} {r : Rule N} {O : Oracle N} {P : Finset ℕ}

def leaders (P : Finset ℕ) (f : ℕ → ℕ) :=
  P.filter fun p => ∀ q ∈ P, f p ≤ f q

theorem present (hP : P.Nonempty) (f : ℕ → ℕ) : (leaders P f).Nonempty := by
  obtain ⟨p,hp,h⟩ := exists_min_image P f hP
  exact ⟨p,mem_filter.mpr ⟨hp,h⟩⟩

def pick (P : Finset ℕ) (f : ℕ → ℕ) :=
  if h : P.Nonempty then (leaders P f).min' (present h f) else 1

theorem best (hP : P.Nonempty) (f : ℕ → ℕ) :
    pick P f ∈ P ∧ ∀ p ∈ P, f (pick P f) ≤ f p := by
  rw [pick,dif_pos hP]
  exact mem_filter.mp (min'_mem _ _)

theorem pick_congr {f g : ℕ → ℕ} (h : ∀ p ∈ P, f p = g p) :
    pick P f = pick P g := by
  have he : leaders P f = leaders P g := by
    ext p
    simp only [leaders,mem_filter]
    refine and_congr_right fun hp => ?_
    exact forall_congr' fun q => forall_congr' fun hq => by rw [h p hp,h q hq]
  unfold pick
  split
  · congr 1
  · rfl

theorem total (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :
    ∑ i, hits r x t b i = (∑ i, exactAt r x t i) + bad r x t b := by
  unfold hits exactAt bad qty
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro k _
  by_cases he : CountOracle.add x i j k = t
  · simp [he]
  · simp [he]

theorem total_both (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :
    ∑ i, both r x t b p i = (∑ i, exactAt r x t i) + extra r x t b p := by
  unfold both exactAt extra qty
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro k _
  by_cases he : CountOracle.add x i j k = t
  · simp [he]
  · simp [he]

theorem initial (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :
    bad r x t 1 ≤ N^3 := by
  have h : ∑ _ : Fin N, ∑ _ : Fin N, ∑ _ : Fin N, (1:ℕ) = N^3 := by
    simp; ring
  rw [← h]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro k _
  split <;> decide

def score (O : Oracle N) (C b t : ℕ) (x : Fin N → ℕ) (p : ℕ) :=
  ∑ i, probe O C (b*p) t x i

def advance (O : Oracle N) (C : ℕ) (P : Finset ℕ) (x : Fin N → ℕ) (t b : ℕ) :=
  b * pick P (score O C b t x)

def run (O : Oracle N) (C : ℕ) (P : Finset ℕ) (x : Fin N → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | s+1 => advance O C P x t (run O C P x t s)

theorem step (ho : implements r C O) (hP : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hb : 0 < b) (hc : 90*(b*R) ≤ C)
    (x : Fin N → ℕ) (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ)
    (ht : t < 2^L) :
    let a := advance O C P x t b
    0 < a ∧ a ≤ b*R ∧ #P * bad r x t a ≤ bad r x t b * L := by
  let f := score O C b t x
  have h := best hP f
  have he (p) (h₁ : p ∈ P) : f p = (∑ i, exactAt r x t i) + bad r x t (b*p) := by
    have ht' := (Nat.mul_le_mul_left 90 (Nat.mul_le_mul_left b (hr p h₁))).trans hc
    unfold f score
    rw [probe_eq ho (Nat.mul_pos hb (hp p h₁).pos) ht',total]
  refine ⟨Nat.mul_pos hb (hp _ h.1).pos,Nat.mul_le_mul_left b (hr _ h.1),?_⟩
  have hv (p) (h₁ : p ∈ P) : bad r x t (advance O C P x t b) ≤ extra r x t b p := by
    have h₂ := h.2 p h₁
    rw [he _ h.1,he _ h₁] at h₂
    exact (Nat.le_of_add_le_add_left h₂).trans (weak _ _ _ _ _)
  refine le_trans ?_ (shrink r x t b P hp hx ht)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hv

theorem bound (ho : implements r C O) (hP : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (s : ℕ) (hc : 90*R^s ≤ C) :
    let a := run O C P x t s
    0 < a ∧ a ≤ R^s ∧ #P^s * bad r x t a ≤ N^3 * L^s := by
  induction s with
  | zero => simpa only [run,pow_zero,one_mul,mul_one,le_refl,true_and] using
      And.intro (by decide : 0 < 1) (initial r x t)
  | succ s ih =>
    have hc' := (Nat.mul_le_mul_left 90 (Nat.pow_le_pow_right hR (Nat.le_succ s))).trans hc
    let a := run O C P x t s
    obtain ⟨ha,ha',hi⟩ := ih hc'
    rw [pow_succ] at hc
    have hba := (Nat.mul_le_mul_left 90 (Nat.mul_le_mul_right R ha')).trans hc
    obtain ⟨hz,hz',hh⟩ := step ho hP hp hr ha hba x hx t ht
    refine ⟨hz,hz'.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ha'),?_⟩
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans (by
      rw [← mul_assoc,pow_succ L s,← mul_assoc]; exact Nat.mul_le_mul_right _ hi)

end CountGreedy

end UnitCountGreedy

-- ===== PrimeBridge.lean =====
/-!
Exact deterministic transfer from a fixed count oracle at C. The final
tests use pair labels to impose a second congruence without consuming
the product modulus b*p. That distinction keeps the vocabulary at C.
-/
noncomputable section UnitPrimeBridge
namespace PrimeBridge
open Finset CountOracle TaggedOracle PrimeLoss CountGreedy PrimePool
open scoped Classical
variable {N C L b R : ℕ} {r : Rule N} {O : Oracle N} {P Q : Finset ℕ}

def finish (O : Oracle N) (C b : ℕ) (Q : Finset ℕ) (x : Fin N → ℕ) (t : ℕ) (i : Fin N) :=
  let f := fun p => refineCount O C b t p x i
  f (pick Q f)

theorem clear (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ)
    (h : extra r x t b p = 0) :
    both r x t b p = exactAt r x t := by
  have he := total_both r x t b p
  rw [h,add_zero] at he
  funext i
  by_contra hne
  have hh := sum_lt_sum (s:=univ) (fun j _ => exact_le r x t b p j)
    ⟨i,mem_univ _, lt_of_le_of_ne (exact_le r x t b p i) (Ne.symm hne)⟩
  exact (ne_of_lt hh) he.symm

theorem clean_prime (hq : ∀ p ∈ Q, Nat.Prime p) (r : Rule N) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t b : ℕ) (ht : t < 2^L)
    (hf : bad r x t b * L < #Q) :
    ∃ p ∈ Q, both r x t b p = exactAt r x t := by
  have hs := (shrink r x t b Q hq hx ht).trans_lt hf
  by_contra! h
  have hh : (∑ _ ∈ Q, (1:ℕ)) ≤ ∑ p ∈ Q, extra r x t b p := by
    exact sum_le_sum fun p hp => Nat.pos_of_ne_zero fun hh => h p hp (clear r x t b p hh)
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  exact (not_le.mpr hs) hh

theorem finish_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (hq : ∀ p ∈ Q, Nat.Prime p) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (hf : bad r x t b * L < #Q) :
    finish O C b Q x t = exactAt r x t := by
  obtain ⟨p,hp,he⟩ := clean_prime hq r x hx t b ht hf
  funext i
  let f := fun q => refineCount O C b t q x i
  have ha := best (show Q.Nonempty from ⟨p,hp⟩) f
  have hv (q) (h : q ∈ Q) : f q = both r x t b q i :=
    congrFun (refine_eq ho hb hc t q (hq q h).pos x) i
  change f (pick Q f) = _
  apply le_antisymm
  · exact (ha.2 p hp).trans_eq ((hv _ hp).trans (congrFun he i))
  · rw [hv _ ha.1]; exact exact_le _ _ _ _ _ _

def solve (O : Oracle N) (C : ℕ) (P Q : Finset ℕ) (s : ℕ) (x : Fin N → ℕ) (t : ℕ) :=
  finish O C (CountGreedy.run O C P x t s) Q x t

theorem solve_eq (ho : implements r C O) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ Q, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (s : ℕ) (hc : 90*R^s ≤ C) (hf : N^3 * L^(s+1) < #Q * #P^s) :
    solve O C P Q s x t = exactAt r x t := by
  obtain ⟨ha,ha',h⟩ := CountGreedy.bound ho hP hp hr hR x hx t ht s hc
  apply finish_eq ho ha ((Nat.mul_le_mul_left _ ha').trans hc) hq x hx t ht
  have hu := Nat.mul_le_mul_right L h
  rw [mul_assoc, mul_assoc, ← pow_succ] at hu
  rw [mul_comm #Q] at hf
  exact Nat.lt_of_mul_lt_mul_left (hu.trans_lt hf)

def transfer (O : Oracle N) (C M : ℕ) (P Q : Finset ℕ) (s : ℕ) : Oracle N :=
  fun x i => ∑ w : Fin 3, solve O C P Q s x (w.val*M) i

theorem transfer_eq {M s : ℕ} (ho : implements r C O) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ Q, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (hm : 3*M < 2^L)
    (hc : 90*R^s ≤ C) (hf : N^3 * L^(s+1) < #Q * #P^s) :
    implements r M (transfer O C M P Q s) := by
  intro x hx
  have ha (i j k) : CountOracle.add x i j k < 2^L := by
    have := hx i; have := hx j; have := hx k
    unfold CountOracle.add; omega
  funext i
  rw [transfer,← wraps r x hx i]
  apply sum_congr rfl
  intro w _
  have hw := Nat.mul_le_mul_right M w.isLt.le
  rw [solve_eq ho hP hp hq hr hR x ha _ (hw.trans_lt hm) s hc hf]

def cubicTo (O : Oracle N) (M : ℕ) : Oracle N :=
  let a := PrimeGrowth.scale N
  transfer O (N^3) M (pool (PrimeBudget.R a)) (pool (PrimeBudget.Q a)) (PrimeBudget.steps a)

theorem reduction {M : ℕ} (hn : 2^27 ≤ N) (hm : M ≤ N^4)
    (ho : implements r (N^3) O) : implements r M (cubicTo O M) := by
  let a := PrimeGrowth.scale N
  obtain ⟨ha,h₁,h₂⟩ := PrimeGrowth.sandwich hn
  have hR : 2 ≤ PrimeBudget.R a := by
    have h : 1 ≤ a^2-1 := by change 3 ≤ a at ha; nlinarith [Nat.sub_add_cancel (show 1 ≤ a^2 by nlinarith)]
    exact (show 2^1 ≤ 2^(a^2-1) from Nat.pow_le_pow_right (by decide) h)
  have hP : (pool (PrimeBudget.R a)).Nonempty :=
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hp (k p : ℕ) (h : p ∈ pool k) := (mem_filter.mp h).2
  have hr (p : ℕ) (h : p ∈ pool (PrimeBudget.R a)) : p ≤ PrimeBudget.R a :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have ht : 3*M < 2^PrimeBudget.bits a := by
    have hn' : N^4 < (2^((a+1)^3))^4 := Nat.pow_lt_pow_left h₂ (by decide)
    unfold PrimeBudget.bits
    rw [pow_add,mul_comm 4 ((a+1)^3),pow_mul]
    omega
  exact transfer_eq ho hP (hp _) (hp _) hr (by omega) ht (PrimeBudget.room ha h₁)
    (PrimeBudget.final ha h₂)

theorem quartic (hn : 2^27 ≤ N) (ho : implements r (N^3) O) :
    implements r (N^4) (cubicTo O (N^4)) :=
  reduction hn le_rfl ho

end PrimeBridge

end UnitPrimeBridge

-- ===== PrimeRound.lean =====
/-!
Explicit finite queries. All three integer targets are processed in
parallel. A round's only global operation outside its oracle calls is
to sum an array of integer counts over the rows. All query symbols are
computed from one input symbol and the common three-modulus state.
-/
noncomputable section UnitPrimeRound
namespace PrimeRound
open Finset CountOracle TaggedOracle PrimePool CountGreedy
variable {N C R : ℕ}

abbrev Stage := Fin 3 → ℕ
abbrev Early (R : ℕ) := Fin 3 × Fin (R+1) × Fin 3
abbrev Late (S : ℕ) := Fin 3 × Fin (S+1) × Fin (S+1) × Fin (S+1) × Fin 10 × Fin 3

def early (C M : ℕ) (a : Stage) (q : Early R) (x : ℕ) : ℕ :=
  CubicTags.encode C (a q.1 * q.2.1.val) (q.1.val*M) q.2.2.val 0 x 0

def late (C M : ℕ) (a : Stage) (q : Late R) (x : ℕ) : ℕ :=
  let (w,p,u,v,h,c) := q
  CubicTags.encode C (a w) (w.val*M) c.val h.val x (code u.val v.val (x%p.val))

theorem valid (hc : 0 < C) (M : ℕ) (a : Stage) (x : ℕ) :
    (∀ q : Early R, early C M a q x < C) ∧ (∀ q : Late R, late C M a q x < C) := by
  exact ⟨fun _ => Nat.mod_lt _ hc,fun _ => Nat.mod_lt _ hc⟩

def earlyScore (y : Early R → Fin N → ℕ) (w : Fin 3) (p : ℕ) :=
  if hp : p ≤ R then ∑ i, ∑ c, y (w,⟨p,Nat.lt_succ_of_le hp⟩,c) i else 0

def update (a : Stage) (y : Early R → Fin N → ℕ) : Stage :=
  fun w => a w * pick (pool R) (earlyScore y w)

def batch {I : Type} (O : Oracle N) (x : Fin N → ℕ) (q : I → ℕ → ℕ) : I → Fin N → ℕ :=
  fun u => O (fun j => q u (x j))

def loop (O : Oracle N) (C M R : ℕ) (x : Fin N → ℕ) : ℕ → Stage
  | 0 => fun _ => 1
  | d+1 =>
    let a := loop O C M R x d
    update a (batch O x (early (R:=R) C M a))

theorem index {p : ℕ} (hp : p ∈ pool R) : p ≤ R :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)

theorem loop_eq (O : Oracle N) (C M R : ℕ) (x : Fin N → ℕ) (s : ℕ) (w : Fin 3) :
    loop O C M R x s w = CountGreedy.run O C (pool R) x (w.val*M) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let a := loop O C M R x s
    have he : pick (pool R) (earlyScore (batch O x (early (R:=R) C M a)) w) =
        pick (pool R) (score O C (a w) (w.val*M) x) := by
      apply pick_congr
      intro p hp
      rw [earlyScore,dif_pos (index hp)]
      rfl
    rw [loop,CountGreedy.run,advance]
    change a w * pick (pool R) (earlyScore (batch O x (early (R:=R) C M a)) w) = _
    rw [he,← ih]

def localEntry (M x : ℕ) (y : Late R → ℕ) (w : Fin 3) (p : ℕ) (z : ℕ × ℕ) :=
  let h := code z.1 z.2 (x%p) + target z.1 z.2
  if (x+z.1+z.2)%p = (w.val*M)%p then
    if hp : p ≤ R then
      if hu : z.1 ≤ R then
        if hv : z.2 ≤ R then
          if hh : h < 10 then ∑ c, y (w,⟨p,Nat.lt_succ_of_le hp⟩,⟨z.1,Nat.lt_succ_of_le hu⟩,⟨z.2,Nat.lt_succ_of_le hv⟩,⟨h,hh⟩,c)
          else 0
        else 0
      else 0
    else 0
  else 0

def localCount (M x : ℕ) (y : Late R → ℕ) (w : Fin 3) (p : ℕ) :=
  ∑ z ∈ pairs p, localEntry M x y w p z

def localMin (M x : ℕ) (y : Late R → ℕ) (w : Fin 3) :=
  let f := localCount M x y w
  f (pick (pool R) f)

def readout (M x : ℕ) (y : Late R → ℕ) := ∑ w, localMin M x y w

theorem local_eq (O : Oracle N) (C M : ℕ) (a : Stage) (x : Fin N → ℕ) (i : Fin N)
    (w : Fin 3) (p : ℕ) (hp : p ∈ pool R) :
    localCount M (x i) (fun z => batch O x (late (R:=R) C M a) z i) w p =
    refineCount O C (a w) (w.val*M) p x i := by
  apply sum_congr rfl
  intro z hz
  have h₀ := index hp
  have hu := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
  have hv := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
  have hh : code z.1 z.2 (x i%p) + target z.1 z.2 < 10 := by
    have := code_bound z.1 z.2 (x i%p); unfold target; split <;> omega
  simp only [localEntry,h₀,hu.le.trans h₀,hv.le.trans h₀,hh,↓reduceDIte,entry]
  rfl

theorem minimum_eq (O : Oracle N) (C M : ℕ) (a : Stage) (x : Fin N → ℕ) (i : Fin N)
    (w : Fin 3) (hQ : (pool R).Nonempty) :
    localMin M (x i) (fun z => batch O x (late (R:=R) C M a) z i) w =
    PrimeBridge.finish O C (a w) (pool R) x (w.val*M) i := by
  let f := localCount M (x i) (fun z => batch O x (late (R:=R) C M a) z i) w
  let g := fun p => refineCount O C (a w) (w.val*M) p x i
  have he : ∀ p ∈ pool R, f p = g p := local_eq O C M a x i w
  change f (pick (pool R) f) = g (pick (pool R) g)
  rw [pick_congr he,he _ (best hQ g).1]

def algorithm (O : Oracle N) (C M R S s : ℕ) : Oracle N :=
  fun x =>
    let a := loop O C M R x s
    let y := batch O x (late (R:=S) C M a)
    fun i => readout M (x i) (fun z => y z i)

theorem algorithm_eq (O : Oracle N) (C M R S s : ℕ) (hQ : (pool S).Nonempty) :
    algorithm O C M R S s = PrimeBridge.transfer O C M (pool R) (pool S) s := by
  funext x i
  unfold algorithm readout PrimeBridge.transfer
  apply sum_congr rfl
  intro w _
  rw [minimum_eq _ _ _ _ _ _ _ hQ,loop_eq]
  rfl

theorem count (R S s : ℕ) :
    s * Fintype.card (Early R) + Fintype.card (Late S) = s * (9*(R+1)) + 90*(S+1)^3 := by
  simp only [Early,Late,Fintype.card_prod,Fintype.card_fin]
  ring

end PrimeRound

end UnitPrimeRound

-- ===== Deterministic.lean =====
/-!
Deterministic exact transfer for any fixed rule. The input and output
have N rows, and all query symbols are in the same cubic alphabet.
The late table has one column for each possible pair of residues, label
sum and carry, including unused coordinates. The oracle is not assumed
to accept weights, colors, multiple lists or a variable modulus.
-/
noncomputable section UnitDeterministic
namespace Deterministic
open CountOracle PrimeRound PrimeBudget PrimeGrowth Filter

def reduce {N : ℕ} (M : ℕ) (O : Oracle N) : Oracle N :=
  let a := scale N
  algorithm O (N^3) M (R a) (Q a) (steps a)

def queries (N : ℕ) :=
  let a := scale N
  steps a * Fintype.card (Early (R a)) + Fintype.card (Late (Q a))

theorem correct {N M : ℕ} (hn : 2^27 ≤ N) (hm : M ≤ N^4)
    (r : Rule N) (O : Oracle N) (ho : implements r (N^3) O) :
    implements r M (reduce M O) := by
  have h : 2 ≤ Q (scale N) := by
    have h₁ := (sandwich hn).1
    have h₂ : 1 ≤ 64*(scale N)^2 := by nlinarith
    exact (show 2^1 ≤ _ from Nat.pow_le_pow_right (by decide) h₂)
  have hq : (PrimePool.pool (Q (scale N))).Nonempty :=
    ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩⟩
  unfold reduce
  rw [algorithm_eq _ _ _ _ _ _ hq]
  exact PrimeBridge.reduction hn hm ho

theorem quartic {N : ℕ} (hn : 2^27 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^3) O) :
    implements (policy d) (N^4) (reduce (N^4) O) :=
  correct hn le_rfl _ _ ho

theorem count (N : ℕ) : queries N = PrimeCalls.calls (scale N) :=
  PrimeRound.count _ _ _

theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ := by
  simpa only [count] using PrimeCalls.subpower δ hδ

theorem transfer (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ ∧
      (∀ M : ℕ, ∀ a : Stage, ∀ x : ℕ,
        (∀ q : Early (R (scale N)), early (N^3) M a q x < N^3) ∧
        (∀ q : Late (Q (scale N)), late (N^3) M a q x < N^3)) ∧
      ∀ M ≤ N^4, ∀ (r : Rule N) (O : Oracle N), implements r (N^3) O → implements r M (reduce M O) := by
  filter_upwards [subpower δ hδ,eventually_ge_atTop (2^27)] with N hs hn
  have hN : 0 < N := by omega
  exact ⟨hs,fun M a x => ⟨(valid (R:=R _) (by exact pow_pos hN 3) M a x).1,
    (valid (R:=Q _) (by exact pow_pos hN 3) M a x).2⟩,fun _ hm => correct hn hm⟩

end Deterministic

end UnitDeterministic

-- ===== ActiveRows.lean =====
/-!
A row can opt out of the next modulus selection without leaving the
input. Rows no longer needing an answer are still available as witnesses.
-/
noncomputable section UnitActiveRows
namespace ActiveRows
open Finset CountOracle TaggedOracle PrimeLoss CountGreedy
open scoped Classical
variable {N C L R : ℕ} {r : Rule N} {O : Oracle N} {P : Finset ℕ}

def active (S : Finset (Fin N)) (r : Rule N) : Rule N := fun i j k => i ∈ S ∧ r i j k
def mask (S : Finset (Fin N)) (O : Oracle N) : Oracle N :=
  fun x i => if i ∈ S then O x i else 0

theorem masked (ho : implements r C O) (S : Finset (Fin N)) :
    implements (active S r) C (mask S O) := by
  intro x hx
  funext i
  unfold mask
  rw [ho x hx]
  by_cases hi : i ∈ S
  · simp only [if_true,spec,qty,active,hi,true_and]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    by_cases h : r i j k ∧ CountOracle.add x i j k % C = 0
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
  · simp [hi,spec,qty,active]

theorem initial (S : Finset (Fin N)) (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :
    bad (active S r) x t 1 ≤ #S*N^2 := by
  have he : ∑ i : Fin N, (if i ∈ S then N^2 else 0) = #S*N^2 := by
    rw [← sum_filter]
    simp
  rw [← he]
  apply sum_le_sum; intro i _
  by_cases hi : i ∈ S
  · rw [if_pos hi,show N^2 = ∑ _ : Fin N, ∑ _ : Fin N, (1:ℕ) by simp [sq]]
    apply sum_le_sum; intro j _
    apply sum_le_sum; intro k _
    split <;> decide
  · simp [hi,qty,active]

def modulus (S : Finset (Fin N)) (O : Oracle N) (C : ℕ) (P : Finset ℕ)
    (x : Fin N → ℕ) (t s : ℕ) := CountGreedy.run (mask S O) C P x t s

theorem bound (S : Finset (Fin N)) (ho : implements r C O) (hP : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (s : ℕ) (hc : 90*R^s ≤ C) :
    let a := CountGreedy.run (mask S O) C P x t s
    0 < a ∧ a ≤ R^s ∧ #P^s * bad (active S r) x t a ≤ #S*N^2 * L^s := by
  induction s with
  | zero => simpa only [CountGreedy.run,pow_zero,one_mul,mul_one,le_refl,true_and] using
      And.intro (by decide : 0 < 1) (initial S r x t)
  | succ s ih =>
    have hc' := (Nat.mul_le_mul_left 90 (Nat.pow_le_pow_right hR (Nat.le_succ s))).trans hc
    let a := CountGreedy.run (mask S O) C P x t s
    obtain ⟨ha,ha',hi⟩ := ih hc'
    rw [pow_succ] at hc
    have hba := (Nat.mul_le_mul_left 90 (Nat.mul_le_mul_right R ha')).trans hc
    obtain ⟨hz,hz',hh⟩ := step (masked ho S) hP hp hr ha hba x hx t ht
    refine ⟨hz,hz'.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ha'),?_⟩
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans (by
      rw [← mul_assoc,pow_succ L s,← mul_assoc]; exact Nat.mul_le_mul_right _ hi)

end ActiveRows

end UnitActiveRows

-- ===== PrimeCertify.lean =====
section UnitPrimeCertify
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

end UnitPrimeCertify

-- ===== PrimeTrial.lean =====
/-!
A reported value is certified by comparing the selected count with
each of its refinements. A row with no certificate costs at least one
false triple for every prime in the final pool.
-/
noncomputable section UnitPrimeTrial
namespace PrimeTrial
open Finset CountOracle TaggedOracle PrimeLoss CountGreedy ActiveRows
open scoped Classical
variable {N C L b t : ℕ} {r : Rule N} {O : Oracle N} {Q : Finset ℕ}

def decideRow (Q : Finset ℕ) (y : ℕ → ℕ) : Option ℕ :=
  let p := pick Q y
  if ∀ q ∈ Q, y (p*q) = y p then some (y p) else none

def report (Q : Finset ℕ) (O : Oracle N) (C b t : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  decideRow Q (fun p => refineCount O C b t p x i)

def unresolved (S : Finset (Fin N)) (e : Fin N → Option ℕ) :=
  S.filter (fun i => e i = none)

theorem outcome (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) (i : Fin N) :
    let e := report Q O C b t x i
    e = some (exactAt r x t i) ∨
      (e = none ∧ ∀ p ∈ Q, exactAt r x t i < both r x t b p i) := by
  let f := fun p => refineCount O C b t p x i
  let p := pick Q f
  have hm := best (card_pos.mp (by omega : 0 < #Q)) f
  have hp : 0 < p := (hq p hm.1).pos
  have he (a : ℕ) (ha : 0 < a) : f a = both r x t b a i :=
    congrFun (refine_eq ho hb hc t a ha x) i
  have hh : (∀ q ∈ Q, f (p*q) = f p) ↔ f p = exactAt r x t i := by
    rw [he p hp,← PrimeCertify.iff_exact hq hQ r x hx t b p ht i]
    exact forall_congr' fun q => forall_congr' fun h => by rw [he _ (Nat.mul_pos hp (hq q h).pos)]
  have hlo : exactAt r x t i ≤ f p := (exact_le _ _ _ _ _ i).trans_eq (he _ hp).symm
  let e : Option ℕ := if ∀ q ∈ Q, f (p*q) = f p then some (f p) else none
  change e = some _ ∨ e = none ∧ _
  by_cases h : f p = exactAt r x t i
  · exact Or.inl ((if_pos (hh.mpr h)).trans (congrArg some h))
  · refine Or.inr ⟨if_neg (mt hh.mp h),?_⟩
    intro q hq'
    exact ((lt_of_le_of_ne hlo (Ne.symm h)).trans_le (hm.2 q hq')).trans_eq (he q (hq q hq').pos)

theorem active_qty {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) (r f : Rule N) :
    qty (active S r) f i = qty r f i := by
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  have h : active S r i j k ∧ f i j k ↔ r i j k ∧ f i j k := by simp [active,hi]
  exact if_congr h rfl rfl

theorem charge (S T : Finset (Fin N)) (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ)
    (h : ∀ i ∈ T, i ∈ S ∧ exactAt r x t i < both r x t b p i) :
    #T ≤ extra (active S r) x t b p := by
  have hh (i : Fin N) :
      exactAt (active S r) x t i + (if i ∈ T then 1 else 0) ≤ both (active S r) x t b p i := by
    by_cases hi : i ∈ T
    · obtain ⟨hm,ht⟩ := h i hi
      rw [if_pos hi,exactAt,active_qty hm,both,active_qty hm]
      exact ht
    · rw [if_neg hi,add_zero]
      exact exact_le _ _ _ _ _ _
  have hc := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_add_distrib,total_both] at hc
  have ht := Nat.le_of_add_le_add_left hc
  simpa using ht

theorem residual (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) (S : Finset (Fin N)) :
    #(unresolved S (report Q O C b t x)) * #Q ≤ bad (active S r) x t b * L := by
  let T := unresolved S (report Q O C b t x)
  have he (p) (hp : p ∈ Q) : #T ≤ extra (active S r) x t b p := by
    apply charge
    intro i hi
    obtain ⟨hs,hf⟩ := mem_filter.mp hi
    refine ⟨hs,?_⟩
    rcases outcome ho hb hc hq hQ x hx ht i with h|h
    · exact (by rw [hf] at h; contradiction)
    · exact h.2 _ hp
  have hr := (sum_le_sum he).trans (shrink (active S r) x t b Q hq hx ht)
  rw [mul_comm]
  simpa only [sum_const,smul_eq_mul] using hr

end PrimeTrial

end UnitPrimeTrial

-- ===== QuadraticBudget.lean =====
section UnitQuadraticBudget
namespace QuadraticBudget

open PrimeBudget PrimePool Finset

def digits (a : ℕ) := 2 * a
def retries (a : ℕ) := 2 * (a + 1) ^ 2

variable {N a : ℕ}

theorem room (ha : 4 ≤ a) (hn : 2 ^ (a ^ 3) ≤ N) :
    90 * R a ^ digits a ≤ N ^ 2 := by
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel ha2
  have hexp : 7 + (a ^ 2 - 1) * (2 * a) ≤ 2 * a ^ 3 := by nlinarith
  calc
    90 * R a ^ digits a
      = 90 * (2 ^ (a ^ 2 - 1)) ^ (2 * a) := rfl
    _ ≤ 2 ^ 7 * (2 ^ (a ^ 2 - 1)) ^ (2 * a) :=
      Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (7 + (a ^ 2 - 1) * (2 * a)) := by
      rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (2 * a ^ 3) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ (a ^ 3)) ^ 2 := by rw [← pow_mul]; ring_nf
    _ ≤ N ^ 2 := Nat.pow_le_pow_left hn 2

theorem enough (ha : 4 ≤ a) (hl : 2 ^ (a ^ 3) ≤ N) (hh : N < 2 ^ ((a + 1) ^ 3)) :
    2 ^ a * N ^ 2 * bits a ^ (digits a + 1) < #(pool (Q a)) * #(pool (R a)) ^ digits a := by
  have hpool_le : #(pool (R a)) ≤ R a := by
    have hsub : pool (R a) ⊆ Icc 1 (R a) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hr, hprime⟩
      exact mem_Icc.mpr ⟨hprime.one_lt.le, Nat.lt_succ_iff.mp (mem_range.mp hr)⟩
    calc
      #(pool (R a)) ≤ #(Icc 1 (R a)) := card_le_card hsub
      _ = R a := by simp
  have hpow_le : 2 ^ a * #(pool (R a)) ^ a ≤ N := by
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hsub : a ^ 2 - 1 + 1 = a ^ 2 := Nat.sub_add_cancel ha2
    have hexp : a + (a ^ 2 - 1) * a = a ^ 3 := by nlinarith
    calc
      2 ^ a * #(pool (R a)) ^ a
        ≤ 2 ^ a * R a ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpool_le a)
      _ = 2 ^ a * (2 ^ (a ^ 2 - 1)) ^ a := rfl
      _ = 2 ^ (a + (a ^ 2 - 1) * a) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (a ^ 3) := by rw [hexp]
      _ ≤ N := hl
  have hsteps : steps a = digits a + a := by
    dsimp [steps, digits]
    ring
  have hbits_le : bits a ^ (digits a + 1) ≤ bits a ^ (steps a + 1) := by
    apply Nat.pow_le_pow_right
    · dsimp [bits]; omega
    · omega
  have hfin : N ^ 3 * bits a ^ (steps a + 1) < #(pool (Q a)) * #(pool (R a)) ^ steps a :=
    PrimeBudget.final (by omega : 3 ≤ a) hh
  have hmul :
      (2 ^ a * N ^ 2 * bits a ^ (digits a + 1)) * #(pool (R a)) ^ a <
        (#(pool (Q a)) * #(pool (R a)) ^ digits a) * #(pool (R a)) ^ a := by
    calc
      (2 ^ a * N ^ 2 * bits a ^ (digits a + 1)) * #(pool (R a)) ^ a
        = (2 ^ a * #(pool (R a)) ^ a) * N ^ 2 * bits a ^ (digits a + 1) := by ring
      _ ≤ N * N ^ 2 * bits a ^ (digits a + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le)
      _ = N ^ 3 * bits a ^ (digits a + 1) := by ring
      _ ≤ N ^ 3 * bits a ^ (steps a + 1) := Nat.mul_le_mul_left _ hbits_le
      _ < #(pool (Q a)) * #(pool (R a)) ^ steps a := hfin
      _ = #(pool (Q a)) * (#(pool (R a)) ^ digits a * #(pool (R a)) ^ a) := by
        rw [hsteps, pow_add]
      _ = (#(pool (Q a)) * #(pool (R a)) ^ digits a) * #(pool (R a)) ^ a := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem gone (ha : 4 ≤ a) (hh : N < 2 ^ ((a + 1) ^ 3)) :
    N < (2 ^ a) ^ retries a := by
  have hexp : (a + 1) ^ 3 ≤ a * retries a := by
    dsimp [retries]
    nlinarith
  calc
    N < 2 ^ ((a + 1) ^ 3) := hh
    _ ≤ 2 ^ (a * retries a) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ a) ^ retries a := pow_mul 2 a (retries a)

theorem depth (ha : 4 ≤ a) (hl : 2 ^ (a ^ 3) ≤ N) :
    retries a * (digits a + 1) ≤ 8 * Nat.log 2 N := by
  have hlog : a ^ 3 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hl
  have h1 : 4 * a ≤ a ^ 2 := by nlinarith
  have h2 : 4 * a ^ 2 ≤ a ^ 3 := by nlinarith
  have hpoly : retries a * (digits a + 1) ≤ 8 * a ^ 3 := by
    dsimp [retries, digits]
    nlinarith
  exact le_trans hpoly (Nat.mul_le_mul_left 8 hlog)

end QuadraticBudget

end UnitQuadraticBudget

-- ===== Retry.lean =====
/-!
The active-set invariant is exact and deterministic. The number of
false candidates need only be small compared with the number of active
rows. A failed row is charged to false candidates in every final test.
-/
noncomputable section UnitRetry
namespace Retry
open Finset CountOracle TaggedOracle PrimeLoss ActiveRows PrimeTrial
open scoped Classical
variable {N C L R s U t : ℕ} {r : Rule N} {O : Oracle N} {P Q : Finset ℕ}

structure Ready (C N L R s U : ℕ) (P Q : Finset ℕ) : Prop where
  nonempty : P.Nonempty
  primes : ∀ p ∈ P, Nat.Prime p
  tests : ∀ p ∈ Q, Nat.Prime p
  enough : L < #Q
  max : ∀ p ∈ P, p ≤ R
  pos : 0 < R
  factor : 0 < U
  space : 90*R^s ≤ C
  decay : U*N^2*L^(s+1) ≤ #Q * #P^s

def trial (O : Oracle N) (C : ℕ) (P Q : Finset ℕ) (s : ℕ) (x : Fin N → ℕ)
    (t : ℕ) (S : Finset (Fin N)) :=
  report Q O C (modulus S O C P x t s) t x

theorem scalar {a b d : ℕ} (h : Ready C N L R s U P Q)
    (hb : #P^s * b ≤ a * N^2 * L^s) (hd : d * #Q ≤ b * L) :
    d * U ≤ a := by
  have hpos : 0 < #Q * #P^s :=
    Nat.mul_pos (by have := h.enough; omega) (Nat.pow_pos (card_pos.mpr h.nonempty))
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    d * U * (#Q * #P^s) = U * ((d * #Q)*#P^s) := by ring
    _ ≤ U * ((b * L)*#P^s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
    _ = U * ((#P^s*b)*L) := by ring
    _ ≤ U * ((a * N^2 * L^s)*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = a * (U*N^2*L^(s+1)) := by ring
    _ ≤ a * (#Q * #P^s) := Nat.mul_le_mul_left a h.decay

theorem progress (h : Ready C N L R s U P Q) (ho : implements r C O)
    (x : Fin N → ℕ) (hx : ∀ i j k, CountOracle.add x i j k < 2^L)
    (ht : t < 2^L) (S : Finset (Fin N)) :
    let e := trial O C P Q s x t S
    #(unresolved S e) * U ≤ #S ∧ ∀ i, e i = some (exactAt r x t i) ∨ e i = none := by
  obtain ⟨ha,hb,hc⟩ := ActiveRows.bound S ho h.nonempty h.primes h.max h.pos x hx t ht s h.space
  have hroom := (Nat.mul_le_mul_left 90 hb).trans h.space
  refine ⟨scalar h hc (residual ho ha hroom h.tests h.enough x hx ht S),?_⟩
  intro i
  exact (outcome ho ha hroom h.tests h.enough x hx ht i).imp_right And.left

def run (O : Oracle N) (C : ℕ) (P Q : Finset ℕ) (s : ℕ) (x : Fin N → ℕ)
    (t : ℕ) : ℕ → Finset (Fin N) → Fin N → ℕ
  | 0, _ => fun _ => 0
  | k+1, S =>
    let e := trial O C P Q s x t S
    let old := run O C P Q s x t k (unresolved S e)
    fun i => (e i).getD (old i)

theorem solve (h : Ready C N L R s U P Q) (ho : implements r C O)
    (x : Fin N → ℕ) (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L)
    (k : ℕ) (S : Finset (Fin N)) (hk : #S < U^k) :
    ∀ i ∈ S, run O C P Q s x t k S i = exactAt r x t i := by
  induction k generalizing S with
  | zero =>
    intro i hi
    have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
    rw [pow_zero] at hk; omega
  | succ k ih =>
    let e := trial O C P Q s x t S
    obtain ⟨hs,he⟩ := progress h ho x hx ht S
    rw [pow_succ] at hk
    have hm : #(unresolved S e) < U^k := Nat.lt_of_mul_lt_mul_right (hs.trans_lt hk)
    intro i hi
    rw [run]
    dsimp only
    rcases he i with h'|h'
    · rw [h']; rfl
    · rw [h']
      exact ih _ hm i (mem_filter.mpr ⟨hi,h'⟩)

def transfer (O : Oracle N) (C M : ℕ) (P Q : Finset ℕ) (s k : ℕ) : Oracle N :=
  fun x i => ∑ w : Fin 3, run O C P Q s x (w.val*M) k univ i

theorem correct {M k : ℕ} (h : Ready C N L R s U P Q) (ho : implements r C O)
    (hm : 3*M < 2^L) (hk : N < U^k) : implements r M (transfer O C M P Q s k) := by
  intro x hx
  have ha (i j k) : CountOracle.add x i j k < 2^L := by
    have := hx i; have := hx j; have := hx k
    unfold CountOracle.add; omega
  funext i
  rw [transfer,← wraps r x hx i]
  apply sum_congr rfl
  intro w _
  have hw := Nat.mul_le_mul_right M w.isLt.le
  exact solve h ho x ha (hw.trans_lt hm) k univ (by simpa using hk) i (mem_univ _)

end Retry

end UnitRetry

-- ===== Quadratic.lean =====
/-!
For N ≥ 2^64 the explicit conservative schedule fits the quadratic
alphabet. Only a counting oracle is assumed. The number of adaptive
batches is logarithmic. Query indices are made explicit in RetryWire.
-/
noncomputable section UnitQuadratic
namespace Quadratic
open Finset PrimeBudget QuadraticBudget PrimeGrowth PrimePool CountOracle
variable {N M a : ℕ}

theorem high (hn : 2^64 ≤ N) : 4 ≤ scale N := by
  obtain ⟨_,_,h₂⟩ := sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)
  by_contra! h
  have h₃ : (scale N+1)^3 ≤ 64 := Nat.pow_le_pow_left (show scale N+1 ≤ 4 by omega) 3
  exact (not_lt_of_ge hn) (h₂.trans_le (Nat.pow_le_pow_right (by decide) h₃))

theorem ready (ha : 4 ≤ a) (hl : 2^(a^3) ≤ N) (hh : N < 2^((a+1)^3)) :
    Retry.Ready (N^2) N (bits a) (R a) (digits a) (2^a) (pool (R a)) (pool (Q a)) := by
  have hR : 2 ≤ R a := by
    have h : 1 ≤ a^2 - 1 := by
      have : 2 ≤ a^2 := by nlinarith
      omega
    exact (show 2^1 ≤ _ from Nat.pow_le_pow_right (by decide) h)
  have hP : (pool (R a)).Nonempty :=
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hq (k p : ℕ) (h : p ∈ pool k) := (mem_filter.mp h).2
  have hw := QuadraticBudget.room ha hl
  have hd := QuadraticBudget.enough ha hl hh
  refine ⟨hP,hq _,hq _,?_,fun _ h => PrimeRound.index h,by omega,by positivity,hw,hd.le⟩
  have hp : #(pool (R a)) ≤ R a := by
    have hsub : pool (R a) ⊆ Icc 1 (R a) := fun p h =>
      mem_Icc.mpr ⟨(hq _ _ h).pos, PrimeRound.index h⟩
    simpa using card_le_card hsub
  have hr : #(pool (R a))^digits a ≤ N^2 :=
    (Nat.pow_le_pow_left hp _).trans (by omega)
  have hb : bits a ≤ bits a ^ (digits a+1) :=
    Nat.le_self_pow (by omega) _
  have hu : N^2 ≤ 2^a*N^2 := Nat.le_mul_of_pos_left _ (by positivity)
  by_contra! hf
  apply not_le_of_gt hd
  rw [mul_comm #(pool (Q a))]
  exact Nat.mul_le_mul (hr.trans hu) (hf.trans hb)

theorem magnitude (h : N < 2^((a+1)^3)) (hm : M ≤ N^4) : 3*M < 2^bits a := by
  have hn := Nat.pow_lt_pow_left h (show 4 ≠ 0 by decide)
  unfold bits
  rw [pow_add,mul_comm 4 ((a+1)^3),pow_mul]
  omega

def reduce (M : ℕ) (O : Oracle N) : Oracle N :=
  let a := scale N
  Retry.transfer O (N^2) M (pool (R a)) (pool (Q a)) (digits a) (retries a)

theorem correct (hn : 2^64 ≤ N) (hm : M ≤ N^4) (r : Rule N)
    (O : Oracle N) (ho : implements r (N^2) O) : implements r M (reduce M O) := by
  obtain ⟨_,hl,hh⟩ := sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)
  exact Retry.correct (ready (high hn) hl hh) ho (magnitude hh hm) (gone (high hn) hh)

theorem cubic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^3) (reduce (N^3) O) :=
  correct hn (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)) _ O ho

theorem quartic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^4) (reduce (N^4) O) :=
  correct hn le_rfl _ O ho

end Quadratic

end UnitQuadratic

-- ===== QuadraticCalls.lean =====
section UnitQuadraticCalls
namespace QuadraticCalls

open PrimeBudget PrimeGrowth QuadraticBudget Filter

def calls (a : ℕ) := retries a * (digits a * (9 * (R a + 1)) + 90 * (Q a ^ 2 + 1) ^ 3)

theorem bound {a : ℕ} (ha : 4 ≤ a) : calls a ≤ 2 ^ (420 * a ^ 2) := by
  have ha1_pow : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have ha_pow : a ≤ 2 ^ a := le_of_lt Nat.lt_two_pow_self
  have hret : retries a ≤ 2 ^ (2 * a + 1) := by
    calc
      retries a = 2 * (a + 1) ^ 2 := rfl
      _ ≤ 2 * (2 ^ a) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha1_pow 2)
      _ = 2 ^ (2 * a + 1) := by
        rw [← pow_mul]
        have h : 2 * 2 ^ (a * 2) = 2 ^ (a * 2 + 1) := by ring
        rw [h]
        congr 1
        ring
  have hdig : digits a ≤ 2 ^ (a + 1) := by
    calc
      digits a = 2 * a := rfl
      _ ≤ 2 * 2 ^ a := Nat.mul_le_mul_left 2 ha_pow
      _ = 2 ^ (a + 1) := by ring
  have hR1 : R a + 1 ≤ 2 ^ (a ^ 2 + 1) := by
    have hRpos : 1 ≤ R a := Nat.one_le_pow _ _ (by decide)
    have hRle : R a ≤ 2 ^ (a ^ 2) := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    calc
      R a + 1 ≤ 2 * R a := by omega
      _ ≤ 2 * 2 ^ (a ^ 2) := Nat.mul_le_mul_left 2 hRle
      _ = 2 ^ (a ^ 2 + 1) := by ring
  have hterm1 : digits a * (9 * (R a + 1)) ≤ 2 ^ (395 * a ^ 2) := by
    have hexp1 : a + 1 + 4 + (a ^ 2 + 1) ≤ 395 * a ^ 2 := by nlinarith
    calc
      digits a * (9 * (R a + 1))
          ≤ 2 ^ (a + 1) * (2 ^ 4 * 2 ^ (a ^ 2 + 1)) :=
            Nat.mul_le_mul hdig (Nat.mul_le_mul (by decide) hR1)
      _ = 2 ^ (a + 1 + 4 + (a ^ 2 + 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
      _ ≤ 2 ^ (395 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp1
  have hQ2 : Q a ^ 2 + 1 ≤ 2 ^ (128 * a ^ 2 + 1) := by
    have hQpos : 1 ≤ Q a ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
    calc
      Q a ^ 2 + 1 ≤ 2 * Q a ^ 2 := by omega
      _ = 2 * (2 ^ (64 * a ^ 2)) ^ 2 := rfl
      _ = 2 ^ (128 * a ^ 2 + 1) := by
        rw [← pow_mul]
        have h : 2 * 2 ^ (64 * a ^ 2 * 2) = 2 ^ (64 * a ^ 2 * 2 + 1) := by ring
        rw [h]
        congr 1
        ring
  have hterm2 : 90 * (Q a ^ 2 + 1) ^ 3 ≤ 2 ^ (395 * a ^ 2) := by
    have hexp2 : 7 + (128 * a ^ 2 + 1) * 3 ≤ 395 * a ^ 2 := by nlinarith
    calc
      90 * (Q a ^ 2 + 1) ^ 3
          ≤ 2 ^ 7 * (2 ^ (128 * a ^ 2 + 1)) ^ 3 :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hQ2 3)
      _ = 2 ^ (7 + (128 * a ^ 2 + 1) * 3) := by
            rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (395 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp2
  have hexp3 : 2 * a + 1 + (395 * a ^ 2 + 1) ≤ 420 * a ^ 2 := by nlinarith
  calc
    calls a = retries a * (digits a * (9 * (R a + 1)) + 90 * (Q a ^ 2 + 1) ^ 3) := rfl
    _ ≤ 2 ^ (2 * a + 1) * (2 ^ (395 * a ^ 2) + 2 ^ (395 * a ^ 2)) :=
          Nat.mul_le_mul hret (Nat.add_le_add hterm1 hterm2)
    _ = 2 ^ (2 * a + 1) * 2 ^ (395 * a ^ 2 + 1) := by ring
    _ = 2 ^ (2 * a + 1 + (395 * a ^ 2 + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (420 * a ^ 2) := Nat.pow_le_pow_right (by decide) hexp3

theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (calls (scale N) : ℝ) < (N : ℝ) ^ δ := by
  filter_upwards [eventually_ge_atTop (2 ^ 64), PrimeGrowth.subpower (δ / 2) (half_pos hd)] with
    N hN hsub
  have h4 : 4 ≤ scale N := Quadratic.high hN
  have hbdR : (calls (scale N) : ℝ) ≤ (2 : ℝ) ^ (420 * scale N ^ 2) := by
    exact_mod_cast bound h4
  have hpow : (2 : ℝ) ^ (420 * scale N ^ 2) = ((2 : ℝ) ^ (210 * scale N ^ 2)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  have hsq : ((2 : ℝ) ^ (210 * scale N ^ 2)) ^ 2 < ((N : ℝ) ^ (δ / 2)) ^ 2 :=
    pow_lt_pow_left₀ hsub (by positivity) (by decide)
  have hrhs : ((N : ℝ) ^ (δ / 2)) ^ 2 = (N : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    push_cast
    ring
  calc
    (calls (scale N) : ℝ) ≤ (2 : ℝ) ^ (420 * scale N ^ 2) := hbdR
    _ = ((2 : ℝ) ^ (210 * scale N ^ 2)) ^ 2 := hpow
    _ < ((N : ℝ) ^ (δ / 2)) ^ 2 := hsq
    _ = (N : ℝ) ^ δ := hrhs

end QuadraticCalls

end UnitQuadraticCalls

-- ===== RetryWire.lean =====
/-!
Each attempt runs three searches in parallel, one for each integer
target. Only the contributions to the global scores are masked.
Every oracle query always sees all N rows.
-/
noncomputable section UnitRetryWire
namespace RetryWire
open Finset CountOracle PrimeRound PrimePool CountGreedy TaggedOracle PrimeTrial ActiveRows
variable {N R B : ℕ}

abbrev Active (n : ℕ) := Fin 3 → Finset (Fin n)

def screen (S : Active N) (y : Early R → Fin N → ℕ) (q : Early R) (i : Fin N) : ℕ :=
  if i ∈ S q.1 then y q i else 0

def greedy (O : Oracle N) (C M R : ℕ) (x : Fin N → ℕ) (S : Active N) : ℕ → Stage
  | 0 => fun _ => 1
  | s+1 =>
    let a := greedy O C M R x S s
    update a (screen S (batch O x (early (R:=R) C M a)))

theorem greedy_eq (O : Oracle N) (C M R : ℕ) (x : Fin N → ℕ) (S : Active N) (s : ℕ) (w : Fin 3) :
    greedy O C M R x S s w = modulus (S w) O C (pool R) x (w.val*M) s := by
  unfold modulus
  induction s with
  | zero => rfl
  | succ s ih =>
    let a := greedy O C M R x S s
    have he : pick (pool R) (earlyScore (screen S (batch O x (early (R:=R) C M a))) w) =
        pick (pool R) (score (mask (S w) O) C (a w) (w.val*M) x) := by
      apply pick_congr
      intro p hp
      rw [earlyScore,dif_pos (index hp)]
      rfl
    rw [greedy,CountGreedy.run,advance]
    change a w * pick (pool R) (earlyScore (screen S (batch O x (early (R:=R) C M a))) w) = _
    rw [he,← ih]

theorem local_le (O : Oracle N) (C M : ℕ) (a : Stage) (x : Fin N → ℕ) (i : Fin N)
    (w : Fin 3) (p : ℕ) (h₀ : p ≤ R) :
    localCount M (x i) (fun z => batch O x (late (R:=R) C M a) z i) w p =
    refineCount O C (a w) (w.val*M) p x i := by
  apply sum_congr rfl
  intro z hz
  have hu := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
  have hv := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
  have hh : code z.1 z.2 (x i%p) + target z.1 z.2 < 10 := by
    have := code_bound z.1 z.2 (x i%p); unfold target; split <;> omega
  simp only [localEntry,h₀,hu.le.trans h₀,hv.le.trans h₀,hh,↓reduceDIte,entry]
  rfl

theorem decide_congr (hQ : (pool B).Nonempty) {f g : ℕ → ℕ}
    (he : ∀ p ≤ B^2, f p = g p) :
    decideRow (pool B) f = decideRow (pool B) g := by
  have h : ∀ p ∈ pool B, f p = g p :=
    fun p hp => he p ((index hp).trans (Nat.le_self_pow (by decide) _))
  have htop := (best hQ g).1
  have heq : (∀ q ∈ pool B, f (pick (pool B) g * q) = f (pick (pool B) g)) ↔
      (∀ q ∈ pool B, g (pick (pool B) g * q) = g (pick (pool B) g)) := by
    apply forall_congr'; intro p
    apply forall_congr'; intro hp
    have hidx : pick (pool B) g * p ≤ B^2 := by
      rw [sq]; exact Nat.mul_le_mul (index htop) (index hp)
    rw [he _ hidx,h _ htop]
  simp only [decideRow,pick_congr h]
  rw [if_congr heq (congrArg some (h _ htop)) rfl]

def once (O : Oracle N) (C M R B s : ℕ) (x : Fin N → ℕ) (S : Active N) :
    Fin 3 → Fin N → Option ℕ :=
  let a := greedy O C M R x S s
  let y := batch O x (late (R:=B^2) C M a)
  fun w i => decideRow (pool B) (localCount M (x i) (fun z => y z i) w)

theorem once_eq (O : Oracle N) (C M R B s : ℕ) (x : Fin N → ℕ) (S : Active N)
    (w : Fin 3) (hQ : (pool B).Nonempty) :
    once O C M R B s x S w = Retry.trial O C (pool R) (pool B) s x (w.val*M) (S w) := by
  funext i
  unfold once Retry.trial report
  apply decide_congr hQ
  intro p hp
  rw [local_le _ _ _ _ _ _ _ _ hp,greedy_eq]

def sweep (O : Oracle N) (C M R B s : ℕ) (x : Fin N → ℕ) :
    ℕ → Active N → Fin 3 → Fin N → ℕ
  | 0,_ => fun _ _ => 0
  | k+1,S =>
    let e := once O C M R B s x S
    let old := sweep O C M R B s x k (fun w => unresolved (S w) (e w))
    fun w i => (e w i).getD (old w i)

theorem sweep_eq (O : Oracle N) (C M R B s : ℕ) (x : Fin N → ℕ) (k : ℕ) (S : Active N)
    (w : Fin 3) (hQ : (pool B).Nonempty) :
    sweep O C M R B s x k S w = Retry.run O C (pool R) (pool B) s x (w.val*M) k (S w) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [sweep,Retry.run,ih,once_eq O C M R B s x _ w hQ]

def algorithm (O : Oracle N) (C M R B s k : ℕ) : Oracle N :=
  fun x i => ∑ w, sweep O C M R B s x k (fun _ => univ) w i

theorem algorithm_eq (O : Oracle N) (C M R B s k : ℕ) (hQ : (pool B).Nonempty) :
    algorithm O C M R B s k = Retry.transfer O C M (pool R) (pool B) s k := by
  funext x i
  apply sum_congr rfl
  intro w _
  exact congrFun (sweep_eq O C M R B s x k _ w hQ) i

end RetryWire

end UnitRetryWire

-- ===== QuadraticBridge.lean =====
/-!
An explicit same-length reduction with quadratic oracle alphabet.
All symbols are computed row by row. The circumscribed query boxes
include padding coordinates, so their cardinality is an upper bound
even if the unused coordinates are skipped.
-/
noncomputable section UnitQuadraticBridge
namespace QuadraticBridge
open CountOracle PrimeRound PrimeBudget PrimeGrowth QuadraticBudget Filter
variable {N M : ℕ}

def reduce (M : ℕ) (O : Oracle N) : Oracle N :=
  let a := scale N
  RetryWire.algorithm O (N^2) M (R a) (Q a) (digits a) (retries a)

def queries (N : ℕ) :=
  let a := scale N
  retries a * (digits a * Fintype.card (Early (R a)) + Fintype.card (Late (Q a^2)))

def batches (N : ℕ) :=
  let a := scale N
  retries a * (digits a + 1)

theorem correct (hn : 2^64 ≤ N) (hm : M ≤ N^4) (r : Rule N)
    (O : Oracle N) (ho : implements r (N^2) O) :
    implements r M (reduce M O) := by
  obtain ⟨_,hl,hh⟩ := sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)
  have he := (Quadratic.ready (Quadratic.high hn) hl hh).enough
  have hq : (PrimePool.pool (Q (scale N))).Nonempty :=
    Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) he)
  unfold reduce
  rw [RetryWire.algorithm_eq _ _ _ _ _ _ _ hq]
  exact Quadratic.correct hn hm _ _ ho

theorem cubic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^3) (reduce (N^3) O) :=
  correct hn (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)) _ O ho

theorem quartic (hn : 2^64 ≤ N) (d : Bool) (O : Oracle N)
    (ho : implements (policy d) (N^2) O) :
    implements (policy d) (N^4) (reduce (N^4) O) :=
  correct hn le_rfl _ O ho

theorem count (N : ℕ) : queries N = QuadraticCalls.calls (scale N) := by
  exact congrArg (fun n => retries (scale N) * n)
    (PrimeRound.count (R (scale N)) (Q (scale N)^2) (digits (scale N)))

theorem subpower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ := by
  simpa only [count] using QuadraticCalls.subpower δ hδ

theorem depth (hn : 2^64 ≤ N) : batches N ≤ 8 * Nat.log 2 N :=
  QuadraticBudget.depth (Quadratic.high hn)
    (sandwich ((show 2^27 ≤ (2:ℕ)^64 by decide).trans hn)).2.1

theorem transfer (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (queries N:ℝ) < (N:ℝ)^δ ∧ batches N ≤ 8 * Nat.log 2 N ∧
      (∀ M : ℕ, ∀ a : Stage, ∀ x : ℕ,
        (∀ q : Early (R (scale N)), early (N^2) M a q x < N^2) ∧
        (∀ q : Late (Q (scale N)^2), late (N^2) M a q x < N^2)) ∧
      ∀ M ≤ N^4, ∀ (r : Rule N) (O : Oracle N), implements r (N^2) O → implements r M (reduce M O) := by
  filter_upwards [subpower δ hδ,eventually_ge_atTop (2^64)] with N hs hn
  have hN : 0 < N := by omega
  exact ⟨hs,depth hn,fun M a x => ⟨(valid (R:=R _) (by exact pow_pos hN 2) M a x).1,
    (valid (R:=Q _^2) (by exact pow_pos hN 2) M a x).2⟩,fun _ hm => correct hn hm⟩

end QuadraticBridge

end UnitQuadraticBridge

-- ===== Verify.lean =====
section UnitVerify
#check CountOracle.implements
#check Deterministic.transfer
#check Deterministic.quartic
#print axioms CountOracle.wraps
#print axioms CubicTags.test
#print axioms CubicTags.carry
#print axioms TaggedOracle.ask_eq
#print axioms TaggedOracle.probe_eq
#print axioms TaggedOracle.pair
#print axioms TaggedOracle.refine_eq
#print axioms PrimePool.supply
#print axioms PrimePool.few
#print axioms PrimeLoss.shrink
#print axioms PrimeLoss.weak
#print axioms CountGreedy.best
#print axioms CountGreedy.total
#print axioms CountGreedy.step
#print axioms CountGreedy.bound
#print axioms PrimeBudget.room
#print axioms PrimeBudget.final
#print axioms PrimeBridge.clean_prime
#print axioms PrimeBridge.finish_eq
#print axioms PrimeBridge.solve_eq
#print axioms PrimeBridge.transfer_eq
#print axioms PrimeBridge.reduction
#print axioms PrimeGrowth.sandwich
#print axioms PrimeGrowth.subpower
#print axioms PrimeRound.valid
#print axioms PrimeRound.loop_eq
#print axioms PrimeRound.algorithm_eq
#print axioms PrimeRound.count
#print axioms PrimeCalls.bound
#print axioms PrimeCalls.subpower
#print axioms Deterministic.count
#print axioms Deterministic.correct
#print axioms Deterministic.quartic
#print axioms Deterministic.subpower
#print axioms Deterministic.transfer

#check QuadraticBridge.transfer
#check QuadraticBridge.cubic
#check QuadraticBridge.quartic
#print axioms PrimeCertify.refine_le
#print axioms PrimeCertify.iff_exact
#print axioms ActiveRows.masked
#print axioms ActiveRows.initial
#print axioms ActiveRows.bound
#print axioms PrimeTrial.outcome
#print axioms PrimeTrial.active_qty
#print axioms PrimeTrial.charge
#print axioms PrimeTrial.residual
#print axioms QuadraticBudget.room
#print axioms QuadraticBudget.enough
#print axioms QuadraticBudget.gone
#print axioms QuadraticBudget.depth
#print axioms Retry.scalar
#print axioms Retry.progress
#print axioms Retry.solve
#print axioms Retry.correct
#print axioms Quadratic.high
#print axioms Quadratic.ready
#print axioms Quadratic.magnitude
#print axioms Quadratic.correct
#print axioms Quadratic.cubic
#print axioms Quadratic.quartic
#print axioms QuadraticCalls.bound
#print axioms QuadraticCalls.subpower
#print axioms RetryWire.greedy_eq
#print axioms RetryWire.local_le
#print axioms RetryWire.decide_congr
#print axioms RetryWire.once_eq
#print axioms RetryWire.sweep_eq
#print axioms RetryWire.algorithm_eq
#print axioms QuadraticBridge.correct
#print axioms QuadraticBridge.cubic
#print axioms QuadraticBridge.quartic
#print axioms QuadraticBridge.count
#print axioms QuadraticBridge.subpower
#print axioms QuadraticBridge.depth
#print axioms QuadraticBridge.transfer

end UnitVerify
