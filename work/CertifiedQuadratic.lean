import RandomResidual
import CertifiedTrials
import RandomBudget

/-! A fixed batch of random prime filters recovers the exact answer
or declares failure at each row. All active rows share the same
independent samples. The finite probability space is explicit. -/
noncomputable section
namespace CertifiedQuadratic
open Finset CountOracle PrimePool PrimeTrial RandomBudget CertifiedTrials
open scoped Classical
variable {N M C L k r : ℕ} {P Q : Finset ℕ} {f : Rule N} {O : Oracle N}

def reports (P Q : Finset ℕ) (C M : ℕ) (O : Oracle N) (x : Fin N → ℕ) :
    Reports (↥P) N := fun w b => report Q O C b.val (w.val*M) x

theorem one (ho : implements f C O) (hp : ∀ b ∈ P, Nat.Prime b) (hc : ∀ b ∈ P, 90*b ≤ C)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q) (hprod : 2*N^2*L^2 ≤ #P * #Q)
    (hM : 3*M < 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i < M)
    (w : Fin 3) (i : Fin N) :
    let F := reports P Q C M O x
    #(bad F w i) * 2 ≤ Fintype.card (↥P) ∧
    ∀ b : ↥P, F w b i = some (exactAt f x (w.val*M) i) ∨ F w b i = none := by
  have hT : w.val*M < 2^L :=
    (Nat.mul_le_mul_right M w.isLt.le).trans_lt hM
  have hS : ∀ i j k, CountOracle.add x i j k < 2^L := by
    intro i j k
    unfold CountOracle.add
    have := hx i; have := hx j; have := hx k
    omega
  let F := reports P Q C M O x
  constructor
  · let E := P.filter (fun b => report Q O C b (w.val*M) x i = none)
    have hcE : #(bad F w i) ≤ #E := by
      refine card_le_card_of_injOn Subtype.val ?_ ?_
      · intro b hb
        exact mem_filter.mpr ⟨b.property,(mem_filter.mp hb).2⟩
      · exact Subtype.val_injective.injOn
    have hcQ : #E * #Q ≤ N^2 * L^2 :=
      RandomResidual.bound ho hp hc hq hQ x hS hT i
    rw [Fintype.card_coe]
    apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt hQ)
    calc
      _ = 2 * (#(bad F w i) * #Q) := by ring
      _ ≤ 2 * (N^2 * L^2) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hcE).trans hcQ)
      _ ≤ _ := by rwa [← mul_assoc]
  · intro b
    rcases outcome ho (hp _ b.property).pos (hc _ b.property) hq hQ x hS hT i with e|e
    · exact Or.inl e
    · exact Or.inr e.1

def attempt (N k M : ℕ) (O : Oracle N) (x : Fin N → ℕ) :=
  reports (pool (top N)) (pool (small k)) (N^2) M O x

def failed (N k M : ℕ) (O : Oracle N) (x : Fin N → ℕ) (r : ℕ) :=
  MinTrials.failures (bad (attempt N k M O x)) r

theorem certified (hn : 16 ≤ N) (hk : 4 ≤ k) (hu : N ≤ 2^k) (hm : M ≤ N^4)
    (ho : implements f (N^2) O) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (r : ℕ) :
    let F := attempt N k M O x
    let E := failed N k M O x r
    0 < #(pool (top N)) ∧
    (#E : ℝ) / (#(pool (top N)) : ℝ)^r ≤ (3*N : ℝ)/2^r ∧
    ∀ U : Fin r → ↥(pool (top N)),
      (∀ i, run F U i = some (spec f M x i) ∨ run F U i = none) ∧
      (U ∉ E ↔ ∀ i, run F U i = some (spec f M x i)) := by
  obtain ⟨hc,hp,hQ,ht⟩ := schedule hn hk hu
  have hb : 3*M < 2^(4*k+2) := by
    have h : M ≤ (2^k)^4 := hm.trans (Nat.pow_le_pow_left hu _)
    have hpos : 0 < ((2:ℕ)^k)^4 := by positivity
    rw [pow_add, mul_comm 4 k, pow_mul]; omega
  have pr (a : ℕ) : ∀ b ∈ pool a, Nat.Prime b := fun _ h => (mem_filter.mp h).2
  have room : ∀ b ∈ pool (top N), 90*b ≤ N^2 := by
    intro b hh
    exact (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hh).1))).trans hc
  have hs := one ho (pr _) room (pr _) hQ ht hb x hx
  let F := attempt N k M O x
  refine ⟨hp,?_,?_⟩
  · have hh := MinTrials.few (bad F) r (fun w i => (hs w i).1)
    rw [Fintype.card_coe] at hh
    have hpr : 0 < (#(pool (top N)) : ℝ) := by exact_mod_cast hp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hh
  · intro U
    have h := CertifiedTrials.decode F U (fun w => exactAt f x (w.val*M))
      (fun w u i => (hs w i).2 u)
    simp only [wraps f x hx] at h
    exact h

end CertifiedQuadratic
