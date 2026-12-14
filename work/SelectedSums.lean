import PrimeCertify
import CertifiedTrials
import SumsetPool

/-!
The bad events are indexed by distinct integer pair sums, not by their multiplicities.
An arbitrary fixed preliminary modulus d is allowed. For d=1 this counts all pair sums.
-/
noncomputable section
namespace SelectedSums
open Finset CountOracle PrimePool CertifiedTrials
open scoped Classical
variable {N L : ℕ} {P Q : Finset ℕ}

def sums (x : Fin N → ℕ) : Finset ℕ :=
  (univ : Finset (Fin N × Fin N)).image (fun a => x a.1 + x a.2)

def eligible (x : Fin N → ℕ) (d t : ℕ) (i : Fin N) : Finset ℕ :=
  (sums x).filter fun s => (x i + s)%d = t%d ∧ x i + s ≠ t

def sparse (x : Fin N → ℕ) (d M A : ℕ) :=
  ∀ (w : Fin 3) (i : Fin N), #(eligible x d (w.val*M) i) ≤ A

def verify (Q : Finset ℕ) (v : ℕ → ℕ) :=
  if ∀ q ∈ Q, v q = v 1 then some (v 1) else none

def report (r : Rule N) (x : Fin N → ℕ) (Q : Finset ℕ) (d t p : ℕ) (i : Fin N) :=
  verify Q fun q => hits r x t (d*p*q) i

def trials (r : Rule N) (x : Fin N → ℕ) (P Q : Finset ℕ) (d M : ℕ) :
    Reports (↥P) N := fun w p => report r x Q d (w.val*M) p.val

theorem sound (r : Rule N) (x : Fin N → ℕ) (d t p : ℕ) (i : Fin N)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) :
    report r x Q d t p i = some (exactAt r x t i) ↔
      hits r x t (d*p) i = exactAt r x t i := by
  have he (a : ℕ) : both r x t 1 a i = hits r x t a i := by
    simp [both,hits,Nat.mod_one]
  have h := PrimeCertify.iff_exact hq hQ r x hx t 1 (d*p) ht i
  simp only [he] at h
  simp only [report,verify,mul_one,h]
  split <;> simp_all

theorem report_cases (r : Rule N) (x : Fin N → ℕ) (d t p : ℕ) (i : Fin N)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) :
    report r x Q d t p i = some (exactAt r x t i) ∨ report r x Q d t p i = none := by
  have he (a : ℕ) : both r x t 1 a i = hits r x t a i := by
    simp [both,hits,Nat.mod_one]
  have h := PrimeCertify.iff_exact hq hQ r x hx t 1 (d*p) ht i
  simp only [he] at h
  simp only [report,verify,mul_one,h]
  split <;> simp_all

def collisions (P : Finset ℕ) (a t : ℕ) :=
  P.filter fun p => p ∣ max a t - min a t

theorem within (r : Rule N) (x : Fin N → ℕ) (d t : ℕ) (i : Fin N)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) :
    P.filter (fun p => report r x Q d t p i = none) ⊆
    (eligible x d t i).biUnion (fun s => collisions P (x i+s) t) := by
  intro p h
  obtain ⟨hp,hfail⟩ := mem_filter.mp h
  by_contra hn
  have hc : hits r x t (d*p) i = exactAt r x t i := by
    unfold hits exactAt qty
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    have hiff : CountOracle.add x i j k % (d*p) = t % (d*p) ↔ CountOracle.add x i j k = t := by
      refine ⟨fun he => ?_,fun h => by rw [h]⟩
      by_contra hne
      apply hn
      have h₁ := congrArg (· % d) he
      have h₂ := congrArg (· % p) he
      simp only [CountOracle.add,add_assoc,Nat.mod_mod_of_dvd _ (dvd_mul_right d p)] at h₁ hne
      simp only [CountOracle.add,add_assoc,Nat.mod_mod_of_dvd _ (dvd_mul_left p d)] at h₂
      refine mem_biUnion.mpr ⟨x j + x k,mem_filter.mpr
        ⟨mem_image.mpr ⟨(j,k),mem_univ _,rfl⟩,h₁,hne⟩,mem_filter.mpr ⟨hp,?_⟩⟩
      rcases le_total (x i+(x j+x k)) t with hle|hle
      · rw [max_eq_right hle,min_eq_left hle]
        exact (Nat.modEq_iff_dvd' hle).mp h₂
      · rw [max_eq_left hle,min_eq_right hle]
        exact (Nat.modEq_iff_dvd' hle).mp h₂.symm
    by_cases z : r i j k ∧ CountOracle.add x i j k = t
    · rw [if_pos ⟨z.1,hiff.mpr z.2⟩,if_pos z]
    · rw [if_neg (fun he => z ⟨he.1,hiff.mp he.2⟩),if_neg z]
  rw [(sound r x d t p i hq hQ hx ht).mpr hc] at hfail
  contradiction

theorem few (r : Rule N) (x : Fin N → ℕ) (d t : ℕ) (i : Fin N)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q) (hQ : L < #Q)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (ht : t < 2^L) :
    #(P.filter (fun p => report r x Q d t p i = none)) ≤ #(eligible x d t i)*L := by
  refine (card_le_card (within r x d t i hq hQ hx ht)).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs',_,hne⟩ := mem_filter.mp hs
  obtain ⟨⟨j,k⟩,_,hjk⟩ := mem_image.mp hs'
  change x j+x k = s at hjk
  have hijk := hx i j k
  rw [CountOracle.add,add_assoc,hjk] at hijk
  exact PrimePool.few (by omega : 0 < max (x i+s) t - min (x i+s) t) (by omega) P hp

end SelectedSums
