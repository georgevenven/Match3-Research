import SelectedSums

/-! Certification is unconditional. Only the frequency of abstention depends
on how many different integer pair sums survive the first filter. -/
noncomputable section
namespace SumsetTrial
open Finset SelectedSums SumsetPool CertifiedTrials PrimePool CountOracle
open scoped Classical

variable {N M d A L n : ℕ}

def primary (A L : ℕ) := pool (top 1 A L)
def secondary (L : ℕ) := pool (check L)
abbrev Seed (A L : ℕ) := ↥(primary A L)

def test (r : Rule N) (M d A L : ℕ) (x : Fin N → ℕ) :=
  trials r x (primary A L) (secondary L) d M

def run (r : Rule N) (M d : ℕ) (x : Fin N → ℕ) (U : Fin n → Seed A L) :=
  CertifiedTrials.run (test r M d A L x) U

def failed (r : Rule N) (M d A L : ℕ) (x : Fin N → ℕ) (n : ℕ) :=
  MinTrials.failures (bad (test r M d A L x)) n

theorem limits (hm : 3*M < 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i < M) :
    (∀ i j k, CountOracle.add x i j k < 2^L) ∧ ∀ w : Fin 3, w.val*M < 2^L := by
  constructor
  · intro i j k
    unfold CountOracle.add
    have := hx i; have := hx j; have := hx k
    omega
  · intro w
    exact (Nat.mul_le_mul_right M w.isLt.le).trans_lt hm

theorem sound (hl : 2 ≤ L) (hm : 3*M < 2^L) (r : Rule N) (d : ℕ)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (U : Fin n → Seed A L) :
    (∀ i, run r M d x U i = some (spec r M x i) ∨ run r M d x U i = none) ∧
    (U ∉ failed r M d A L x n ↔ ∀ i, run r M d x U i = some (spec r M x i)) := by
  obtain ⟨hadd,hw⟩ := limits hm x hx
  have h := CertifiedTrials.decode (test r M d A L x) U (fun w => exactAt r x (w.val*M))
    (fun w p i => report_cases r x d (w.val*M) p.val i
      (fun q hq => (mem_filter.mp hq).2) (check_lower hl) hadd (hw w))
  simp only [wraps r x hx] at h
  exact h

theorem local_bound (hl : 2 ≤ L) (hm : 3*M < 2^L) (r : Rule N) (d A : ℕ)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (w : Fin 3) (i : Fin N) :
    #(bad (test r M d A L x) w i) ≤ #(eligible x d (w.val*M) i)*L := by
  obtain ⟨hadd,hw⟩ := limits hm x hx
  refine le_trans ?_ (SelectedSums.few r x d (w.val*M) i (P:=primary A L)
    (fun p hp => (mem_filter.mp hp).2) (fun q hq => (mem_filter.mp hq).2)
    (check_lower hl) hadd (hw w))
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro p hp
  exact mem_filter.mpr ⟨p.property,(mem_filter.mp hp).2⟩

theorem probability (hl : 2 ≤ L) (hm : 3*M < 2^L) (ha : 0 < A) (hA : A ≤ 2^L)
    (r : Rule N) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hs : sparse x d M A) (n : ℕ) :
    0 < #(primary A L) ∧
    (#(failed r M d A L x n) : ℝ) / (#(primary A L) : ℝ)^n ≤ (3*N : ℝ)/2^n := by
  have hp := pool_lower (N:=1) (by decide) ha hl Nat.one_le_two_pow hA
  have hp' : 0 < #(primary A L) := lt_of_lt_of_le (by positivity) hp
  have hloc (w : Fin 3) (i : Fin N) :
      #(bad (test r M d A L x) w i)*2 ≤ Fintype.card (Seed A L) := by
    rw [Fintype.card_coe]
    refine le_trans ?_ hp
    calc
      _ ≤ A*L*2 := Nat.mul_le_mul_right _ ((local_bound hl hm r d A x hx w i).trans
        (Nat.mul_le_mul_right _ (hs w i)))
      _ = _ := by ring
  have hh := MinTrials.few _ n hloc
  rw [Fintype.card_coe] at hh
  have hpos : 0 < (#(primary A L):ℝ) := by exact_mod_cast hp'
  refine ⟨hp',?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hh

theorem small_sumset (x : Fin N → ℕ) (d M : ℕ) (h : #(sums x) ≤ A) :
    sparse x d M A := fun _ _ => (card_filter_le _ _).trans h

end SumsetTrial
