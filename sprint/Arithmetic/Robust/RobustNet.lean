import Budget
import EndToEnd

/-!
The rejection tensor comes from the actual position-free model with one
head and two layers. Any dyadic approximation of its table by local triangle
restrictions must pay a linear number of bits, even after arbitrary even
integer corrections and bounded squared error on the final table.
-/
noncomputable section
namespace CycleNet
open ArithmeticCycle BucketNet PosFree Arithmetic.ModSlice
open scoped Classical

variable {n l L : ℕ} {P : Primitive}

/-- Total squared residual of the rejection bit, measured in units of one tick. -/
def residual (P : Primitive) (n l L b q : ℕ) (A G : Cube (Bits n) ℤ) : ℤ :=
  ∑ e : Triple (Bits n),
    ((2 : ℤ)^b * reject P n l L ℤ e.1 e.2.1 e.2.2 - A e.1 e.2.1 e.2.2
      - 2^(b+q) * G e.1 e.2.1 e.2.2)^2

theorem residual_eq (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (b q : ℕ) (A G : Cube (Bits n) ℤ) :
    residual P n l L b q A G = energy Finset.univ b q A G := by
  unfold residual energy
  rw [Finset.univ_product_univ, Finset.univ_product_univ]
  apply Finset.sum_congr rfl
  rintro ⟨i,j,k⟩ _
  simp only [ticks, onSame, reject_iff hN hl hp hL hn]
  by_cases hij : i = j
  · subst j
    simp [mul_ite]
  · simp [hij]

theorem robust_compiler_cost {ι K : Type*} [Field K] [CharZero K]
    (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L)
    {S : Finset ι} {W : ι → Triangle (Bits n) K}
    {p r b q : ℕ} (hq : 1 ≤ q) (A G : Cube (Bits n) ℤ)
    (hs : S.card ≤ 2^r) (hv : ∀ t ∈ S, (W t).volume ≤ 2^p)
    (hA : ∀ X Y Z : Bits n, (2 : K)^b * restrictSum S W X Y Z = (A X Y Z : K))
    (hE : 2 * residual P n l L b q A G ≤ (4 : ℤ)^b * (2 : ℤ)^n) :
    3*n ≤ 3*r + 2*p + 6*b + 6 := by
  have hu : (Finset.univ : Finset (Bits n)).card = 2^n :=
    Finset.card_univ.trans (Arithmetic.Reject.card_bits n)
  refine half_bits hq A G hu hs hv (fun X _ Y _ Z _ => hA X Y Z) ?_
  rw [hu, Nat.cast_pow, Nat.cast_ofNat, ← residual_eq hN hl hp hL hn]
  exact hE

/-- The model's cost and alphabet bound hold on the same parameters
as the obstruction. Its all-row correctness is for the tagged promise. -/
theorem certified_robust {ι K : Type*} [Field K] [CharZero K]
    (hN : 10 ≤ N n l) (hl : l ≤ 2) (hp : EitherGrid P L)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) :
    (words L).card ≤ 2^(384 * L + 2) ∧
    TraceWords.Fits (words L) P (model n l L) (N n l) (M n l) ∧
    cost (model n l L) (384 * L + 2) = 12 * (384 * L + 2) ∧
    (∀ X Y Z : Bits n, ∀ (strict : Bool) (i : Fin (N n l)),
        output P (model n l L) (numericRowLabel X Y Z) i =
          if Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i then 1 else 0) ∧
    (∀ (S : Finset ι) (W : ι → Triangle (Bits n) K) (p r b q : ℕ)
       (A G : Cube (Bits n) ℤ),
       1 ≤ q → S.card ≤ 2^r → (∀ t ∈ S, (W t).volume ≤ 2^p) →
       (∀ X Y Z : Bits n, (2 : K)^b * restrictSum S W X Y Z = (A X Y Z : K)) →
       2 * residual P n l L b q A G ≤ (4 : ℤ)^b * (2 : ℤ)^n →
       3*n ≤ 3*r + 2*p + 6*b + 6) := by
  obtain ⟨_,hw,hf,hc,ho⟩ := certified hN hl hp hL hn
  refine ⟨hw,hf,hc,fun X Y Z => (ho X Y Z).2.2.1,?_⟩
  intro S W p r b q A G hq hs hv ha he
  exact robust_compiler_cost hN hl hp hL hn hq A G hs hv ha he

#print axioms CycleNet.residual_eq
#print axioms CycleNet.robust_compiler_cost
#print axioms CycleNet.certified_robust
end CycleNet
