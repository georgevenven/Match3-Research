import PrimeTrial
import QuadraticBudget

/-!
The active-set invariant is exact and deterministic. The number of
false candidates need only be small compared with the number of active
rows. A failed row is charged to false candidates in every final test.
-/
noncomputable section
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
