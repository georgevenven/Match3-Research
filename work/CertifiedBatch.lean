import CertifiedQuadratic
import RetryWire
import PrimeRound

/-!
Explicit, publicly indexed single batch of quadratic-modulus oracle queries
realizing `CertifiedTrials.run (CertifiedQuadratic.attempt N k M O x) U i`.
Each query symbol is computed pointwise from a single input symbol and public
state, and each row decodes its own `Option ℕ` output using only its own
input `x i`, public parameters, and the oracle replies at row `i`.
-/
noncomputable section
namespace CertifiedBatch
open Finset CountOracle PrimePool PrimeTrial PrimeRound RandomBudget
open CertifiedTrials CertifiedQuadratic RetryWire
open scoped Classical

variable {N k r : ℕ}

abbrev Jobs (r k : ℕ) := Fin r × Late (small k ^ 2)

def query (N k M : ℕ) (U : Fin r → ↥(pool (top N))) (q : Jobs r k) (x : ℕ) : ℕ :=
  late (N ^ 2) M (fun _ => (U q.1).val) q.2 x

def trial (k M x : ℕ) (ans : Jobs r k → ℕ) (w : Fin 3) (j : Fin r) : Option ℕ :=
  decideRow (pool (small k)) (localCount M x (fun z => ans (j, z)) w)

def read (k M x : ℕ) (ans : Jobs r k → ℕ) : Option ℕ :=
  if h : ∀ w : Fin 3, (take (trial k M x ans w)).isSome then
    some (∑ w : Fin 3, (take (trial k M x ans w)).get (h w))
  else
    none

theorem valid (hn : 0 < N) (M : ℕ) (U : Fin r → ↥(pool (top N))) (q : Jobs r k) (x : ℕ) :
    query N k M U q x < N ^ 2 :=
  (PrimeRound.valid (by positivity) M (fun _ => (U q.1).val) x).2 q.2

private theorem trial_eq (hk : 4 ≤ k) (M : ℕ) (O : Oracle N)
    (U : Fin r → ↥(pool (top N))) (x : Fin N → ℕ) (i : Fin N) (w : Fin 3) (j : Fin r) :
    trial k M (x i) (fun q => O (query N k M U q ∘ x) i) w j =
      attempt N k M O x w (U j) i := by
  have hQ : (pool (small k)).Nonempty := by
    refine ⟨2, mem_filter.mpr ⟨mem_range.mpr ?_, Nat.prime_two⟩⟩
    have hk4 : 1 ≤ k ^ 4 := Nat.one_le_pow 4 k (by omega)
    unfold small
    omega
  unfold trial attempt reports report
  apply decide_congr hQ
  intro p hp
  exact RetryWire.local_le O (N ^ 2) M (fun _ => (U j).val) x i w p hp

theorem realize (hk : 4 ≤ k) (M : ℕ) (O : Oracle N) (U : Fin r → ↥(pool (top N)))
    (x : Fin N → ℕ) (i : Fin N) :
    read k M (x i) (fun q => O (query N k M U q ∘ x) i) =
      run (attempt N k M O x) U i := by
  have hrep : ∀ w : Fin 3,
      trial k M (x i) (fun q => O (query N k M U q ∘ x) i) w =
        fun j => attempt N k M O x w (U j) i := by
    intro w
    funext j
    exact trial_eq hk M O U x i w j
  simp only [read, run, hrep]

theorem card (r k : ℕ) :
    Fintype.card (Jobs r k) = r * 90 * (small k ^ 2 + 1) ^ 3 := by
  simp only [Jobs, Late, Fintype.card_prod, Fintype.card_fin]
  ring

end CertifiedBatch
