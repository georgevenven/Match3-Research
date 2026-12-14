import QuadraticCalls

/-!
Each attempt runs three searches in parallel, one for each integer
target. Only the contributions to the global scores are masked.
Every oracle query always sees all N rows.
-/
noncomputable section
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
