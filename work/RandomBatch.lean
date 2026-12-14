import RandomQuadratic
import ConstantBatch

/-! Explicit, nonadaptive matrix of oracle requests. After seeing the common
seed, every row acts locally, even for combining responses. -/
noncomputable section
namespace RandomBatch
open Finset CountOracle HashedCounts DyadicTrials
variable {N M r : ℕ} [NeZero r]

abbrev Jobs (r p : ℕ) := Fin 3 × Fin r × Fin 3 × ConstantBatch.Jobs p

def hashOne (N M : ℕ) (U : Fin r → ZMod (total N M)) (w : Fin 3)
    (j : Fin r) (c : Fin 3) (x : ℕ) :=
  label (base N) (radix M) (U j) c (TargetShift.shift (total N M) (w.val*M) x)

def query (N M b : ℕ) (U : Fin r → ZMod (total N M)) (q : Jobs r 32768) (x : ℕ) :=
  ConstantBatch.query (N^2) (base N) b 32768 q.2.2.2 (hashOne N M U q.1 q.2.1 q.2.2.1 x)

def read (N M : ℕ) (U : Fin r → ZMod (total N M)) (x : ℕ) (ans : Jobs r 32768 → ℕ) :=
  ∑ w, MinTrials.best (fun j => ∑ c,
    ConstantBatch.read (base N) 32768 (hashOne N M U w j c x) (fun q => ans (w,j,c,q)))

omit [NeZero r] in
theorem valid (hn : 0 < N) (b : ℕ) (U : Fin r → ZMod (total N M)) (q : Jobs r 32768)
    (x : ℕ) : query N M b U q x < N^2 :=
  ConstantBatch.valid (by positivity) _ _ _ _ _

theorem realize (b : ℕ) (O : Oracle N) (U : Fin r → ZMod (total N M))
    (x : Fin N → ℕ) (i : Fin N) :
    read N M U (x i) (fun q => O (query N M b U q ∘ x) i) =
      RandomQuadratic.algorithm b M O U x i := by
  unfold read RandomQuadratic.algorithm solveAt MinTrials.solve
  apply sum_congr rfl
  intro w _
  apply congrArg MinTrials.best
  funext j
  unfold score trial
  apply sum_congr rfl
  intro c _
  exact ConstantBatch.realize O (N^2) (base N) b 32768
    (hashOne N M U w j c ∘ x) i

theorem card (r p : ℕ) : Fintype.card (Jobs r p) = 810*p^2*r := by
  simp only [Jobs,Fintype.card_prod,Fintype.card_fin]
  ring

end RandomBatch
