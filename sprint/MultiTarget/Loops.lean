import SoftBlock
import IntegerGrid
/-!
Arbitrary finite schedules of normalized attention blocks, including
weight tying (a constant schedule). A full block has one simultaneous
message aggregation and one local readout.
-/
noncomputable section
namespace MultiTarget
open OAI.LinearAlgebra.SpectralBooks BatchTags
variable {A B J I H : Type} [Fintype J] [Fintype I] [Fintype H]

def blockCost (w h : ℕ) :=
  let k := w + h * (w+1)
  w^2 + 4*w*k + k^2

def history (F : ℕ → Block J I H) (X : State A B J I) : ℕ → State A B J I
  | 0 => X
  | d+1 => (F d).applyBlock (history F X d)

def evaluate (F : ℕ → Block J I H) (x : J → I → ℝ) : ℕ → J → I → ℝ
  | 0 => x
  | d+1 => (F d).forward (evaluate F x d)

theorem trajectory (F : ℕ → Block J I H) (X : State A B J I)
    (a : A) (b : B) (t u : ℝ) (D : ℕ) :
    (fun r i => (history F X D r i).run a b t u) =
      evaluate F (fun r i => (X r i).run a b t u) D := by
  induction D with
  | zero => rfl
  | succ d ih =>
    funext r i
    rw [history,evaluate,Block.output,ih]

theorem block_step {X : State A B J I} {R : ℕ} (M : Block J I H) (prior : Cost X R) :
    Cost (M.applyBlock X)
      (R + Fintype.card J * blockCost (Fintype.card I) (Fintype.card H)) := by
  have first := cost_layer prior M.raw (M.raw_ok X)
  have next := cost_layer first M.localRule (M.post_ok X)
  change Cost _ _ at next
  simp only [Packed,Fintype.card_sum,Fintype.card_prod,Fintype.card_option] at next
  convert next using 1
  · rfl
  unfold blockCost
  ring

def totalCost (D N w h : ℕ) := D * N * blockCost w h

theorem history_cost (F : ℕ → Block J I H) (X : State A B J I)
    (initial : ∀ r i a b, (X r i).xy a b = 0) (D : ℕ) :
    Cost (history F X D)
      (totalCost D (Fintype.card J) (Fintype.card I) (Fintype.card H)) := by
  induction D with
  | zero =>
    simp only [history,totalCost,zero_mul]
    exact independent X initial
  | succ d ih =>
    rw [history]
    convert block_step (F d) ih using 1
    unfold totalCost
    ring

theorem all_outputs [Fintype A] [Fintype B] {Z : Type}
    (F : ℕ → Block J I H) (X : State A B J I)
    (initial : ∀ r i a b, (X r i).xy a b = 0) (D : ℕ)
    (Y : Z → Probe A B) (read : ∀ z, LinearRead (history F X D) (Y z)) :
    tensorRank (mixedTensor Y) ≤
      totalCost D (Fintype.card J) (Fintype.card I) (Fintype.card H) :=
  rank_from_cost (history_cost F X initial D) Y read

variable {n d : ℕ} {strict : Bool}

theorem probability_test (F : ℕ → Block J I H) (X : State (Edge n) (Edge n) J I)
    (initial : ∀ r i a b, (X r i).xy a b = 0) (D : ℕ)
    (Y : Outputs n) (read : ∀ z, LinearRead (history F X D) (Y z))
    (cal : Calibrated d strict Y) :
    tensorRank (matrixTensor ℝ n n n) ≤
      totalCost D (Fintype.card J) (Fintype.card I) (Fintype.card H) := by
  rw [← calibrated_tensor cal]
  exact all_outputs F X initial D Y read

theorem integer_test {r : ℕ} (F : ℕ → Block J I H)
    (X : State (Edge n) (Edge n) J I)
    (initial : ∀ r i a b, (X r i).xy a b = 0) (D : ℕ)
    (Y : Outputs n) (read : ∀ z, LinearRead (history F X D) (Y z))
    (hn : 3 ≤ n) (hr : 0 < r) (h : IntegerLabels r d strict Y) (deg : TraceDegree r Y) :
    tensorRank (matrixTensor ℝ n n n) ≤
      totalCost D (Fintype.card J) (Fintype.card I) (Fintype.card H) :=
  grid_cost hn hr (history_cost F X initial D) read h deg

/-- One shared attention block, with the observed coordinate at each query row. -/
def looped (M : Block (Rows n d) I H)
    (X : State (Edge n) (Edge n) (Rows n d) I) (D : ℕ) (i : I) : Outputs n :=
  fun z => history (fun _ => M) X D (target d z) i

theorem looped_run (M : Block (Rows n d) I H)
    (X : State (Edge n) (Edge n) (Rows n d) I) (D : ℕ) (i : I) (z a b : Edge n) (t u : ℝ) :
    (looped M X D i z).run a b t u =
      evaluate (fun _ => M) (fun r j => (X r j).run a b t u) D (target d z) i :=
  congrFun (congrFun (trajectory (fun _ => M) X a b t u D) (target d z)) i

theorem looped_test (M : Block (Rows n d) I H)
    (X : State (Edge n) (Edge n) (Rows n d) I)
    (initial : ∀ r i a b, (X r i).xy a b = 0) (D : ℕ) (i : I)
    (cal : Calibrated d strict (looped M X D i)) :
    tensorRank (matrixTensor ℝ n n n) ≤
      totalCost D (3*n^2 + d) (Fintype.card I) (Fintype.card H) := by
  rw [← BatchTags.size]
  exact probability_test _ X initial D _ (fun z =>
    read_self (history (fun _ => M) X D) (target d z) i) cal

theorem cost_estimate (n w h : ℕ) :
    n * blockCost w h ≤ 6 * n * ((w+1)*(h+1))^2 := by
  unfold blockCost
  let k := w + h*(w+1)
  have hw : w ≤ k := Nat.le_add_right _ _
  have hk : k ≤ (w+1)*(h+1) := by unfold k; nlinarith
  calc
    _ ≤ n * (k^2 + 4*k*k + k^2) := by
      change n * (w^2+4*w*k+k^2) ≤ _
      gcongr
    _ = 6 * n * k^2 := by ring
    _ ≤ _ := by gcongr

end MultiTarget
#print axioms MultiTarget.trajectory
#print axioms MultiTarget.all_outputs
#print axioms MultiTarget.probability_test

#print axioms MultiTarget.looped_test
#print axioms MultiTarget.integer_test
