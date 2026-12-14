import TileWords
import CountRemainder
import ResizeCost

/-!
The model at a larger length is executed at the original length,
without allocating any replicas. The replicas enter the proof only.
Three branches now use the same small-alphabet solver on shifted data.
-/
noncomputable section
namespace LengthBridge
open PosFree TileBlocks CountOracle CountRemainder ReplicateCounts ReplicateLayers
open Finset TraceWords
variable {F H : Type} [Fintype F] [Fintype H]
    {n r B M p : ℕ} {P P' : Primitive} {S : Finset ℝ}

inductive Task where
  | decide
  | count (distinct : Bool)

def target (task : Task) (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :=
  match task with
  | .decide => bit (spec (policy false) M x i)
  | .count d => spec (policy d) M x i

def merge (task : Task) (r : ℕ) (v : Lane → ℕ) :=
  match task with
  | .decide => bit (∑ w, v w)
  | .count _ => (∑ w, v w) % (r - 1)

def solve (P : Primitive) (T : Model F H) (task : Task) (n M : ℕ) :=
  ∀ x : Fin n → ℕ, (∀ i, x i < M) → ∀ i, output P T x i = target task M x i

def compile (T : Model F H) (task : Task) (r B M : ℕ) : Model (Wide F) (Wide H) :=
  parallel T (fun w => TargetShift.shift B (w.val*M)) (merge task r)

def adequate (task : Task) (n r : ℕ) :=
  match task with
  | .decide => 0 < r
  | .count _ => n^2 < r-1

theorem positive {task : Task} (hr : adequate task n r) : 0 < r := by
  cases task <;> simp only [adequate] at hr <;> omega

theorem pointwise {task : Task} (hr : adequate task n r) (hb : 9*M ≤ B)
    (x : Fin n → ℕ) (hx : ∀ i, x i < M) (a : Fin (n*r)) :
    merge task r (fun w => target task B (input M B w x ∘ proj n r) a) =
    target task M x (proj n r a) := by
  cases task with
  | decide => exact CountRemainder.any hr hb x hx a
  | count d => exact CountRemainder.restore hr hb d x hx a

theorem correct {T : Model F H} {task : Task} (hr : adequate task n r)
    (hB : 0 < B) (hb : 9*M ≤ B) (hp : Mirrors P P' n r)
    (h : solve P T task (n*r) B) :
    solve P' (compile T task r B M) task n M := by
  intro x hx i
  obtain ⟨a,rfl⟩ := onto (positive hr) i
  rw [compile,TileBlocks.output_eq,← pointwise hr hb x hx a]
  apply congrArg (merge task r)
  funext w
  change output P' T (input M B w x) _ = _
  rw [← ReplicateLayers.output_eq hp]
  exact h _ (fun _ => Nat.mod_lt _ hB) _

theorem stored {T : Model F H} (task : Task) (hr : 0 < r) (hB : 0 < B)
    (hp : Mirrors P P' n r) (hz : (0:ℝ) ∈ S) (hf : Fits S P T (n*r) B) :
    Fits S P' (compile T task r B M) n M :=
  TileWords.fits hz (TraceWords.fits hr hp hf) _ _ (fun _ _ _ => Nat.mod_lt _ hB)

theorem resources (T : Model F H) (task : Task) (r B M p : ℕ) :
    (compile T task r B M).blocks.length = T.blocks.length ∧
    cost (compile T task r B M) p = 9 * cost T p :=
  TileBlocks.resources _ _ _ _

def copies (n : ℕ) := 9*n^3
def size (n : ℕ) := n * copies n

theorem dimensions (hn : 1 ≤ n) (hm : M ≤ n^4) (task : Task) :
    adequate task n (copies n) ∧ 9*M ≤ size n+1 := by
  have he : size n = 9*n^4 := by unfold size copies; ring
  have h₀ : 1 ≤ n^2 := Nat.one_le_pow _ n hn
  have h₁ : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  refine ⟨?_,by omega⟩
  cases task <;> unfold adequate copies <;> omega

theorem linear {task : Task} {T : Model F H} (hn : 1 ≤ n) (hm : M ≤ n^4)
    (hp : Mirrors P P' n (copies n)) (hz : (0:ℝ) ∈ S)
    (hf : Fits S P T (size n) (size n+1)) (h : solve P T task (size n) (size n+1)) (p : ℕ) :
    let T' := compile T task (copies n) (size n+1) M
    solve P' T' task n M ∧ Fits S P' T' n M ∧
    T'.blocks.length = T.blocks.length ∧ cost T' p = 9 * cost T p := by
  obtain ⟨hr,hb⟩ := dimensions hn hm task
  exact ⟨correct hr (by omega) hb hp h,stored task (positive hr) (by omega) hp hz hf,
    resources _ _ _ _ _ _⟩

end LengthBridge
