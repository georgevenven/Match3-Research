import Counts
import Weighted

/-!
Discrete signed scoring tests. Inputs have n² different queries and two
lists of L+1 possible edges each. An empty slot contributes the filler tag.
The entries within each list can be repeated. All examples have fixed length.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags MatchPrice.Tags Counts
variable {n L d : ℕ}

abbrev ListOf (n L : ℕ) := Fin (L+1) → Option (Edge n)
abbrev RowsOf (n L d : ℕ) := Seats n (L+1) d
def modulus (n L d : ℕ) := (Fintype.card (RowsOf n L d)) ^ 4
def seq (d : ℕ) (X Y : ListOf n L) : RowsOf n L d → ℕ
  | .inl i => (X i).elim (20*n^3) low
  | .inr (.inl j) => (Y j).elim (20*n^3) high
  | .inr (.inr (.inl z)) => modulus n L d - want z
  | .inr (.inr (.inr _)) => 20*n^3

lemma large (hn : 3 ≤ n) : 48*n^3 < modulus n L d := by
  let N := Fintype.card (RowsOf n L d)
  have hx : n^2 ≤ N := by dsimp only [N,RowsOf]; rw [Counts.size]; omega
  have hp : 0 < n^3 := by positivity
  have h5 : 49 ≤ n^5 := le_trans (by decide : 49 ≤ 3^5) (Nat.pow_le_pow_left hn _)
  have h₃ := Nat.mul_le_mul_right (n^3) h5
  have h₄ : n^5 * n^3 ≤ N^4 := by
    rw [show n^5 * n^3 = (n^2)^4 by ring]
    exact Nat.pow_le_pow_left hx _
  change _ < N^4
  omega

theorem legal (hn : 3 ≤ n) (X Y : ListOf n L) (u : RowsOf n L d) :
    0 < seq d X Y u ∧ seq d X Y u < modulus n L d := by
  have h := large (L := L) (d := d) hn
  have hp : 0 < n^3 := by positivity
  rcases u with i|j|z|p
  · simp only [seq]
    cases (X i) with
    | none => simp only [Option.elim_none]; omega
    | some x => have := low_bounds x; simp only [Option.elim_some]; omega
  · simp only [seq]
    cases (Y j) with
    | none => simp only [Option.elim_none]; omega
    | some y => have := high_bounds y; simp only [Option.elim_some]; omega
  · have := want_bounds z; simp only [seq]; omega
  · simp only [seq]; omega

def repeated (L : ℕ) (x : Edge n) (u : ℕ) : ListOf n L :=
  fun i => if i.val < u then some x else none

def extra (L : ℕ) (a x : Edge n) : ListOf n L :=
  fun i => if i = 0 then some a else some x

def decision (d : ℕ) (strict : Bool) (X Y : ListOf n L) (z : Edge n) :=
  Accept (modulus n L d) strict (seq d X Y) (Counts.goal (L+1) d z)

theorem repeated_decision (hn : 3 ≤ n) (x y z : Edge n) (strict : Bool)
    {u : ℕ} (hu : u ≤ L+1) :
    decision d strict (repeated L x u) (repeated L y u) z ↔ 0 < u ∧ good x y z := by
  have eq : seq d (repeated L x u) (repeated L y u) =
      copies (L+1) d (modulus n L d) x y u u := by
    funext j
    rcases j with i|i|i|i <;>
      simp only [seq,copies,repeated] <;> (try split_ifs) <;> rfl
  unfold decision
  rw [eq,Counts.grid (large hn) x y z strict hu hu]
  tauto

theorem augmented_decision (hn : 3 ≤ n) (x y z a b : Edge n) (strict : Bool)
    (h : good a b z) :
    decision d strict (extra L a x) (extra L b y) z := by
  have hw := want_bounds z
  have hl := large (d := d) (L := L) hn
  have he := (match_code a b z).mpr h
  refine ⟨.inl 0, .inr (.inl 0),by simp [Counts.goal],?_⟩
  simp only [Counts.goal,seq,extra,ite_true,Option.elim_some]
  rw [show modulus n L d - want z + low a + high b = modulus n L d by omega, Nat.mod_self]

def cell (T : Signals n) (x y : Option (Edge n)) (z : Edge n) : ℝ :=
  x.elim 0 fun a => y.elim 0 fun b => T a b z

def score (T : Signals n) (X Y : ListOf n L) (z : Edge n) :=
  ∑ i, ∑ j, cell T (X i) (Y j) z

theorem empty_score (T : Signals n) (x y z : Edge n) :
    score T (repeated L x 0) (repeated L y 0) z = 0 := by
  simp [score,repeated,cell]

theorem one_score (T : Signals n) (x y z : Edge n) :
    score T (repeated L x 1) (repeated L y 1) z = T x y z := by
  simp [score,repeated,cell,Fin.sum_univ_succ]

theorem full_score (T : Signals n) (x y z : Edge n) :
    score T (repeated L x (L+1)) (repeated L y (L+1)) z = ((L:ℝ)+1)^2 * T x y z := by
  have hi (i : Fin (L+1)) : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  simp [score,repeated,cell,hi]
  ring

theorem extra_score (T : Signals n) (a b x y z : Edge n) :
    score T (extra L a x) (extra L b y) z =
      T a b z + L * T a y z + L * T x b z + (L:ℝ)^2 * T x y z := by
  simp [score,extra,cell,Fin.sum_univ_succ]
  ring

def Correct (L d : ℕ) (strict : Bool) (T : Signals n) (θ : Edge n → ℝ) : Prop :=
  ∀ (X Y : ListOf n L) (z : Edge n), θ z < score T X Y z ↔ decision d strict X Y z

end MultiTarget.Signed
#print axioms MultiTarget.Signed.legal
#print axioms MultiTarget.Signed.augmented_decision
#print axioms MultiTarget.Signed.extra_score
