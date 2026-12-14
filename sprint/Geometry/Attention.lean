import Records
import Tags

/-!
One exact normalized layer with arbitrary positive attention weights and
arbitrary receiver and sender labels. A returned coordinate is rounded once,
after taking its mean. The shared state can retain the raw token. We allow
the weight table and value table to depend even on the two positions.
-/
noncomputable section
namespace MatchPrice
open Finset Tags
open scoped Classical

structure Attention (J I L : Type) [LinearOrder L] where
  w : J → ℕ → I → J → ℕ → ℝ
  v : J → ℕ → I → J → ℕ → ℝ
  pos : ∀ j a i k b, 0 < w j a i k b
  q : J → ℕ → I → ℝ → L
  mono : ∀ j a i, Monotone (q j a i)

namespace Attention
variable {n d : ℕ} {J I L : Type} [LinearOrder L]

def mean [Fintype J] (A : Attention J I L) (w : J → ℕ) (j : J) (i : I) : ℝ :=
  (∑ k, A.w j (w j) i k (w k) * A.v j (w j) i k (w k)) /
    (∑ k, A.w j (w j) i k (w k))

def out [Fintype J] (A : Attention J I L) (w : J → ℕ) (j : J) (i : I) :=
  A.q j (w j) i (A.mean w j i)

abbrev Tail (n d : ℕ) := Fin n ⊕ (Unit ⊕ Fin d)

def symbol (x y : Fin n → Bool) : Rows n d → Bool
  | .inl i => x i
  | .inr (.inl i) => y i
  | .inr (.inr _) => false

def label (j : Rows n d) (s : Bool) : ℕ :=
  token (2*n+1+d) ((2*n+1+d)^4) (fun _ => s) (fun _ => s) j

def input (x y : Fin n → Bool) : Rows n d → ℕ :=
  token (2*n+1+d) ((2*n+1+d)^4) x y

lemma encode (x y : Fin n → Bool) (j : Rows n d) :
    label j (symbol x y j) = input x y j := by
  rcases j with i|i|i|i <;> rfl

def first (x : Fin n → Bool) (i : Fin n) : ℕ :=
  if x i then i.val+1 else 10*(2*n+1+d)

def second (y : Fin n → Bool) (j : Tail n d) : ℕ :=
  input (fun _ => false) y (.inr j)

lemma split_sum (f : Rows n d → ℕ → ℝ) (x y : Fin n → Bool) :
    (∑ j, f j (input x y j)) =
    (∑ j, f (.inl j) (first (d := d) x j)) + ∑ j, f (.inr j) (second y j) := by
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · rfl
  · apply sum_congr rfl
    intro j _
    rcases j with i|i|i <;> rfl

variable (A : Attention (Rows n d) I L)

def splitRead (j : Rows n d) (s : Bool) (i : I) : Read (Fin n → Bool) (Fin n → Bool) where
  A x := ∑ l, let b := first (d := d) x l
              A.w j (label j s) i (.inl l) b * A.v j (label j s) i (.inl l) b
  B y := ∑ l, let b := second y l
              A.w j (label j s) i (.inr l) b * A.v j (label j s) i (.inr l) b
  C x := ∑ l, A.w j (label j s) i (.inl l) (first (d := d) x l)
  D y := ∑ l, A.w j (label j s) i (.inr l) (second y l)
  pos x y := by
    rw [← split_sum (A.w j (label j s) i)]
    exact sum_pos (fun _ _ => A.pos _ _ _ _ _) ⟨goal n d, mem_univ _⟩

lemma split_mean (j : Rows n d) (i : I) (x y : Fin n → Bool) :
    (A.splitRead j (symbol x y j) i).val x y = A.mean (input x y) j i := by
  unfold Read.val mean
  simp only [splitRead, encode]
  rw [split_sum (fun k b => A.w j (input x y j) i k b * A.v j (input x y j) i k b) x y,
    split_sum (A.w j (input x y j) i) x y]

def Fits (U : Finset L) :=
  ∀ (w : Rows n d → ℕ), (∀ j, w j < (2*n+1+d)^4) → ∀ j i, A.out w j i ∈ U

variable {U : Finset L}

lemma input_range (hn : 3 ≤ 2*n+1+d) (x y : Fin n → Bool) (j : Rows n d) :
    input x y j < (2*n+1+d)^4 :=
  Tags.range (by omega) (quartic hn) (by omega) x y j

def rows (hn : 3 ≤ 2*n+1+d) (h : A.Fits U) (j : Rows n d) :
    RowRead (Fin n → Bool) (Fin n → Bool) Bool I L U where
  sym x y := symbol x y j
  left s x := ∀ i, j = .inl i → x i = s
  right s y := ∀ l : Tail n d, j = .inr l → symbol (fun _ => false) y (.inr l) = s
  rect x y s := by
    rcases j with i|i|i|i <;> simp [symbol]
  means := A.splitRead j
  round s := A.q j (label j s)
  mono s i := A.mono _ _ _
  fits x y i := by
    rw [split_mean, encode]
    exact h _ (input_range hn x y) j i

/-- Data made available before the local network. Any deterministic row
map, including the sum across heads, can be incorporated in the tables. -/
def data (w : Rows n d → ℕ) (j : Rows n d) := (w j, A.out w j)

def recover (j : Rows n d) (z : Record Bool I U) : ℕ × (I → L) :=
  (label j z.1, fun i => (z.2 i).val)

theorem recover_eq (hn : 3 ≤ 2*n+1+d) (h : A.Fits U)
    (j : Rows n d) (x y : Fin n → Bool) :
    recover j ((A.rows hn h j).record x y) = A.data (input x y) j := by
  apply Prod.ext
  · exact encode x y j
  · funext i
    change A.q j (label j (symbol x y j)) i
      ((A.splitRead j (symbol x y j) i).val x y) = A.out (input x y) j i
    rw [split_mean, encode]
    rfl

variable {F : Type} [Field F] [Fintype I] {k : ℕ}

/-- Only correctness at a single specified row is needed. The score
factorization and the local state dimension are completely unrestricted. -/
def ComputesReject (strict : Bool) (k : ℕ) (F : Type) [Field F] : Prop :=
  ∃ f : (Fin k → Rows n d) → (Fin k → ℕ × (I → L)) → F,
    ∀ w : Rows n d → ℕ, (∀ j, w j < (2*n+1+d)^4) →
      bit F (¬Accept ((2*n+1+d)^4) strict w (goal n d)) =
        ∑ z, f z (fun i => A.data w (z i))

theorem factors (hn : 3 ≤ 2*n+1+d) (h : A.Fits U) {strict : Bool}
    (hc : A.ComputesReject strict k F) :
    let B := (2*n+1+d) * 2 * (#U * (2*(n+1))) ^ Fintype.card I
    Factors (fun x y : Fin n → Bool => bit F (∀ i, x i = false ∨ y i = false)) (B^k) (B^k) := by
  obtain ⟨f,hf⟩ := hc
  have hh : Tables (fun j => (A.rows hn h j).record) k
      (fun x y => bit F (∀ i, x i = false ∨ y i = false)) := by
    refine ⟨fun z v => f z (fun i => recover (z i) (v i)), ?_⟩
    intro x y
    simp only [recover_eq]
    rw [← hf _ (input_range hn x y)]
    exact bit_iff _ _ (reject_quartic hn strict x y).symm
  simpa only [Tags.size, Fintype.card_bool] using
    read_cost (A.rows hn h) (n := n) (by simp) hh
end Attention
end MatchPrice
