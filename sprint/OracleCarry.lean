import OracleBatch
import ReadBits

/-!
Carry arbitrary bounded row-local data along a parallel batch of calls.
There is no residual connection, no change of attention convention,
and no use of a position. The decoder sees natural numbers or predicates.
-/
noncomputable section
namespace OracleCarry
open PosFree TraceWords ReadBits
open scoped Classical
variable {F H J : Type} {n D M : ℕ}

abbrev Lanes (J : Type) (D : ℕ) := J ⊕ Fin D

def ask (D : ℕ) (e : J → ℕ → ℕ) : Lanes J D → ℕ → ℕ
  | .inl j => e j
  | .inr t => fun x => send (x.testBit t.val)

def decode (d : ℕ → (J → Prop) → ℕ) (y : Lanes J D → ℕ) : ℕ :=
  d (unpack (fun t : Fin D => decide (0 < y (.inr t)))) (fun j => 0 < y (.inl j))

variable [DecidableEq J]

def model (T : Model F H) (D : ℕ) (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ) :=
  OracleBatch.parallel T (ask D e) (decode d)

variable [Fintype F] [Fintype H] [Fintype J]

omit [Fintype J] [DecidableEq J] in
def solve (P : Primitive) (T : Model F H) : SameMask.Boolean n :=
  fun x i => 0 < output P T x i

variable {P : Primitive} {T : Model F H}

theorem realize (hm : 3 < M) (ho : SameMask.Correct M (solve (n:=n) P T))
    (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ) (x : Fin n → ℕ) (hx : ∀ i, x i < 2^D)
    (i : Fin n) :
    output P (model T D e d) x i =
      d (x i) (fun j => solve P T (e j ∘ x) i) := by
  rw [model,OracleBatch.output_eq, decode]
  have bits : (fun t : Fin D => decide
      (0 < output P T (ask D e (.inr t) ∘ x) i)) = (fun t : Fin D => (x i).testBit t.val) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact receiver hm _ ho (fun a => (x a).testBit t.val) i
  rw [bits,unpack_word (hx i)]
  rfl

theorem alphabet {S : Finset ℝ} {B : ℕ} (hm : 3 < M) (hz : (0:ℝ) ∈ S)
    (h : Fits S P T n M) (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ)
    (he : ∀ j x, x < B → e j x < M) :
    Fits S P (model T D e d) n B := by
  apply OracleBatch.fits hz h
  intro q x hx
  cases q with
  | inl j => exact he j x hx
  | inr j => simp only [ask,send]; split <;> omega

theorem budget (T : Model F H) (D b : ℕ) (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ) :
    (model T D e d).blocks.length = T.blocks.length ∧
    cost (model T D e d) b = (Fintype.card J+D)^2*cost T b := by
  simpa only [model,Lanes,Fintype.card_sum,Fintype.card_fin] using
    OracleBatch.resources T (ask D e) (decode d) b

end OracleCarry
