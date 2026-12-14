import SparseLayer
import WireCount

/-!
Explicit shared row encoder and three sparse real projections for one
multi-head layer. The copy head and the moment heads share the same
input vector. Each head writes to three dedicated output coordinates.
-/
noncomputable section
namespace MatrixHeads
open scoped Classical
open SparseLayer WireCount Finset Grid FixedScores BinaryPhase Balanced

variable {N M C L : ℕ}

structure Port (N M C : ℕ) where
  pos : Fin N
  tok : ℕ
  query : Fin C → ZMod M
  source : Fin C → ZMod M
  val : Fin C → ℂ

def side (g : Groups N) (s : Bool) : Finset (Fin N) := if s then g.right else g.left

def value (z : ℂ) (active : Prop) [Decidable active] (k : Fin 3) : ℝ :=
  if active then (if k = 0 then z.re else if k = 1 then z.im else 0)
  else (if k = 2 then 1 else 0)

def frame (z : Port N M C) (t : Fin 4) : ℝ :=
  if t = 0 then 1 else if t = 1 then z.pos.val else
    if t = 2 then (z.pos.val:ℝ)^2 else z.tok

def embed (g : Groups N) (L : ℕ) (z : Port N M C) : Feature C L → ℝ
  | .inl (c,t) => bit (z.query c).val t.val
  | .inr (.inl (c,s,t)) =>
    if z.pos ∈ side g s then (((2^t.val * (z.source c).val) % M : ℕ) : ℝ) else 0
  | .inr (.inr (.inl (c,s,k))) => value (z.val c) (z.pos ∈ side g s) k
  | .inr (.inr (.inr t)) => frame z t

def takeFrame (k : Fin 4) (a : ℝ) : Feature C L → ℝ :=
  select (.inr (.inr (.inr k))) a

def Q (M : ℕ) (R : ℝ) : Head C L → Inner L → Feature C L → ℝ
  | some (c,_,h), .inl t => select (.inl (c,t)) (q R (slope L M h.val))
  | none, .inr t =>
    if t = 0 then takeFrame 2 (-192 * L) else if t = 1 then takeFrame 1 (384 * L)
    else takeFrame 0 (-192 * L)
  | _, _ => fun _ => 0

def K : Head C L → Inner L → Feature C L → ℝ
  | some (c,s,_), .inl t => select (.inr (.inl (c,s,t))) 1
  | none, .inr t =>
    if t = 0 then takeFrame 0 1 else if t = 1 then takeFrame 1 1 else takeFrame 2 1
  | _, _ => fun _ => 0

def W : Head C L → Fin 3 → Feature C L → ℝ
  | some (c,s,_), k => select (.inr (.inr (.inl (c,s,k)))) 1
  | none, k => if k = 0 then takeFrame 1 1 else if k = 1 then takeFrame 3 1 else fun _ => 0

/-- Two uses of this same attention layer will suffice. -/
def run (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) : Fin N → Out C L → ℝ :=
  let R := (2:ℝ)^L
  layer R (Q M R) K (route W) (fun i => embed g L (x i))

theorem score_bank (g : Groups N) (R : ℝ) (x y : Port N M C)
    (c : Fin C) (s : Bool) (h : Fin (48 * L + 1)) :
    (∑ t : Inner L, project (embed g L x) (Q M R (some (c,s,h)) t) *
      project (embed g L y) (K (some (c,s,h)) t)) =
    ∑ t ∈ range L, (q R (slope L M h.val) * (bit (x.query c).val t : ℝ)) *
      (if y.pos ∈ side g s then (((2^t * (y.source c).val) % M : ℕ) : ℝ) else 0) := by
  rw [Fintype.sum_sum_type, ← Fin.sum_univ_eq_sum_range]
  simp only [Q, K, project_select, project_zero, embed, mul_one, mul_zero, sum_const_zero,
    add_zero]
  exact sum_congr rfl (fun t _ => by rw [mul_comm _ (q R _) ])

theorem score_copy (g : Groups N) (R : ℝ) (x y : Port N M C) (L : ℕ) :
    (∑ t : Inner L, project (embed g L x) (Q M R none t) *
      project (embed g L y) (K none t)) =
    -192 * (L:ℝ) * ((x.pos.val:ℝ) - y.pos.val)^2 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  norm_num [Q, K, takeFrame, embed, frame, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide]
  ring

theorem bank_out (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) (k : Fin 3) :
    run g L x i (some (c,s,h), k) =
    FullHead.head ((2:ℝ)^L)
      (Network.logits (side g s) ((2:ℝ)^L) L h.val ((x i).query c) (fun j => (x j).source c))
      (fun j => value ((x j).val c) (j ∈ side g s) k) := by
  unfold run
  rw [layer_route]
  simp only [score_bank, W, project_select, embed, hp, mul_one]
  rfl

theorem copy_pos (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (L : ℕ) : ⌊run g L x i (none,0)⌋₊ = Network.keep L i Fin.val := by
  unfold run
  rw [layer_route]
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame, hp, Network.keep,
    show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide]

theorem copy_tok (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (L : ℕ) : ⌊run g L x i (none,1)⌋₊ = Network.keep L i (fun j => (x j).tok) := by
  unfold run
  rw [layer_route]
  simp only [score_copy, hp]
  norm_num [W, takeFrame, embed, frame, hp, Network.keep,
    show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide, show (3:Fin 4) ≠ 2 by decide]

end MatrixHeads
