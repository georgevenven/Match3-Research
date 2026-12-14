import SharedWidth
import SharedRepeat

/-!
The same real matrices are used in both passes. Each sample head owns
three output coordinates. Only its row-local value is allowed to depend
on the sample index. The copy head owns an additional triple.
-/
noncomputable section
namespace SharedMatrix
open scoped Classical
open Finset Grid SparseLayer Balanced FourierLayer SharedWidth
open WireCount (Head Out)
open MatrixHeads (side value)

def layer {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H]
    (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (o : O) : ℝ :=
  ∑ h, GenericHead.head mode R
    (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
    (fun j => project (X j) (V h o))

theorem route_eq {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    (mode : Mode) (R : ℝ) (Q K : H → J → I → ℝ) (W : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (h : H) (o : O) :
    layer mode R Q K (route W) X i (h,o) =
      GenericHead.head mode R
        (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
        (fun j => project (X j) (W h o)) := by
  unfold layer
  rw [Finset.sum_eq_single h]
  · simp [route]
  · intro h' _ hh'
    cases mode <;> simp [route,hh',GenericHead.head,FullHead.head,RealHead.head,q]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

structure Port (J : Type) (N C L : ℕ) where
  pos : Fin N
  tok : ℕ
  query : Fin C → J → ℕ
  source : Fin C → J → ℕ
  val : Fin C → Fin (48*L+1) → ℂ

variable {J : Type} [Fintype J] {N C L : ℕ}

def frame (z : Port J N C L) (t : Fin 4) : ℝ :=
  if t = 0 then 1 else if t = 1 then z.pos.val else
    if t = 2 then (z.pos.val:ℝ)^2 else z.tok

def embed (g : Groups N) (z : Port J N C L) : Feature J C L → ℝ
  | .inl (c,t) => z.query c t
  | .inr (.inl (c,s,t)) => if z.pos ∈ side g s then (z.source c t:ℝ) else 0
  | .inr (.inr (.inl (c,s,h,k))) => value (z.val c h) (z.pos ∈ side g s) k
  | .inr (.inr (.inr t)) => frame z t

def takeFrame (k : Fin 4) (a : ℝ) : Feature J C L → ℝ :=
  select (.inr (.inr (.inr k))) a

def Q (B P : ℕ) (R : ℝ) : Head C L → Inner J → Feature J C L → ℝ
  | some (c,_,h), .inl t => select (.inl (c,t)) (q R (FixedScores.slope B P h.val))
  | none, .inr t =>
    if t = 0 then takeFrame 2 (-192 * L) else if t = 1 then takeFrame 1 (384 * L)
    else takeFrame 0 (-192 * L)
  | _, _ => fun _ => 0

def K : Head C L → Inner J → Feature J C L → ℝ
  | some (c,s,_), .inl t => select (.inr (.inl (c,s,t))) 1
  | none, .inr t =>
    if t = 0 then takeFrame 0 1 else if t = 1 then takeFrame 1 1 else takeFrame 2 1
  | _, _ => fun _ => 0

def W : Head C L → Fin 3 → Feature J C L → ℝ
  | some (c,s,h), k => select (.inr (.inr (.inl (c,s,h,k)))) 1
  | none, k => if k = 0 then takeFrame 1 1 else if k = 1 then takeFrame 3 1 else fun _ => 0

def run (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L) :
    Fin N → Out C L → ℝ :=
  let R := (2:ℝ)^L
  layer mode R (Q B P R) K (route W) (fun i => embed g (x i))

def dot (x y : Port J N C L) (c : Fin C) := ∑ t, x.query c t * y.source c t

theorem score_bank (g : Groups N) (B P : ℕ) (R : ℝ) (x y : Port J N C L)
    (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    (∑ t : Inner J, project (embed g x) (Q B P R (some (c,s,h)) t) *
      project (embed g y) (K (some (c,s,h)) t)) =
    if y.pos ∈ side g s then SharedPhase.logitQ R B P (dot x y c) h.val else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [Q,K,project_select,project_zero,embed,mul_one,mul_zero,sum_const_zero,add_zero]
  by_cases hy : y.pos ∈ side g s
  · simp only [hy, if_true, SharedPhase.logitQ, dot, Nat.cast_sum, Nat.cast_mul, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  · simp [hy]

theorem score_copy (g : Groups N) (B P : ℕ) (R : ℝ) (x y : Port J N C L) :
    (∑ t : Inner J, project (embed g x) (Q B P R none t) *
      project (embed g y) (K none t)) =
    -192 * (L:ℝ) * ((x.pos.val:ℝ) - y.pos.val)^2 := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  norm_num [Q, K, takeFrame, embed, frame, show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide, show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide]
  ring

theorem bank_out (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) (k : Fin 3) :
    run mode g B P x i (some (c,s,h),k) =
    GenericHead.head mode ((2:ℝ)^L) (fun j => if j ∈ side g s then
      SharedPhase.logitQ ((2:ℝ)^L) B P (dot (x i) (x j) c) h.val else 0)
      (fun j => value ((x j).val c h) (j ∈ side g s) k) := by
  unfold run
  rw [route_eq]
  simp only [score_bank,W,project_select,embed,hp,mul_one]

def rounded (mode : Mode) (y : ℝ) : ℕ :=
  match mode with
  | .fixed => ⌊y⌋₊
  | .boundary => ⌊y+1/2⌋₊

theorem copy_pos (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) :
    rounded mode (run mode g B P x i (none,0)) = SharedRows.copy mode L i Fin.val := by
  unfold run
  rw [route_eq]
  simp only [score_copy,hp]
  cases mode <;> norm_num [W,takeFrame,embed,frame,hp,rounded,GenericHead.head,SharedRows.copy,
    Network.keep,RealHead.keep,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 2 by decide]

theorem copy_tok (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) :
    rounded mode (run mode g B P x i (none,1)) = SharedRows.copy mode L i (fun j => (x j).tok) := by
  unfold run
  rw [route_eq]
  simp only [score_copy,hp]
  cases mode <;> norm_num [W,takeFrame,embed,frame,hp,rounded,GenericHead.head,SharedRows.copy,
    Network.keep,RealHead.keep,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 2 by decide]

theorem piece (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    Transformer.decodeSide g (run mode g B P x i) c s h =
    GenericHead.piece mode ((2:ℝ)^L) (side g s) (side g (!s))
      (fun j => SharedPhase.logitQ ((2:ℝ)^L) B P (dot (x i) (x j) c) h.val)
      (fun j => (x j).val c h) := by
  simp only [Transformer.decodeSide,bank_out mode g B P x hp,GenericHead.piece]
  simp [value, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide]

def read (g : Groups N) (z : Out C L → ℝ) (c : Fin C) (h : ℕ) : ℂ :=
  if hh : h < 48*L+1 then Transformer.decodeSide g z c false ⟨h,hh⟩ +
    Transformer.decodeSide g z c true ⟨h,hh⟩ else 0

theorem read_eq (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) (h : ℕ) (hh : h < 48*L+1) :
    read g (run mode g B P x i) c h =
    SharedBank.sample mode g ((2:ℝ)^L) B P (fun j => dot (x i) (x j) c)
      (fun j => (x j).val c ⟨h,hh⟩) h := by
  rw [read,dif_pos hh,piece mode g B P x hp,piece mode g B P x hp]
  rfl

end SharedMatrix
