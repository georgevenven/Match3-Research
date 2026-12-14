import PortNet
import PosFree

/-! A single common triple of square binary matrices for every pass.
Queries and keys occupy one matching subspace. Only one head contributes
to each exposed output coordinate. -/
noncomputable section
namespace PortMatrix
open PosFree PortWord Finset SparseLayer FourierLayer

abbrev Side (J O : Type) := J ⊕ J ⊕ O
abbrev Col (H J O : Type) := H × Side J O
variable {H J O : Type} {N L : ℕ}

def row (w : Family H J O) : Row (Col H J O)
  | (h,.inl j) => (w h).ask j
  | (h,.inr (.inl j)) => (w h).key j
  | (h,.inr (.inr o)) => (w h).send o

def take (v : Row (Col H J O)) : Reply H O := fun a => v (a.1,.inr (.inr a.2))

def prim (L : ℕ) : Mode → Primitive
  | .fixed => fixed (base L)
  | .boundary => outputGrid (base L)

theorem primitive (mode : Mode) (L : ℕ) (t v : Fin N → ℝ) :
    (prim L mode).eval t v = GenericHead.head mode (base L) t v := by
  cases mode <;> rfl

variable [DecidableEq H] [DecidableEq J] [DecidableEq O]

def qproj (h : H) : Side J O → Row (Col H J O)
  | .inl j => select (h,.inl j) 1
  | _ => fun _ => 0

def kproj (h : H) : Side J O → Row (Col H J O)
  | .inl j => select (h,.inr (.inl j)) 1
  | _ => fun _ => 0

def vproj (h : H) : Side J O → Row (Col H J O)
  | .inr (.inr o) => select (h,.inr (.inr o)) 1
  | _ => fun _ => 0

abbrev Act (H J O : Type) := Row (Col H J O) → Row (Col H J O)

def block (a : Act H J O) : Block (Col H J O) H :=
  ⟨route qproj,route kproj,route vproj,a⟩

variable [Fintype H] [Fintype J] [Fintype O]

theorem score_eq (a : Act H J O) (h : H) (x y : Family H J O) :
    score (block a) h (row x) (row y) = dot (x h) (y h) := by
  unfold score block
  rw [Fintype.sum_prod_type,sum_eq_single h]
  · rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [route,ite_true,qproj,kproj,project_select,row,mul_one,project_zero,
      mul_zero,sum_const_zero,add_zero,dot]
  · intro k _ hk
    simp [route,Ne.symm hk]
  · simp

theorem routed (P : Primitive) (a : Act H J O) (x : Fin N → Row (Col H J O))
    (i : Fin N) (h k : H) (s : Side J O) (hk : h ≠ k) :
    coord P (block a) x i h (k,s) = 0 := by
  simp only [coord,block,route,if_neg hk,project_zero]
  exact P.zero _

theorem raw_eq (P : Primitive) (a : Act H J O) (x : Fin N → Row (Col H J O))
    (i : Fin N) (h : H) (s : Side J O) :
    raw P (block a) x i (h,s) = coord P (block a) x i h (h,s) := by
  unfold raw
  exact sum_eq_single h (fun k _ hk => routed _ _ _ _ _ _ _ hk) (by simp)

theorem realize (mode : Mode) (L : ℕ) (a : Act H J O)
    (w : Fin N → Family H J O) (i : Fin N) :
    take (raw (prim L mode) (block a) (row ∘ w) i) = pass mode L w i := by
  funext ⟨h,o⟩
  simp only [take,raw_eq,coord,Function.comp_apply,score_eq,primitive,pass]
  simp only [block,route,ite_true,vproj,project_select,row,mul_one]

end PortMatrix
