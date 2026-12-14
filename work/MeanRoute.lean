import MeanCells

/-!
The 27 block queries each take a population through the copy head.
All flags and block coordinates in this implementation have finite
support. The copy head also supplies nine return labels.
-/
noncomputable section
namespace MeanRoute
open Finset Multiplicity BlockIndex BlockChain BlockShape SparseRank SparseCells SparseCheck
open SparseRoute SparseAlgorithm FourierLayer MeanOps MeanCells
open scoped Classical
variable {N L : ℕ}
local instance : Inhabited Cell := ⟨⟨0,0⟩⟩

def tok (w : Fin N → Work) (i : Fin N) := (w i).p.info.tok

def fetch (mode : Mode) (L : ℕ) (w : Fin N → Work) (i : Fin N) (ask : Fin N → ℕ) :=
  let c := copy mode L (tok w) (fun j => (w j).pop (ask j)) i
  FiniteSlots.cut (limit N) fun t =>
    cell mode L (ask i) (fun j => (w j).p.info.group) (fun j => decide ((w j).p.info.off = t))
      (tok w) c

theorem fetch_eq [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hb : ∀ i, x i ≤ 2^L) (i : Fin N) (ask : Fin N → ℕ)
    (h : ∀ j, ask j < groups #(support x)) (hc : ∀ j, x i = x j → ask j = ask i) :
    fetch mode L (planned x) i ask =
      FiniteSlots.cut (limit N) (block L (ranked x) (ask i)) := by
  let k := fun j => (ranked x j).group
  have he (j) : (planned x j).pop (ask j) = population (ask j) k := by
    simp [planned,FiniteSlots.cut,(h j).trans_le (room x),k]
  have hp (j) : (planned x j).pop (ask j) ≤ 2^L := by
    rw [he]; exact (population_le _ _).trans hn
  have ht (j) (hij : tok (planned x) i = tok (planned x) j) :
      (planned x j).pop (ask j) = (planned x i).pop (ask i) := by
    rw [he,he,hc j hij]
  unfold fetch
  rw [copy_eq mode hl hn _ _ i hp ht,he]
  dsimp only
  apply congrArg (FiniteSlots.cut (α:=Cell) (limit N))
  funext t
  exact cell_eq mode hl hn (ask i) k (fun j => decide ((ranked x j).off = t)) x (present x (h i)) hb

def req (M : ℕ) (w : Fin N → Work) (l : Lane) (u : Triple → ℕ) (j : Fin N) :=
  u (request M (w j).p l)

theorem same [NeZero N] (M : ℕ) (x : Fin N → ℕ) (l : Lane) (u : Triple → ℕ)
    (i j : Fin N) (h : x i = x j) :
    req M (planned x) l u j = req M (planned x) l u i := by
  simp only [req,request_eq,assigned,h]

def fourth (mode : Mode) (d : Bool) (M L : ℕ) (w : Fin N → Work) (i : Fin N) : Packet :=
  let s := MeanCells.retain mode L (fun j => (w j).p.info) i
  let get := fun l u => fetch mode L w i (req M w l u)
  ⟨s,fun l => copy mode L (tok w) (req M w l Triple.a) i,fun l => FiniteSlots.cut (limit N) fun t =>
    if test d M (width s.D) (get l Triple.a) (get l Triple.b) (get l Triple.c) t then 1 else 0⟩

def trim (w : Fin N → Packet) (i : Fin N) : Packet :=
  ⟨(w i).info,(w i).label,fun l => FiniteSlots.cut (limit N) ((w i).flag l)⟩

theorem fourth_eq [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hb : ∀ i, x i ≤ 2^L) (d : Bool) (M : ℕ) :
    fourth mode d M L (planned x) = trim (flags d M L x) := by
  funext i
  let G := groups #(support x)
  let q := fun l => req M (planned x) l
  have ha (l : Lane) (j : Fin N) : q l Triple.a j < G := by
    unfold q req; rw [request_eq]; exact (in_bounds M x j l).1
  have hb' (l : Lane) (j : Fin N) : q l Triple.b j < G := by
    unfold q req; rw [request_eq]; exact (in_bounds M x j l).2.1
  have hc (l : Lane) (j : Fin N) : q l Triple.c j < G := by
    unfold q req; rw [request_eq]; exact (in_bounds M x j l).2.2
  have hg : G ≤ 2^L :=
    (Nat.sqrt_le_self _).trans ((support_le x).trans hn)
  have ht : (fun j => (planned x j).p.info) = ranked x := rfl
  have hk : tok (planned x) = x := rfl
  unfold fourth
  dsimp only
  rw [ht,MeanCells.retain_eq mode hl hn x hb,hk]
  unfold trim flags
  dsimp only
  congr 1
  · funext l
    rw [copy_eq mode hl hn _ _ _ (fun j => (ha l j).le.trans hg) (same M x l Triple.a i)]
    exact congrArg Triple.a (request_eq M x i l)
  · funext l t
    by_cases ht' : t < limit N
    · rw [fetch_eq mode hl hn x hb i _ (ha l) (same M x l Triple.a i),
        fetch_eq mode hl hn x hb i _ (hb' l) (same M x l Triple.b i),
        fetch_eq mode hl hn x hb i _ (hc l) (same M x l Triple.c i)]
      have hh (f : ℕ → ℕ) : FiniteSlots.cut (limit N) f t = f t :=
        if_pos ht'
      simp only [hh,q,req,request_eq,show (ranked x i).D = #(support x) from rfl,localFlag,
        FiniteSlots.test_cut (block_bounds x).2 ht']
    · simp only [FiniteSlots.cut,if_neg ht']

end MeanRoute
