import SparseRoute

/-!
This layer count includes the self-copy heads. In particular, the
group label for the final return path is copied as a value in layer four.
The other use of the request in that layer is as three attention queries.
No positional encoding, extra rows or input-dependent parameters.
-/
noncomputable section
namespace SparseAlgorithm
open Finset Multiplicity BlockShape BlockIndex BlockChain SparseRank SparseCells SparseCheck SparseRoute
open scoped Classical
variable {N L M A H W : ℕ}

/-- Copy the first destination label of each lane alongside the state. -/
def label (M L : ℕ) (w : Fin N → Plan) (i : Fin N) (l : Lane) :=
  keep L (fun j => (w j).info.tok) (fun j => (request M (w j) l).a) i

def fourthPass (distinct : Bool) (M L : ℕ) (w : Fin N → Plan) (i : Fin N) : Packet :=
  { fourth distinct M L w i with label := label M L w i }

theorem fourthPass_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ) (distinct : Bool) (M : ℕ) :
    fourthPass distinct M L (scheduled x) = flags distinct M L x := by
  have he (i : Fin N) : label M L (scheduled x) i = fun l => (assigned M x i l).a := by
    funext l
    rw [label,keep_eq hl hn]
    · rfl
    · intro j hij
      change x i = x j at hij
      simp only [request,scheduled,ranked,hij]
  funext i
  rw [fourthPass,fourth_eq hl hn,he]
  rfl

def five (distinct : Bool) (M L A H : ℕ) (x : Fin N → ℕ) : Fin N → Prop :=
  finish L (fourthPass distinct M L (third L (rows L A H x)))

theorem correct [NeZero N] (hl : 2 ≤ L) (hn : N ≤ 2^L) (ha : 0 < A) (hh : 0 < H)
    (hm : M ≤ A^H) (distinct : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    five distinct M L A H x i ↔ matchAt distinct M x i := by
  rw [five,rows_eq hl hn ha hh x (fun j => (hx j).trans_le hm),third_eq hl hn,
    fourthPass_eq hl hn,finish_eq hl hn,SparseCheck.correct hl hn distinct x hx]

def radix (N : ℕ) := Nat.sqrt N + 1
def limit (N : ℕ) := Nat.sqrt N + 2
def bits (N M : ℕ) := max 2 (Nat.clog 2 (max (N+1) M))

theorem parameters (N M : ℕ) : 2 ≤ bits N M ∧ N ≤ 2^bits N M ∧ M ≤ 2^bits N M := by
  have h : max (N+1) M ≤ 2^bits N M :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact ⟨le_max_left _ _,by omega,by omega⟩

theorem base (N : ℕ) : N < radix N ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N

theorem block_bounds [NeZero N] (x : Fin N → ℕ) :
    groups #(support x) ≤ Nat.sqrt N ∧ width #(support x) ≤ limit N := by
  have hD : #(support x) ≤ N := card_image_le.trans (by simp)
  have hg : groups #(support x) ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hD
  have hw := (bounds (pos (BlockIndex.mem x 0))).2.2.2.2.1
  exact ⟨hg,hw.trans (Nat.add_le_add_right hg 2)⟩

theorem polynomial [NeZero N] {e : ℕ} (he : 0 < e) (hm : M ≤ N^e)
    (distinct : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    five distinct M (bits N M) (radix N) (2*e) x i ↔ matchAt distinct M x i := by
  have hb := hm.trans (Nat.pow_le_pow_left (base N).le e)
  rw [← pow_mul] at hb
  exact correct (parameters N M).1 (parameters N M).2.1 (Nat.succ_pos _) (by omega)
    hb distinct x hx i

theorem cubic [NeZero N] (distinct : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < N^3) (i : Fin N) :
    five distinct (N^3) (bits N (N^3)) (radix N) 6 x i ↔ matchAt distinct (N^3) x i :=
  polynomial (e:=3) (by decide) le_rfl distinct x hx i

theorem quartic [NeZero N] (distinct : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < N^4) (i : Fin N) :
    five distinct (N^4) (bits N (N^4)) (radix N) 8 x i ↔ matchAt distinct (N^4) x i :=
  polynomial (e:=4) (by decide) le_rfl distinct x hx i

end SparseAlgorithm
