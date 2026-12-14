import OneSided

/-!
If a pair of rows distinguishes set intersection from the empty case at the
output, then an exact-softmax first layer can merge these two rows on very
few disjoint inputs. The same suffix is applied to all rows, at any depth.
The split inputs and their output-separation property are hypotheses here.
-/
noncomputable section
namespace FirstState
open Finset PosFree DisjointCounts RealLower
open scoped Classical
variable {F H : Type} [Fintype F] [Fintype H] {n p N : ℕ}

theorem persists (P : Primitive) (As : List (Block F H)) (X : Fin N → Row F)
    (i j : Fin N) (e : X i = X j) : run P As X i = run P As X j := by
  induction As generalizing X with
  | nil => exact e
  | cons A As ih =>
    apply ih
    apply congrArg A.act
    funext o
    simp only [raw, coord, e]

def equalAt (P : Primitive) (A : Block F H) (emb : ℕ → Row F)
    (S : Finset (Fin N)) (l r : Bits n → Fin N → ℕ) (i : Bool → Fin N) :=
  univ.filter (fun z : Bits n × Bits n =>
    let Y := step P A (emb ∘ assemble S l r z.1 z.2)
    Y (i false) = Y (i true))

theorem rare [NeZero N] (A : Block F H) (As : List (Block F H))
    (emb : ℕ → Row F) (read : Row F → ℕ)
    (S : Finset (Fin N)) (l r : Bits n → Fin N → ℕ)
    (i : Bool → Fin N) (c : Bool → ℕ)
    (hc : ∀ a b z, assemble S l r a b (i z) = c z)
    (R : ℝ) (hR : 0 < R) (alphabet : Finset ℝ) (hcard : #alphabet ≤ 2^p)
    (hw : ∀ a b, TraceWords.BlockOK alphabet (outputGrid R) A (emb ∘ assemble S l r a b))
    (different : ∀ a b, meets a b →
      output (outputGrid R) ⟨emb, A::As, read⟩ (assemble S l r a b) (i false) ≠
      output (outputGrid R) ⟨emb, A::As, read⟩ (assemble S l r a b) (i true)) :
    (#(equalAt (outputGrid R) A emb S l r i))^9 ≤
      16384^n * (100^9)^(2 * Fintype.card H * Fintype.card F * p) := by
  let I := (Bool × H) × F
  let t := fun (k : I) (_j : Fin N) (x : ℕ) => score A k.1.2 (emb (c k.1.1)) (emb x)
  let v := fun (k : I) (_j : Fin N) (x : ℕ) =>
    SparseLayer.project (emb x) (A.V k.1.2 k.2)
  let y := fun (k : I) a b => mean (t k) (v k) (assemble S l r a b)
  let q := fun (_ : I) => Grid.q R
  let test := fun (w : I → ℝ) => A.act (fun o => ∑ h, w ((false,h),o)) =
    A.act (fun o => ∑ h, w ((true,h),o))
  have eq : ∀ a b k, q k (y k a b) =
      coord (outputGrid R) A (emb ∘ assemble S l r a b) (i k.1.1) k.1.2 k.2 := by
    intro a b k
    simp only [coord, outputGrid, exactMean, Function.comp_apply, hc]
    rfl
  have fit : ∀ k, RatioProtocol.Fits (y k) (q k) p := by
    intro k
    apply le_trans _ hcard
    apply card_le_card
    intro z hz
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
    rw [eq]
    exact (hw a b).head _ _ _
  obtain ⟨tree,ht⟩ := RatioProtocol.simulate y q test
    (fun k => comparable S l r (t k) (v k)) (fun _ => monotone hR) fit
  let E := equalAt (outputGrid R) A emb S l r i
  have dis : ∀ z ∈ E, ¬meets z.1 z.2 := by
    intro z hz h
    apply different z.1 z.2 h
    exact congrArg read (persists (outputGrid R) As _ _ _ (mem_filter.mp hz).2)
  have hem : ∀ a b, tree.run a b ↔ (a,b) ∈ E := by
    intro a b
    rw [ht]
    simp only [E, equalAt, mem_filter, mem_univ, true_and, eq]
    rfl
  simpa only [I, Fintype.card_prod, Fintype.card_bool] using OneSided.mass E dis tree hem

end FirstState
