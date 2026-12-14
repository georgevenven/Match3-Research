import HistogramLower
import DiversityModel

/-! The wide one-layer comparison class contains the actual output-
rounded matrix model with one block, including its arbitrary readout. -/
noncomputable section
namespace HistogramMatrix
open PosFree Finset CountOracle HistogramGap SparseLayer
variable {N M D L p : ℕ} [NeZero N] [NeZero M] {F H : Type} [Fintype F] [Fintype H]

def asLayer (N M L : ℕ) (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ) :
    HistogramLower.Layer N M (Fintype.card H) (Fintype.card F) where
  score h _ z := PosFree.score a ((Fintype.equivFin H).symm h) (e 0) (e z.val)
  value h c _ z := project (e z.val)
    (a.V ((Fintype.equivFin H).symm h) ((Fintype.equivFin F).symm c))
  quant _ _ := Grid.q (PortWord.base L)
  mono _ _ := RealLower.monotone (by unfold PortWord.base; positivity)
  out y := read (a.act fun c => ∑ h : H, y (Fintype.equivFin H h) (Fintype.equivFin F c))

omit [NeZero M] in
theorem coord_eq (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ)
    (x : Fin N → ZMod M) (hx : x 0 = 0) (h : Fin (Fintype.card H)) (c : Fin (Fintype.card F)) :
    HistogramLower.coord (asLayer N M L e a read) x h c =
    PosFree.coord (outputGrid (PortWord.base L)) a (e ∘ ZMod.val ∘ x) 0
      ((Fintype.equivFin H).symm h) ((Fintype.equivFin F).symm c) := by
  simp only [HistogramLower.coord,asLayer,RealLower.mean,PosFree.coord,outputGrid,exactMean,
    Function.comp_apply,hx,ZMod.val_zero]

omit [NeZero M] in
theorem output_eq (L : ℕ) (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ)
    (x : Fin N → ZMod M) (hx : x 0 = 0) :
    let T := asLayer N M L e a read
    T.out (HistogramLower.coord T x) =
      PosFree.output (outputGrid (PortWord.base L)) ⟨e,[a],read⟩ (ZMod.val ∘ x) 0 := by
  change read (a.act fun c => ∑ h : H, HistogramLower.coord (asLayer N M L e a read) x
    (Fintype.equivFin H h) (Fintype.equivFin F c)) = _
  simp_rw [coord_eq e a read x hx,Equiv.symm_apply_apply]
  rfl

def solves (N M D L : ℕ) (d : Bool) (T : Model F H) :=
  ∀ x : Fin N → ℕ, (∀ j, x j < M) → #(Multiplicity.support x) = D →
    PosFree.output (outputGrid (PortWord.base L)) T x = spec (policy d) M x

theorem lower (hd : 1 ≤ D) (hn : D ≤ N) (hm : D ≤ M) (d : Bool)
    (T : Model F H) (h1 : T.blocks.length = 1) (S : Finset ℝ)
    (hp : #S ≤ 2^p) (ht : TraceWords.Fits S (outputGrid (PortWord.base L)) T N M)
    (hc : solves N M D L d T) :
    size N M D ≤ 1536 * cost T p + 6 := by
  rcases T with ⟨e,blocks,read⟩
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show blocks.length = 1 from h1)
  have hb : HistogramLower.budget D p (asLayer N M L e a read) := by
    intro h o
    refine ⟨S,hp,?_⟩
    intro x hx
    rw [coord_eq _ _ _ _ hx.1]
    have he := ht (ZMod.val ∘ x) (fun _ => ZMod.val_lt _)
    exact he.2.1.head _ _ _
  have hs : HistogramLower.correct D d (asLayer N M L e a read) := by
    intro x hx
    rw [output_eq _ _ _ _ _ hx.1]
    exact congrFun (hc (ZMod.val ∘ x) (fun _ => ZMod.val_lt _) hx.2) 0
  have hl := HistogramLower.lower hd hn hm d _ hb hs
  rw [cost,h1,mul_one,mul_comm _ (Fintype.card H),← mul_assoc (Fintype.card H) (Fintype.card F) p]
  exact hl

theorem sandwich (hd : 1 ≤ D) (hn : D ≤ N) (hm : D ≤ M) (d : Bool) :
    let L := CountStage.bitsFor N M
    let K := size N M D
    (∃ T : Model (HistogramModel.F K) Bool, T.blocks.length = 1 ∧
      cost T (768*L) = (4*K + 14)*(768*L)*2 ∧
      #(PortAlphabet.words L) ≤ 2^(768*L) ∧
      TraceWords.Fits (PortAlphabet.words L) (outputGrid (PortWord.base L)) T N M ∧
      solves N M D L d T) ∧
    ∀ {J G : Type} [Fintype J] [Fintype G] (l p : ℕ) (T : Model J G), T.blocks.length = 1 →
      ∀ S : Finset ℝ, #S ≤ 2^p → TraceWords.Fits S (outputGrid (PortWord.base l)) T N M →
      solves N M D l d T → K ≤ 1536 * cost T p + 6 := by
  obtain ⟨q,_,_,hl,hw,ha,hok⟩ := HistogramModel.upper N M D d
  obtain ⟨ht,hc⟩ := hok .boundary
  refine ⟨⟨_,hl,hw,ha,ht,hc⟩,?_⟩
  intro J G _ _ l p T hT S hp' hS hc'
  exact lower hd hn hm d T hT S hp' hS hc'

end HistogramMatrix
