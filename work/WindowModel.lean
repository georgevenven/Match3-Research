import HistogramWindow

/-! A single simultaneous one-layer upper bound and its worst case
over all inputs whose diversity lies in the given interval. -/
noncomputable section
namespace WindowModel
open HistogramWindow
open HistogramModel (F wire label payload)
open PortWord PortMatrix FourierLayer CountOracle Finset Multiplicity
variable {N M A Z L p : ℕ}

def net (d : Bool) (N M A Z L p : ℕ) : PosFree.Model (F (budget N M A Z)) Bool :=
  ⟨row ∘ wire L p (budget N M A Z),[block id],read N M A Z p d ∘ PortMatrix.take⟩

theorem output (mode : Mode) (d : Bool) (x : Fin N → ℕ) (i : Fin N) :
    PosFree.output (prim L mode) (net d N M A Z L p) x i =
    read N M A Z p d (PaletteLayer.run mode L p (budget N M A Z) x x i) := by
  change read N M A Z p d (PortMatrix.take (PosFree.raw (prim L mode)
    (block id) (row ∘ (wire L p (budget N M A Z) ∘ x)) i)) = _
  rw [realize]
  have he : pass mode L (wire L p (budget N M A Z) ∘ x) =
      PaletteLayer.run mode L p (budget N M A Z) x x := by
    refine (PortGather.eq mode L (label ∘ x) (label ∘ x) (fun _ _ => true)
      (payload p (budget N M A Z) ∘ x)).trans ?_
    unfold PaletteLayer.run
    congr 1
  rw [he]

theorem count [Fact p.Prime] (mode : Mode) (d : Bool) (hn : N < p) (hm : M ≤ p)
    (hl : 2 ≤ L) (hp : p ≤ 2^L) (x : Fin N → ℕ) (hx : allowed M A Z x) :
    PosFree.output (prim L mode) (net d N M A Z L p) x = spec (policy d) M x := by
  funext i
  rw [output]
  obtain ⟨ht,hs⟩ := PaletteLayer.correct mode hl (hn.le.trans hp) hp (budget N M A Z) x x
    (fun j => (hx.1 j).le.trans (hm.trans hp)) i
  obtain ⟨he,hv⟩ := HistogramWindow.unique hn hm x hx
  simp only [HistogramWindow.read,ht,hs,he,hv]
  exact ValuePairs.counts d M x i

theorem upper (N M A Z : ℕ) [NeZero N] (d : Bool) :
    let L := CountStage.bitsFor N M
    let K := budget N M A Z
    ∃ p, p.Prime ∧ p ≤ 2^L ∧
      let T := net d N M A Z L p
      T.blocks.length = 1 ∧
      PosFree.cost T (768*L) = (4*K + 14)*(768*L)*2 ∧
      #(PortAlphabet.words L) ≤ 2^(768*L) ∧
      ∀ mode : Mode, TraceWords.Fits (PortAlphabet.words L) (prim L mode) T N M ∧
      ∀ (x : Fin N → ℕ), allowed M A Z x → PosFree.output (prim L mode) T x =
        spec (policy d) M x := by
  obtain ⟨h0,hn,hm⟩ := SparseAlgorithm.parameters N M
  obtain ⟨p,hp,ht,hL⟩ := PalettePrime.choose h0
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hl,hN,hM,_⟩ := CountStage.parameters N M
  refine ⟨p,hp,hL,rfl,?_,(PortAlphabet.size _).trans
    (Nat.pow_le_pow_right (by decide) (by omega)),fun mode =>
    ⟨HistogramModel.allTrace mode _ _ hl (by omega) hM hL,
      count mode d (hn.trans_lt ht) (hm.trans ht.le) hl hL⟩⟩
  simp only [PosFree.cost,net,F,Col,Side,PaletteLayer.Col,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_option,Fintype.card_bool,Fintype.card_fin,List.length_cons,List.length_nil]
  ring

variable [NeZero N] [NeZero M] {J G : Type} [Fintype J] [Fintype G]

theorem lower (ha : 1 ≤ A) (haz : A ≤ Z) (hn : Z ≤ N) (hm : Z ≤ M) (d : Bool)
    (T : PosFree.Model J G) (h1 : T.blocks.length = 1) (S : Finset ℝ)
    (hp : #S ≤ 2^p) (ht : TraceWords.Fits S (PosFree.outputGrid (base L)) T N M)
    (hc : ∀ x : Fin N → ℕ, allowed M A Z x →
      PosFree.output (PosFree.outputGrid (base L)) T x = spec (policy d) M x) :
    peak N M A Z ≤ 1536 * PosFree.cost T p + 6 := by
  obtain ⟨D,hl,hu,he⟩ := (maximum haz hn hm).1
  rw [← he]
  exact HistogramMatrix.lower (ha.trans hl) (hu.trans hn) (hu.trans hm) d T h1 S hp ht
    (fun x hx hd => hc x ⟨hx,by omega,by omega⟩)

theorem fixed (ha : 1 ≤ A) (haz : A ≤ Z) (hn : Z ≤ N) (hm : Z ≤ M) (d : Bool)
    (R : ℝ) (e : ℕ → PosFree.Row J) (a : PosFree.Block J G) (read : PosFree.Row J → ℕ)
    (hb : ∀ D, A ≤ D → D ≤ Z → GridMatrix.safe N M D p R e a read)
    (hs : ∀ x : Fin N → ℕ, allowed M A Z x →
      PosFree.output (PosFree.fixed R) ⟨e,[a],read⟩ x = spec (policy d) M x) :
    peak N M A Z ≤
      12 * Fintype.card G * (Fintype.card J + 1) * (p + Nat.clog 2 N + 2) + 6 := by
  obtain ⟨D,hl,hu,he⟩ := (maximum haz hn hm).1
  rw [← he]
  exact GridMatrix.count (ha.trans hl) (hu.trans hn) (hu.trans hm) d R e a read
    (hb D hl hu) (fun x hx hd => hs x ⟨hx,by omega,by omega⟩)

end WindowModel
