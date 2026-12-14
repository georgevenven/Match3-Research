import HistogramRead
import RectTrace
import PortGather
import PalettePrime
import CountStage

/-! An exact one-layer upper bound at a prescribed diversity. -/
noncomputable section
namespace HistogramModel
open PortWord PortMatrix FourierLayer Finset HistogramGap CountOracle
variable {N M D L K p : ℕ}

abbrev F (K : ℕ) := Col Bool (Fin 3) (PaletteLayer.Col K)

def label (a : ℕ) : Bool → ℕ
  | false => 0
  | true => a

def payload (p K a : ℕ) : Bool → PaletteLayer.Col K → ℕ
  | false, some t => ((a : ZMod p)^t.val).val
  | true, none => a
  | _, _ => 0

def wire (L p K a : ℕ) : Family Bool (Fin 3) (PaletteLayer.Col K) :=
  PortGather.ports L (label a) (label a) (fun _ => true) (payload p K a)

def net (d : Bool) (N M D L p : ℕ) : PosFree.Model (F (size N M D)) Bool :=
  ⟨row ∘ wire L p (size N M D),[block id], HistogramRead.get d N M D p ∘ PortMatrix.take⟩

theorem output (mode : Mode) (d : Bool) (x : Fin N → ℕ) (i : Fin N) :
    PosFree.output (prim L mode) (net d N M D L p) x i =
    HistogramRead.get d N M D p (PaletteLayer.run mode L p (size N M D) x x i) := by
  change HistogramRead.get d N M D p (PortMatrix.take (PosFree.raw (prim L mode)
    (block id) (row ∘ (wire L p (size N M D) ∘ x)) i)) = _
  rw [realize]
  have he : pass mode L (wire L p (size N M D) ∘ x) =
      PaletteLayer.run mode L p (size N M D) x x := by
    refine (PortGather.eq mode L (label ∘ x) (label ∘ x) (fun _ _ => true)
      (payload p (size N M D) ∘ x)).trans ?_
    unfold PaletteLayer.run
    congr 1
  rw [he]

theorem label_le {a : ℕ} (ha : a ≤ 2^L) (h : Bool) : label a h ≤ 2^L := by
  cases h
  · exact Nat.zero_le _
  exact ha

theorem allTrace [NeZero N] [NeZero p] (mode : Mode) (K : ℕ) (read : PosFree.Row (F K) → ℕ)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hp : p ≤ 2^L) :
    TraceWords.Fits (PortAlphabet.words L) (prim L mode)
      (⟨row ∘ wire L p K,[block id],read⟩ : PosFree.Model (F K) Bool) N M := by
  intro x hx
  let w := wire L p K ∘ x
  have hz i := (hx i).le.trans hm
  have hw (i) (h) : Good L (w i h) := by
    refine PortGather.bounded hl (label (x i)) (label (x i)) (fun _ => true)
      (payload p K (x i)) h (label_le (hz i) _) (label_le (hz i) _) ?_
    rintro (_|t) <;> cases h <;> simp only [payload]
    · exact Nat.zero_le _
    · exact hz _
    · exact (ZMod.val_lt _).le.trans hp
    · exact Nat.zero_le _
  have hh (i j : Fin N) (h : Bool) : dot (w i h) (w j h) ∈ PortAlphabet.words L := by
    obtain ⟨z,hz',he⟩ := GatherWords.sum hl (label_le (hz i) h) (label_le (hz j) h) true univ
    apply PortAlphabet.scalar (int_grid L ⟨z,he⟩)
    rw [he]
    refine le_trans ?_ (PortAlphabet.pow hl (by decide : 22 ≤ 192))
    rw [base,← pow_mul,mul_comm L]
    exact_mod_cast hz'
  have hb := RectTrace.block_ok mode hl hn id w hw hh
  exact ⟨RectTrace.input_mem hl w hw,hb,hb.sum⟩

theorem trace [NeZero N] [NeZero p] (mode : Mode) (d : Bool)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hp : p ≤ 2^L) :
    TraceWords.Fits (PortAlphabet.words L) (prim L mode) (net d N M D L p) N M :=
  allTrace mode _ _ hl hn hm hp

theorem budget (d : Bool) (N M D L p : ℕ) :
    PosFree.cost (net d N M D L p) (768*L) = (4*size N M D + 14)*(768*L)*2 := by
  simp only [PosFree.cost,net,F,Col,Side,PaletteLayer.Col,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_option,Fintype.card_bool,Fintype.card_fin,List.length_cons,List.length_nil]
  ring

theorem upper (N M D : ℕ) [NeZero N] (d : Bool) :
    let L := CountStage.bitsFor N M
    ∃ p, p.Prime ∧ p ≤ 2^L ∧
      let T := net d N M D L p
      T.blocks.length = 1 ∧
      PosFree.cost T (768*L) = (4*size N M D + 14)*(768*L)*2 ∧
      #(PortAlphabet.words L) ≤ 2^(768*L) ∧
      ∀ mode : Mode, TraceWords.Fits (PortAlphabet.words L) (prim L mode) T N M ∧
      ∀ (x : Fin N → ℕ), (∀ i, x i < M) → #(Multiplicity.support x) = D →
        PosFree.output (prim L mode) T x = spec (policy d) M x := by
  obtain ⟨h0,hn,hm⟩ := SparseAlgorithm.parameters N M
  obtain ⟨p,hp,ht,hL⟩ := PalettePrime.choose h0
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hl,hN,hM,_⟩ := CountStage.parameters N M
  refine ⟨p,hp,hL,rfl,budget ..,(PortAlphabet.size _).trans
    (Nat.pow_le_pow_right (by decide) (by omega)),fun mode =>
    ⟨trace mode d hl (by omega) hM hL,?_⟩⟩
  intro x hx hd
  funext i
  rw [output]
  exact HistogramRead.correct mode d (hn.trans_lt ht) (hm.trans ht.le) hl hL _ hx hd _

end HistogramModel
