import PortGather
import SmallCount
import CountLimits

/-! The three small-support passes, with the same physical dimensions
as the spectral branch. -/
noncomputable section
namespace PortSparse
open Finset PortStage PortGather FourierLayer SparseAlgorithm MeanCells SparseRank
open CountOracle Multiplicity

variable {N M B L W : ℕ} {A X Y : Type} [Fintype A] [DecidableEq A]

def fit (B : ℕ) (hh : Fintype.card A ≤ 192*(L+1))
    (enc : X → A → FiveWire.Port W) (dec : FiveWire.Reply A W → Y) : Stage L B X Y :=
  wire hh (le_refl (B+3)) (TrimWire.trim (B+3) enc)
    (fun y => dec fun a => y (a.1,TrimWire.choose (B+3) a.2))

theorem fit_eq (mode : Mode) (hl : 2 ≤ L) (B : ℕ) (hh : Fintype.card A ≤ 192*(L+1))
    (enc : X → A → FiveWire.Port W) (dec : FiveWire.Reply A W → Y)
    (x : Fin N → X) (hx : ∀ i h, FiveAlphabet.small L (enc (x i) h)) :
    eval mode (fit B hh enc dec) x = dec ∘ TrimWire.output (B+3) mode L enc x := by
  unfold fit
  rw [wire_eq mode hl]
  · rfl
  · exact fun i h => ⟨(hx i h).1,(hx i h).2.1,fun _ => (hx i h).2.2 _⟩

def three (N L B : ℕ) : Stage L B RankInit.Entry Work :=
  fit B (by simp; omega) (FiveThird.enc (limit N) ∘ SmallCount.state) (FiveThird.decode N)

def four (d : Bool) (N M L B : ℕ) : Stage L B Work CountLast.Packet :=
  fit B (by simp [CountFourth.Head,FiveFourth.Head,CountAux.Head,BlockChain.Lane]; omega)
    (CountFourth.enc M (limit N)) (CountFourth.decode d M N)

def five (N L B : ℕ) : Stage L B CountLast.Packet ℕ :=
  fit B (by simp [CountLast.Head,BlockChain.Lane]; omega) (CountLast.enc (limit N))
    (IntegerHistogram.decode (JobTotal.scale N) ∘ CountLast.decode)

theorem correct [NeZero N] (mode : Mode) (d : Bool) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (hb : M ≤ 2^L) (hc : N^2 * JobTotal.scale N ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hs : #(support x) ≤ B^2) :
    eval mode (five N L B) (eval mode (four d N M L B)
      (eval mode (three N L B) (entries x))) = spec (policy d) M x := by
  have hbound i := ((hx i).trans_le hb).le
  have h3 : eval mode (three N L B) (entries x) = planned x := by
    unfold three
    rw [fit_eq mode hl _ _ (FiveThird.enc (limit N) ∘ SmallCount.state) _ (entries x) (fun i h => FiveLimits.third hn x hbound (limit N) i h)]
    have he : SmallCount.third mode L B (entries x) = FiveThird.run mode L (ranked x) := by
      funext i
      exact congrArg (FiveThird.decode N)
        (TrimWire.exact mode L _ _ (SmallBank.third x hs) i)
    change SmallCount.third mode L B (entries x) = _
    rw [he,FiveThird.run_eq,MeanCells.third_eq mode hl hn x hbound]
  have h4 : eval mode (four d N M L B) (planned x) = CountFourth.packet d M L x := by
    unfold four
    rw [fit_eq mode hl _ _ _ _ _ (CountLimits.fourth hn x hbound M _),
      ← CountFourth.run_eq mode hl hn x hbound]
    funext i
    exact congrArg (CountFourth.decode d M N)
      (TrimWire.exact mode L _ _ (SmallBank.fourth M x hs) i)
  rw [h3,h4]
  unfold five
  rw [fit_eq mode hl _ _ _ _ _ (CountLimits.last hl hn hb hc d x hx _)]
  change SmallCount.last mode L B (CountFourth.packet d M L x) = _
  funext i
  rw [SmallCount.last, SmallBank.final _ _ x hs hl hn hbound _ (fun _ => rfl)]
  exact CountStage.deliver mode hl hn hb hc d x hx i

end PortSparse
