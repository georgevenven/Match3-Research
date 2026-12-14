import SmallBank

/-!
The sparse branch after the two rank layers. B+3, rather than the
ambient square-root width, slots suffice when the support has size ≤ B².
-/
noncomputable section
namespace SmallCount
open Finset SparseAlgorithm SparseRank Multiplicity TrimWire FourierLayer CountOracle MeanCells
variable {N M B L : ℕ}

def state (u : RankInit.Entry) : State := ⟨u.value,u.address,u.size⟩

def third (mode : Mode) (L B : ℕ) (u : Fin N → RankInit.Entry) (i : Fin N) :=
  FiveThird.decode N (output (B+3) mode L (FiveThird.enc (limit N)) (state ∘ u) i)

def fourth (mode : Mode) (d : Bool) (M L B : ℕ) (w : Fin N → Work) (i : Fin N) :=
  CountFourth.decode d M N (output (B+3) mode L (CountFourth.enc M (limit N)) w i)

def last (mode : Mode) (L B : ℕ) (w : Fin N → CountLast.Packet) (i : Fin N) :=
  IntegerHistogram.decode (JobTotal.scale N)
    (CountLast.decode (output (B+3) mode L (CountLast.enc (limit N)) w i))

def tail (mode : Mode) (d : Bool) (M L B : ℕ) (u : Fin N → RankInit.Entry) :=
  last mode L B (fourth mode d M L B (third mode L B u))

def run (mode : Mode) (d : Bool) (M L B : ℕ) (x : Fin N → ℕ) :=
  tail mode d M L B (RankInit.run mode L x)

theorem after_rank [NeZero N] (mode : Mode) (d : Bool) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (hb : M ≤ 2^L) (hc : N^2 * JobTotal.scale N ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hs : #(support x) ≤ B^2) :
    tail mode d M L B (fun i => RankInit.entry x (x i)) = spec (policy d) M x := by
  have hbound (i) := ((hx i).trans_le hb).le
  have h3 : third mode L B (fun i => RankInit.entry x (x i)) = planned x := by
    have he : third mode L B (fun i => RankInit.entry x (x i)) = FiveThird.run mode L (ranked x) := by
      funext i
      exact congrArg (FiveThird.decode N)
        (TrimWire.exact mode L _ _ (SmallBank.third x hs) i)
    rw [he,FiveThird.run_eq,MeanCells.third_eq mode hl hn x hbound]
  have h4 : fourth mode d M L B (planned x) = CountFourth.packet d M L x := by
    rw [← CountFourth.run_eq mode hl hn x hbound]
    funext i
    exact congrArg (CountFourth.decode d M N)
      (TrimWire.exact mode L _ _ (SmallBank.fourth M x hs) i)
  rw [tail,h3,h4]
  funext i
  rw [last, SmallBank.final _ _ x hs hl hn hbound _ (fun _ => rfl)]
  exact CountStage.deliver mode hl hn hb hc d x hx i

theorem exact [NeZero N] (mode : Mode) (d : Bool) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L)
    (hb : M ≤ 2^L) (hc : N^2 * JobTotal.scale N ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hs : #(support x) ≤ B^2) :
    run mode d M L B x = spec (policy d) M x := by
  rw [run,funext (RankInit.correct mode hl hn x (fun i => (hx i).trans_le hb))]
  exact after_rank mode d hl (by omega) hb hc x hx hs

theorem cube [NeZero N] (mode : Mode) (d : Bool) (x : Fin N → ℕ)
    (hx : ∀ i, x i < M) (hs : #(support x) ≤ B^2) (h : B^3 ≤ N) :
    run mode d M (CountStage.bitsFor N M) B x = spec (policy d) M x ∧ B^3 ≤ N := by
  obtain ⟨hl,hn,hb,hc⟩ := CountStage.parameters N M
  exact ⟨exact mode d hl hn hb hc x hx hs,h⟩

end SmallCount
