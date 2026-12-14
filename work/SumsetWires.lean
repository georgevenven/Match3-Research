import DigitParallel
import SumsetBatch

/-!
Each seed and refinement uses a pointwise encoding. All encoded inputs
use a common address, obtained either from public positions or from
the injective original symbols before encoding.
-/
noncomputable section
namespace SumsetWires
open Finset Balanced FourierLayer SumsetTrial SumsetPool CountOracle

variable {N M d A B L n : ℕ}

def network [NeZero N] (mode : Mode) (g : Groups N) (e : Bool) (B M d : ℕ)
    (U : Fin n → Seed A L) (pos : Fin N → Fin N) (x : Fin N → ℕ) (i : Fin N) :=
  let Q := colors B L
  if h : 0 < Q then
    letI : NeZero Q := ⟨h.ne'⟩
    SumsetBatch.read (DigitParallel.run (Q:=Q) mode g e (DigitTheorem.bits N Q Q) pos
      (SumsetBatch.query (N*Q) M d U) x i)
  else none

def ranked [NeZero N] (mode : Mode) (g : Groups N) (e : Bool) (B M d : ℕ)
    (U : Fin n → Seed A L) (x : Fin N → ℕ) :=
  network mode g e B M d U (UniqueRank.pos mode L x) (fun i => (UniqueRank.run mode L x i).tok)

theorem realize [NeZero N] (mode : Mode) (g : Groups N) (e : Bool)
    (hl : 2 ≤ L) (hd : 0 < d) (hb : 0 < B) (hc : d*A ≤ N*B) (M : ℕ)
    (U : Fin n → Seed A L) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) :
    network mode g e B M d U pos x = SumsetTrial.run (policy e) M d x U := by
  let Q := colors B L
  have hQ : 0 < Q := by unfold Q colors; positivity
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hs : implements (N:=N) (policy e) (N*Q) (spec (policy e) (N*Q)) := fun _ _ => rfl
  funext i
  simp only [network,dif_pos (show 0 < colors B L from hQ)]
  refine Eq.trans ?_ (SumsetBatch.realize (policy e) _ hs hl hd hc U x i M)
  apply congrArg SumsetBatch.read
  funext a
  exact DigitParallel.counts mode g e pos hp _ (SumsetBatch.valid
    (Nat.mul_pos (NeZero.pos N) hQ) M d U) x i a

theorem ranked_eq [NeZero N] (mode : Mode) (g : Groups N) (e : Bool)
    (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (hm : 3*M < 2^L)
    (hd : 0 < d) (hb : 0 < B) (hc : d*A ≤ N*B) (U : Fin n → Seed A L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hi : Function.Injective x) :
    ranked mode g e B M d U x = SumsetTrial.run (policy e) M d x U := by
  have hx' : ∀ i, x i < 2^L := fun i => by have := hx i; omega
  have ht : (fun i => (UniqueRank.run mode L x i).tok) = x := by
    rw [UniqueRank.correct mode hl hn x hx' hi]
    rfl
  rw [ranked,ht]
  exact realize mode g e hl hd hb hc M U _ (UniqueRank.bijective mode hl hn x hx' hi) x

theorem sound [NeZero N] (mode : Mode) (hn : 2 ≤ N) (e : Bool)
    (hl : 2 ≤ L) (hN : N+1 ≤ 2^L) (hm : 3*M < 2^L)
    (hd : 0 < d) (hb : 0 < B) (hc : d*A ≤ N*B) (U : Fin n → Seed A L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) :
    (∀ i, network mode (halves hn) e B M d U id x i = some (spec (policy e) M x i) ∨
      network mode (halves hn) e B M d U id x i = none) ∧
    (Function.Injective x → ranked mode (halves hn) e B M d U x =
      network mode (halves hn) e B M d U id x) ∧
    (U ∉ failed (policy e) M d A L x n ↔
      ∀ i, network mode (halves hn) e B M d U id x i = some (spec (policy e) M x i)) := by
  rw [realize mode (halves hn) e hl hd hb hc M U id Function.bijective_id x]
  have h := SumsetTrial.sound hl hm (policy e) d x hx U
  exact ⟨h.1,ranked_eq mode _ e hl hN hm hd hb hc U x hx,h.2⟩

end SumsetWires
