import RankJobs
import ChannelBatch

/-! Two score-sharing matrix passes on the ranked physical rows. -/
noncomputable section
namespace RankStack
open Finset RankCenter RankFourier RankJobs FourierLayer Multiplicity AnchorMatrix
variable {N B M L : ℕ}

abbrev Bank (B M : ℕ) := Port (Fin B) M 5
abbrev Output (B L : ℕ) := Job → Reply (Fin B) L 5

def layer (mode : Mode) (L : ℕ) (x : Fin N → Job → Bank B M) (i : Fin N) : Output B L :=
  let y := ChannelBatch.run mode ((2:ℝ)^L) (Q M L) (K L) (SparseLayer.route (W L))
    (fun l j => embed L (x j l)) i
  fun l o => y (l,o)

theorem lane (mode : Mode) (L : ℕ) (x : Fin N → Job → Bank B M) (i : Fin N) (l : Job) :
    layer mode L x i l = AnchorMatrix.run mode L (fun j => x j l) i := by
  funext o
  exact ChannelBatch.realize mode _ (Q M L) (K L) (SparseLayer.route (W L))
    (fun l j => embed L (x j l)) i l o

def wrap (s : Row) (u z : ZMod M) (v : Fin B → ℂ) : Bank B M :=
  ⟨u,z,ref s,v,s.info.address,pack s⟩

def state (y : Output B L) :=
  unpack (fun k => MeanOps.nearest (y 0 (none,some (.inl k))))

theorem metadata (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hx : ∀ i, x i ≤ 2^L) (w : Fin N → Job → Bank B M)
    (htag : ∀ j, (w j 0).tag = (row x j).info.address)
    (hmeta : ∀ j, (w j 0).metaData = pack (row x j)) (i : Fin N) :
    state (layer mode L w i) = row x i := by
  unfold state
  refine Eq.trans ?_ (inverse (row x i))
  apply congrArg unpack
  funext k
  rw [lane]
  haveI : NeZero N := ⟨by have := i.isLt; omega⟩
  refine (AnchorMatrix.keep mode hl hn (fun j => w j 0) i k ?_ ?_).trans (congrFun (hmeta i) k)
  · intro j
    rw [hmeta]
    exact bounded x hn hx j _ (base_le x hx) k
  · intro j he
    rw [htag,htag] at he
    rw [hmeta,hmeta,RankCenter.same x _ _ he]

variable [NeZero M]

def first (M L B : ℕ) [NeZero M] (s : Row) (l : Job) : Bank B M :=
  wrap s s.info.address (source M l s) (signal ((2:ℝ)^L) (source M l s) s)

def second (M : ℕ) (y : Output B L) (l : Job) : Bank B M :=
  let s := state y
  wrap s (target M l s) s.info.address
    (fun c => send M ((2:ℝ)^L) (squared l) s c (decode (y l) c))

def read (M : ℕ) [NeZero M] (y : Output B L) (l : Job) :=
  let s := state y
  MeanOps.nearest (RankReadout.finish ((2:ℝ)^L) s.info.size (target M l s) (decode (y l))).re

def finish (d : Bool) (M : ℕ) [NeZero M] (y : Output B L) :=
  RankJobs.join d M (state y).info.value (read M y)

def run (mode : Mode) (d : Bool) (M L B : ℕ) [NeZero M] (s : Fin N → Row) :=
  let y := layer mode L (first M L B ∘ s)
  let v := layer mode L (second M ∘ y)
  finish d M ∘ v

def ready (mode : Mode) (L B : ℕ) (x : Fin N → ℕ) (i : Fin N) (l : Job) : Bank B M :=
  let s := row x i
  wrap s (target M l s) s.info.address
    (pending mode ((2:ℝ)^L) L x (squared l) (source M l ∘ row x) · i)

theorem mid (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (B : ℕ) :
    second M ∘ layer mode L (first M L B ∘ row x) = ready mode L B x := by
  funext i l
  rw [Function.comp_apply,second,metadata mode hl hn x hx _ (fun _ => rfl) (fun _ => rfl)]
  dsimp only [ready]
  congr 1
  funext c
  rw [lane,realize]
  rfl

theorem out (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (B : ℕ) (i : Fin N) :
    read M (layer mode L (ready (M:=M) mode L B x) i) = result mode ((2:ℝ)^L) M L B x i := by
  funext l
  rw [read,metadata mode hl hn x hx _ (fun _ => rfl) (fun _ => rfl),lane]
  have he := funext (AnchorMatrix.realize mode L (fun j => ready (M:=M) mode L B x j l) i)
  rw [he]
  rfl

theorem counting [NeZero N] (mode : Mode) (d : Bool) (h : Fits N M L B ((2:ℝ)^L))
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (hm : M ≤ B * #(support x)) :
    run mode d M L B (row x) = CountOracle.spec (CountOracle.policy d) M x := by
  unfold run
  dsimp only
  rw [mid mode h.large h.tokens x hx B]
  funext i
  rw [Function.comp_apply,finish,metadata mode h.large h.tokens x hx _ (fun _ => rfl) (fun _ => rfl),
    out mode h.large h.tokens x hx B,RankJobs.correct mode h x hm]
  exact joins _ _ _ _

end RankStack
