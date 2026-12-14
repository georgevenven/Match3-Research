import PortStage
import FiveLimits
import RankCenter

/-! Integer-valued reads inside the common padded matrix layer. -/
noncomputable section
namespace PortGather
open PortWord PortStage FourierLayer RankInit

variable {N L B W : ℕ} {X Y A C : Type}

def ports (L : ℕ) (a k : A → ℕ) (v : A → Bool) (u : A → C → ℕ) :
    Family A (Fin 3) C := fun h =>
  ⟨ExactGather.Q L (a h),ExactGather.K (k h) (v h),fun c => u h c⟩

theorem bounded (hl : 2 ≤ L) (a k : A → ℕ) (v : A → Bool) (u : A → C → ℕ)
    (h : A) (ha : a h ≤ 2^L) (hk : k h ≤ 2^L) (hu : ∀ c, u h c ≤ 2^L) :
    Good L (ports L a k v u h) :=
  ⟨gatherQ hl ha,gatherK hl hk _,fun c => (small_nat hl (hu c)).2⟩

theorem eq [Fintype A] [DecidableEq A] [Fintype C] (mode : Mode) (L : ℕ)
    (a k : Fin N → A → ℕ) (v : Fin N → A → Bool) (u : Fin N → A → C → ℕ) :
    pass mode L (fun j => ports L (a j) (k j) (v j) (u j)) = MeanOps.matrix mode L a k v u := by
  funext i ⟨h,c⟩
  rw [MeanOps.realize]
  rfl

variable [Fintype A] [DecidableEq A]

def wire (hh : Fintype.card A ≤ 192*(L+1)) (hw : W ≤ B+3)
    (enc : X → A → FiveWire.Port W) (dec : FiveWire.Reply A W → Y) : Stage L B X Y :=
  rect (PortPad.place (by simpa only [H,Fintype.card_fin] using hh)
    (by simp [J]) (by rw [FiveWire.card]; simp only [O,Fintype.card_fin]; omega))
    (fun x => ports L (fun h => (enc x h).query) (fun h => (enc x h).key)
      (fun h => (enc x h).live) (fun h => (enc x h).value)) dec

theorem wire_eq (mode : Mode) (hl : 2 ≤ L) (hh : Fintype.card A ≤ 192*(L+1)) (hw : W ≤ B+3)
    (enc : X → A → FiveWire.Port W) (dec : FiveWire.Reply A W → Y) (x : Fin N → X)
    (hx : ∀ i h, FiveAlphabet.small L (enc (x i) h)) :
    eval mode (wire hh hw enc dec) x = dec ∘ FiveWire.layer mode L enc x := by
  unfold wire
  rw [rect_eq mode _ _ _ x (fun i h => bounded hl _ _ _ _ h (hx i h).1 (hx i h).2.1 (hx i h).2.2)]
  exact congrArg (fun y => dec ∘ y) (eq mode L _ _ _ _)

def one (N L B : ℕ) : Stage L B ℕ SparseRank.Input :=
  wire (by simp [FiveRank.Head]) (by omega : 2 ≤ B+3)
    (fun a => FiveRank.enc N 2 L 2 ⟨a,0⟩) (FiveRank.one N 2)

def two (N L B : ℕ) : Stage L B SparseRank.Input Entry :=
  wire (by simp [FiveRank.Head]) (by omega : 2 ≤ B+3)
    (FiveRank.enc N 2 L 2) (fun y =>
      let s := FiveRank.two N 2 y
      ⟨s.tok,(FiveRank.one N 2 y).copies,s.r,s.D⟩)

def entries (x : Fin N → ℕ) := fun i => entry x (x i)

theorem init (mode : Mode) (B : ℕ) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < 2^L) :
    eval mode (two N L B) (eval mode (one N L B) x) = entries x := by
  have ho : eval mode (one N L B) x = RankInit.first mode L x := by
    unfold one
    rw [wire_eq mode hl _ _ _ _ x (fun i h => FiveLimits.radix hn 2 L 2 ⟨x i,0⟩ (hx i).le h)]
    rfl
  have hs (i : Fin N) : (RankInit.first mode L x i).tok ≤ 2^L := by
    rw [RankInit.first_eq,MeanRank.first_eq mode hl (by omega : N ≤ 2^L)
      (by decide : 0 < 2) x hx (fun j => (hx j).le)]
    exact (hx i).le
  rw [ho]
  unfold two
  rw [wire_eq mode hl _ _ _ _ _ (fun i h => FiveLimits.radix hn 2 L 2 _ (hs i) h)]
  exact funext (RankInit.correct mode hl hn x hx)

def center (L B : ℕ) : Stage L B Entry RankCenter.Row :=
  rect (PortPad.place (by simp [H]; omega) (by simp [J]) (by simp [O]))
    (fun s => ports L (fun b : Bool => if b then 0 else s.address) (fun _ => s.address)
      (fun _ => true) (fun _ => RankCenter.pack ⟨s,0⟩))
    (fun y => RankCenter.unpack fun k =>
      if k = 4 then MeanOps.nearest (y (true,0)) else MeanOps.nearest (y (false,k)))

theorem center_eq (mode : Mode) (B : ℕ) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) :
    eval mode (center L B) (entries x) = RankCenter.run mode L (entries x) := by
  have hs i := RankCenter.bounded x hn hx i 0 (Nat.zero_le _)
  have ha i : (entries x i).address ≤ 2^L := hs i 2
  unfold center
  rw [rect_eq mode]
  · funext i
    have he := congrFun (eq mode L (fun j (b : Bool) => if b then 0 else (entries x j).address)
      (fun j _ => (entries x j).address) (fun _ _ => true)
      (fun j _ => RankCenter.pack ⟨entries x j,0⟩)) i
    simp only [Function.comp_apply,Function.comp_def,RankCenter.run]
    rw [he]
  · intro i h
    exact bounded hl _ _ _ _ h (by split <;> [exact Nat.zero_le _; exact ha i])
      (ha i) (hs i)

end PortGather
