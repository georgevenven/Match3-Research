import PortGather
import PortAnchor
import RankStack

/-! Center the values once, then run the pair and both diagonal jobs
in parallel. The score vectors are shared by the B frequency offsets. -/
noncomputable section
namespace PortDense
open Finset PortStage FourierLayer RankCenter RankJobs RankStack PortAnchor Multiplicity

variable {N M L B : ℕ} {X Y : Type}

abbrev Heads (L : ℕ) := Job × AnchorMatrix.H L
abbrev Out (B : ℕ) := AnchorMatrix.O (Fin B) 5

def ports (L : ℕ) (z : Job → Bank B M) (a : Heads L) := port L (z a.1) a.2

def collect (v : PortWord.Reply (Heads L) (Out B)) : Output B L :=
  fun l h => v ((l,h.1),h.2)

def stage (L : ℕ) (p : X → Job → Bank B M) (d : Output B L → Y) : Stage L B X Y :=
  rect (PortPad.place
    (by simp [Heads,Job,AnchorMatrix.H,H]; omega)
    (by simp [AnchorMatrix.J,J]) (by simp [AnchorMatrix.O,O]; omega))
    (ports L ∘ p) (d ∘ collect)

theorem eval_eq [NeZero M] (mode : Mode) (hl : 2 ≤ L) (hm : M ≤ 2^L)
    (p : X → Job → Bank B M) (d : Output B L → Y) (x : Fin N → X)
    (hx : ∀ i j, Well L (p (x i) j)) :
    eval mode (stage L p d) x = d ∘ layer mode L (p ∘ x) := by
  unfold stage
  rw [rect_eq mode _ _ _ _ (fun i h => PortAnchor.good hl hm (hx i h.1) h.2)]
  funext i
  apply congrArg d
  funext l
  rw [lane,← PortAnchor.realize]
  rfl

variable [NeZero M]

def four (M L B : ℕ) [NeZero M] : Stage L B Row (Output B L) :=
  stage L (first M L B) id

def five (d : Bool) (M L B : ℕ) [NeZero M] : Stage L B (Output B L) ℕ :=
  stage L (second M) (finish d M)

variable [NeZero N]

omit [NeZero M] in
theorem wrap_ok (hn : N ≤ 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (i : Fin N)
    (u z : ZMod M) (v : Fin B → ℂ) (hv : ∀ c, ComplexWord L (v c)) :
    Well L (wrap (row x i) u z v) := by
  have hs := bounded x hn hx i _ (base_le x hx)
  refine ⟨hs 2,hs,?_,hv⟩
  change 0 ≤ ref (row x i) ∧ ref (row x i) ≤ 1
  have hc := RankFourier.copies x i
  unfold ref
  split
  · exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hc |>.trans (by norm_num)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem first_ok (h : RankFourier.Fits N M L B ((2:ℝ)^L))
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (i : Fin N) (l : Job) :
    Well L (first M L B (row x i) l) := by
  have hr : 4 ≤ PortWord.base L := RankFourier.four h
  apply wrap_ok h.tokens x hx i
  intro c
  exact quant ((RankMargins.unit hr (RankPacking.unit _ _)).trans (by nlinarith))

theorem second_ok (mode : Mode) (h : RankFourier.Fits N M L B ((2:ℝ)^L))
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (i : Fin N) (l : Job) :
    Well L (second M (layer mode L (first M L B ∘ row x) i) l) := by
  change Well L ((second M ∘ layer mode L (first M L B ∘ row x)) i l)
  rw [mid mode h.large h.tokens x hx B]
  apply wrap_ok h.tokens x hx i
  intro c
  exact quant (RankFourier.payload mode h x (squared l) _ (RankJobs.zero M x l) c i).2

theorem correct (mode : Mode) (d : Bool) (h : RankFourier.Fits N M L B ((2:ℝ)^L))
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (hm : M ≤ B * #(support x)) :
    eval mode (five d M L B) (eval mode (four M L B)
      (eval mode (PortGather.center L B) (PortGather.entries x))) =
        CountOracle.spec (CountOracle.policy d) M x := by
  rw [PortGather.center_eq mode B h.large h.tokens x hx]
  change eval mode _ (eval mode _ (RankCenter.run mode L (fun i => RankInit.entry x (x i)))) = _
  rw [RankCenter.correct mode h.large h.tokens x hx]
  unfold four five
  rw [eval_eq mode h.large h.symbols (first M L B) id (row x) (first_ok h x hx),Function.id_comp,
    eval_eq mode h.large h.symbols (second M) (finish d M) _ (second_ok mode h x hx)]
  exact RankStack.counting mode d h x hx hm

end PortDense
