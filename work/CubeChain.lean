import PortSparse
import PortDense
import PortNet

/-! An unconditional position-free network for a linear-size alphabet.
The same five layers solve larger alphabets under a support promise. -/
noncomputable section
namespace CubeChain
open PortStage PortNet Finset FourierLayer Multiplicity CountOracle
variable {N M B L : ℕ} [NeZero M]

def choose (B : ℕ) (s : RankInit.Entry) : RankInit.Entry ⊕ RankInit.Entry :=
  if s.size ≤ B^2 then .inl s else .inr s

def three (N L B : ℕ) :=
  PortStage.map (branch (PortSparse.three N L B) (PortGather.center L B)) (choose B) id

def four (d : Bool) (N M L B : ℕ) [NeZero M] :=
  branch (PortSparse.four d N M L B) (PortDense.four M L B)

def five (d : Bool) (N M L B : ℕ) [NeZero M] :=
  PortStage.map (branch (PortSparse.five N L B) (PortDense.five d M L B)) id (Sum.elim id id)

def net (d : Bool) (N M L B : ℕ) [NeZero M] : Chain L B ℕ ℕ :=
  .cons (single (PortGather.one N L B)) <|
  .cons (single (PortGather.two N L B)) <|
  .cons (three N L B) <| .cons (four d N M L B) <| .last (five d N M L B)

theorem safe_net (hl : 2 ≤ L) (d : Bool) :
    safe (net d N M L B) :=
  ⟨single_safe hl _,single_safe hl _,map_safe (branch_safe hl _ _) _ _,
    branch_safe hl _ _,map_safe (branch_safe hl _ _) _ _⟩

theorem depth_net (d : Bool) : depth (net d N M L B) = 5 := rfl

def Fits (M B : ℕ) (x : Fin N → ℕ) := #(support x) ≤ B^2 ∨ M ≤ B * #(support x)

omit [NeZero M] in
theorem covered (hm : M ≤ B^3) (x : Fin N → ℕ) : Fits M B x := by
  rcases le_total #(support x) (B^2) with h|h
  · exact .inl h
  · exact .inr (hm.trans (by rw [pow_succ',Nat.mul_comm B (B^2),Nat.mul_comm (B^2)]
                             exact Nat.mul_le_mul_left B h))

variable [NeZero N]

theorem correct (mode : Mode) (d : Bool) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L)
    (hm : M ≤ 2^L) (hc : N^2 * JobTotal.scale N ≤ 2^L) (hb : B ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hs : Fits M B x) :
    execute mode (net d N M L B) x = spec (policy d) M x := by
  have hr := PortGather.init mode B hl hn x (fun j => (hx j).trans_le hm)
  have hn' : N ≤ 2^L := by omega
  change run mode (five d N M L B) (run mode (four d N M L B)
    (run mode (three N L B) (eval mode (PortGather.two N L B)
      (eval mode (PortGather.one N L B) x)))) = _
  rw [hr]
  unfold five four three
  rw [apply_map,apply_map,Function.id_comp,Function.id_comp]
  by_cases h : #(support x) ≤ B^2
  · have he : choose B ∘ PortGather.entries x = Sum.inl ∘ PortGather.entries x := by
      funext i
      exact if_pos h
    rw [he,left mode hl hn',left mode hl hn',left mode hl hn',PortSparse.correct mode d hl hn' hm hc x hx h]
    rfl
  · have he : choose B ∘ PortGather.entries x = Sum.inr ∘ PortGather.entries x := by
      funext i
      exact if_neg h
    have hf : RankFourier.Fits N M L B ((2:ℝ)^L) := ⟨hl,rfl,hn',hm,hb⟩
    rw [he,right mode hl hn',right mode hl hn',right mode hl hn',
      PortDense.correct mode d hf x (fun j => ((hx j).trans_le hm).le) (Or.resolve_left hs h)]
    rfl

theorem counting (mode : Mode) (d : Bool) (hb : B ≤ M) (x : Fin N → ℕ)
    (hx : ∀ i, x i < M) (hs : Fits M B x) :
    execute mode (net d N M (CountStage.bitsFor N M) B) x = spec (policy d) M x := by
  obtain ⟨hl,hn,hm,hc⟩ := CountStage.parameters N M
  exact correct mode d hl hn hm hc (hb.trans hm) x hx hs

end CubeChain
