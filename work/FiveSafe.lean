import FiveLimits
import FiveGrowth
import GatherWords

/-!
This certificate names the actual intermediate inputs at all five
layers. One finite output alphabet of scalars works across all layers,
all valid inputs and both rounding rules. The cost uses a conservative
768L-bit local arithmetic allowance. Local implementation time is not
part of this measure.
-/
noncomputable section
namespace FiveSafe
open FiveWire SparseAlgorithm SparseRank FourierLayer SparseCheck Finset
variable {N M L H : ℕ}

def within {X T : Type} [Fintype T] [DecidableEq T] (s : Finset ℝ)
    (mode : Mode) (L : ℕ) (enc : X → T → FiveWire.Port (limit N)) (x : Fin N → X) :=
  (∀ j h, FiveAlphabet.small L (enc (x j) h)) ∧ ∀ i o, layer mode L enc x i o ∈ s

def stages (s : Finset ℝ) (mode : Mode) (d : Bool) (M L A H : ℕ) (x : Fin N → ℕ) :=
  let a := FiveRank.first mode L A H x
  let b := FiveRank.second mode L A H a
  let c := FiveThird.run mode L b
  let f := FiveFourth.run mode d M L c
  within s mode L (FiveRank.enc N A H (limit N)) (fun j => ⟨x j,0⟩) ∧
  within s mode L (FiveRank.enc N A H (limit N)) a ∧
  within s mode L (FiveThird.enc (limit N)) b ∧
  within s mode L (FiveFourth.enc M (limit N)) c ∧
  within s mode L (FiveLast.enc (limit N)) f

def certified (N M H : ℕ) :=
  let L := bits N M
  FiveMatrix.heads H = 28 ∧ FiveMatrix.width N H = 28 * (3 * limit N + 45) ∧
  FiveMatrix.cost N M H = FiveGrowth.budget N M ∧
  ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧
    ∀ (mode : Mode) (d : Bool) (x : Fin N → ℕ), (∀ i, x i < M) →
      stages s mode d M L (radix N) H x ∧
      ∀ i, FiveMatrix.run mode d M L (radix N) H x i ↔ matchAt d M x i

theorem main [NeZero N] (hh : 0 < H) (hu : H ≤ 27) (hm : M ≤ radix N ^ H) :
    certified N M H := by
  let L := bits N M
  let A := radix N
  have hl : 2 ≤ L := (parameters N M).1
  have hn : N+1 ≤ 2^L := MeanFive.enough N M
  have hn' : N ≤ 2^L := by omega
  have ha : 0 < A := Nat.succ_pos _
  have hw : A ≤ limit N := by unfold A radix limit; omega
  have hb : M ≤ 2^L := (parameters N M).2.2
  obtain ⟨s,hs,h⟩ := FiveAlphabet.alphabet hl hn'
  have fit {X T : Type} [Fintype T] [DecidableEq T] (mode : Mode)
      (enc : X → T → FiveWire.Port (limit N)) (x : Fin N → X)
      (hz : ∀ j h, FiveAlphabet.small L (enc (x j) h)) : within s mode L enc x :=
    ⟨hz,h T X _ mode enc x hz⟩
  obtain ⟨h₁,h₂⟩ := FiveMatrix.dimensions N hu
  refine ⟨h₁,h₂,FiveMatrix.resource N M hu,s,hs,?_⟩
  intro mode d x hx
  have hx' (j) := ((hx j).trans_le hb).le
  have ht (j) := (hx j).trans_le hm
  refine ⟨?_,FiveMatrix.correct mode hl hn ha hw hh hm hb d x hx⟩
  change stages s mode d M L A H x
  unfold stages
  dsimp only
  have he : FiveRank.second mode L A H (FiveRank.first mode L A H x) = ranked x :=
    (FiveRank.run_eq mode L ha hw hh x).trans (MeanRank.rows_eq mode hl hn ha hh x ht hx')
  rw [he,FiveRank.first_eq mode L H ha hw,MeanRank.first_eq mode hl hn' ha x ht hx',
    FiveThird.run_eq,MeanCells.third_eq mode hl hn' x hx',
    FiveFourth.run_eq,MeanRoute.fourth_eq mode hl hn' x hx']
  exact ⟨fit _ _ _ (fun j => FiveLimits.radix hn A H _ ⟨x j,0⟩ (hx' j)),
    fit _ _ _ (fun j => FiveLimits.radix hn A H _ (counted x j) (hx' j)),
    fit _ _ _ (FiveLimits.third hn' x hx' _),fit _ _ _ (FiveLimits.fourth hn' x hx' M _),
    fit _ _ _ (FiveLimits.last hn' x hx' d M _)⟩

theorem polynomial [NeZero N] {e : ℕ} (he : 0 < e) (hu : e ≤ 13) (hm : M ≤ N^e) :
    certified N M (2*e) := by
  have h := hm.trans (Nat.pow_le_pow_left (base N).le e)
  rw [← pow_mul] at h
  exact main (by omega) (by omega) h

theorem cubic (N : ℕ) [NeZero N] : certified N (N^3) 6 :=
  polynomial (e:=3) (by decide) (by decide) le_rfl

theorem quartic (N : ℕ) [NeZero N] : certified N (N^4) 8 :=
  polynomial (e:=4) (by decide) (by decide) le_rfl

end FiveSafe
