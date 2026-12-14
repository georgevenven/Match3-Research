import RankReadout
import ReplicateDiagonal

/-! Centering ensures zero-score reference rows. Correct the target by
the shift of all witnesses. Two linear jobs account for the diagonals. -/
noncomputable section
namespace RankJobs
open Finset RankCenter RankFourier FourierLayer CountOracle ReplicateDiagonal Multiplicity

abbrev Job := Fin 3
def squared (l : Job) := decide (l=0)
def source (M : ℕ) (l : Job) (s : Row) : ZMod M :=
  let v := (s.info.value : ZMod M) - s.base
  if l=2 then v+v else v
def target (M : ℕ) (l : Job) (s : Row) : ZMod M :=
  let v := (s.info.value : ZMod M)
  let a := (s.base : ZMod M)
  if l=1 then v+v+a else v+a+a

def join (d : Bool) (M : ℕ) (v : ℕ) (f : Job → ℕ) :=
  if d then f 0 + 2*(if (v+v+v)%M=0 then 1 else 0) - (f 1*2+f 2)
  else f 0

variable {N M B L : ℕ} {R : ℝ}

theorem zero (M : ℕ) (x : Fin N → ℕ) (l : Job) (i : Fin N) (h : x i = center x) :
    (source M l ∘ row x) i = 0 := by simp [source,row,RankInit.entry,h]

def answer (M : ℕ) (x : Fin N → ℕ) (i : Fin N) (l : Job) : ℕ :=
  if l=0 then spec (policy false) M x i else
    if l=1 then ∑ j, if (x i+x i+x j)%M=0 then 1 else 0
    else ∑ j, if (x i+x j+x j)%M=0 then 1 else 0

theorem joins (d : Bool) (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    join d M (x i) (answer M x i) = spec (policy d) M x i := by
  cases d
  · rfl
  · change spec (policy false) M x i + 2 * selfHit M x i - diag M x i = _
    rw [← ReplicateDiagonal.split,Nat.add_sub_cancel]

variable [NeZero M]
theorem pair (u : ZMod M) (z : Fin N → ZMod M) :
    Match3.readout (poly true z) u =
      ((∑ j, ∑ k, if u + z j + z k = 0 then 1 else 0 : ℕ) : ℂ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout,div_eq_iff hm]
  simp only [poly,act,if_true,Match3.spectrum]
  push_cast
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [← AddChar.map_add_eq_mul,← add_mul,← add_assoc,Match3.character_sum]
  rw [add_right_comm u (z k) (z j)]
  split <;> simp

theorem single (u : ZMod M) (z : Fin N → ZMod M) :
    Match3.readout (poly false z) u =
      ((∑ j, if u + z j = 0 then 1 else 0 : ℕ) : ℂ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout,div_eq_iff hm]
  simp only [poly,act,Bool.false_eq_true,ite_false,Match3.spectrum]
  push_cast
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [← AddChar.map_add_eq_mul,← add_mul,Match3.character_sum]
  split <;> simp

theorem identity (x : Fin N → ℕ) (i : Fin N) (l : Job) :
    Match3.readout (poly (squared l) (source M l ∘ row x)) (target M l (row x i)) =
      (answer M x i l:ℂ) := by
  have ha (v w b c : ZMod M) : w + v + b + (c-v) = w+b+c := by ring
  fin_cases l
  · erw [show squared 0 = true by rfl,pair]
    simp [answer,source,target,row,RankInit.entry,spec,qty,CountOracle.add,policy,ha]
    simp only [← Nat.cast_add,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  · erw [show squared 1 = false by rfl,single]
    simp [answer,source,target,row,RankInit.entry]
    simp only [← Nat.cast_add,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  · erw [show squared 2 = false by rfl,single]
    simp [answer,source,target,row,RankInit.entry]
    have hc (w b v : ZMod M) : w+v+v+((b-v)+(b-v)) = w+b+b := by ring
    simp only [hc]
    simp only [← Nat.cast_add,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]

def result (mode : Mode) (R : ℝ) (M L B : ℕ) [NeZero M] (x : Fin N → ℕ) (i : Fin N) (l : Job) :=
  MeanOps.nearest (RankReadout.run mode R L B x (squared l) (source M l ∘ row x)
    (target M l (row x i))).re

theorem correct [NeZero N] (mode : Mode) (h : Fits N M L B R) (x : Fin N → ℕ)
    (hm : M ≤ B*#(support x)) (i : Fin N) :
    result mode R M L B x i = answer M x i := by
  funext l
  exact RankReadout.recover mode h x hm (squared l) _ (zero M x l) _ _ (identity x i l)

end RankJobs

