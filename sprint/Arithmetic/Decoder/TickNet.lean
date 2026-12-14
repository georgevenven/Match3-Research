import TickGate
import Promise

/-!
One head, six coordinates, two layers and shared weights. The first block
is unchanged. On every row of the promise the last coordinate read is
exactly a bit times one grid tick. A single affine map gives the answer.
-/
noncomputable section
namespace Arithmetic.TickGate
open ArithmeticCycle PosFree SparseLayer BucketNet CycleNet Finset
open scoped Classical
variable {n l L : ℕ} {g R : ℝ} {P : Primitive}

def payload (R : ℝ) := 3 / R^192

def finish (R g : ℝ) : Block F Unit where
  Q _ := ![![-g,-g,0,0,0,0],select 2 (-g),0,0,0,0]
  K _ := ![select 2 1,select 3 1,0,0,0,0]
  V _ := ![![payload R,payload R,-payload R,-payload R,0,0],0,0,0,0,0]
  act y := y

def affineAnswer (R : ℝ) (u : Vec) : ℝ := 1 - R^192 * u 0

def network (labels : Labels) (n L : ℕ) (g : ℝ) : Model F Unit where
  embed := enc labels
  blocks := [first (BucketNet.gap L) (cut n), finish ((2:ℝ)^L) g]
  read u := ⌊affineAnswer ((2:ℝ)^L) u⌋₊

theorem size (labels : Labels) (n L p : ℕ) (g : ℝ) :
    cost (network labels n L g) p = 12*p := by
  simp [cost,network,F]
  ring

theorem six (f : F → ℝ) : (∑ i, f i) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp [F,Fin.sum_univ_succ]

theorem pj_zero (x : Vec) : project x (0 : Vec) = 0 := project_zero x

theorem query_const (m t : Prop) (g : ℝ) :
    project (flags m t) ![-g,-g,0,0,0,0] = -g := by
  rw [project,six]
  by_cases hm : m <;> simp [flags,bit,hm]

theorem probe_value (m t : Prop) (R : ℝ) :
    project (flags m t) ![payload R,payload R,-payload R,-payload R,0,0] =
      if t then payload R else 0 := by
  rw [project,six]
  by_cases hm : m <;> by_cases ht : t <;> simp [flags,bit,hm,ht]

theorem probe_score (m t m' t' : Prop) (g R : ℝ) :
    score (finish R g) () (flags m t) (flags m' t') =
      if t' ∨ ((m ∨ t) ∧ m') then 0 else -g := by
  rw [score,six]
  simp [finish,pj_zero,query_const]
  by_cases hm : m <;> by_cases ht : t <;> by_cases hm' : m' <;> by_cases ht' : t' <;>
    simp [flags,bit,hm,ht,hm',ht']

def Hit (m t : Fin n → Prop) (i : Fin n) := m i ∨ (t i ∧ ∃ j, m j)

theorem signed_read (hn : 10 ≤ n) (hL : 2 ≤ L) (hnL : n ≤ 2^L)
    (hP : EitherGrid P L) (hg : Calibrated n g)
    (m t : Fin n → Prop) (a i : Fin n) (ha : ∀ j, t j ↔ j = a) (hclear : ¬m a) :
    (step P (finish ((2:ℝ)^L) g) (fun j => flags (m j) (t j)) i) 0 =
      if Hit m t i then 0 else 1/((2:ℝ)^L)^192 := by
  let A := univ.filter fun j => t j ∨ ((m i ∨ t i) ∧ m j)
  have hA : a ∈ A := mem_filter.mpr ⟨mem_univ _,Or.inl ((ha a).mpr rfl)⟩
  have hhit : (∃ j ∈ A, j ≠ a) ↔ Hit m t i := by
    constructor
    · rintro ⟨j,hj,hne⟩
      rcases (mem_filter.mp hj).2 with ht|⟨(hi|hi),hm⟩
      · exact False.elim (hne ((ha j).mp ht))
      · exact Or.inl hi
      · exact Or.inr ⟨hi,j,hm⟩
    · rintro (hi|⟨hi,j,hm⟩)
      · exact ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨Or.inl hi,hi⟩⟩,
          fun e => hclear (e ▸ hi)⟩
      · exact ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨Or.inr hi,hm⟩⟩,
          fun e => hclear (e ▸ hm)⟩
  let R := (2:ℝ)^L
  have he (j : Fin n) : score (finish R g) () (flags (m i) (t i))
      (flags (m j) (t j)) = logit A g j := by simp [probe_score,logit,A]
  have hv (j : Fin n) : project (flags (m j) (t j)) ((finish R g).V () 0) = mark a R j := by
    change project _ ![payload R,payload R,-payload R,-payload R,0,0] = _
    rw [probe_value]
    simp only [ha,mark,payload]
  change raw P (finish R g) (fun j => flags (m j) (t j)) i 0 = _
  rw [raw,Fintype.sum_unique]
  unfold coord
  simp_rw [he,hv]
  rw [probe hn hL hnL hP hg A a hA]
  simp only [hhit]

theorem affine_on_labels {x : Fin n → ℕ} {B : Labels}
    (hn : 10 ≤ n) (hL : 2 ≤ L) (hnL : n ≤ 2^L) (hP : EitherGrid P L)
    (hg : Calibrated n g) (a i : Fin n)
    (ha : ∀ j, Seen B x j 2 ↔ j = a) (hclear : ¬Mixed B x a) :
    let T := network B n L g
    affineAnswer ((2:ℝ)^L) (run P T.blocks (T.embed ∘ x) i) =
      if Answer B x i then 1 else 0 := by
  have hp : Detects P n (BucketNet.gap L) (cut n) := by
    rcases hP with rfl|rfl
    · exact detects_fixed hL hnL
    · exact detects_outputGrid hL hnL
  have h0 : 0 ≤ BucketNet.gap L := by unfold BucketNet.gap; positivity
  dsimp only [affineAnswer,network,run]
  rw [first_step _ _ _ _ _ h0 hp]
  let m := Mixed B x
  let t := fun j => Seen B x j 2
  rw [signed_read hn hL hnL hP hg m t a i ha hclear]
  change (1:ℝ) - _ * (if Answer B x i then _ else _) = _
  by_cases h : Answer B x i
  · simp [h]
  · rw [if_neg h,if_neg h,mul_one_div_cancel (by positivity),sub_self]

def cycle (n l L : ℕ) (g : ℝ) := network (table n l) (N n l) L g

theorem affine_all_rows (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (hP : EitherGrid P L)
    (hg : Calibrated (N n l) g) (X Y Z : Fin n → Bool) (strict : Bool)
    (i : Fin (N n l)) :
    let T := cycle n l L g
    affineAnswer ((2:ℝ)^L) (run P T.blocks (T.embed ∘ numericRowLabel X Y Z) i) =
      if Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i then 1 else 0 := by
  let a := slotEquivFin n l .target
  have ha : ∀ j, Seen (table n l) (numericRowLabel X Y Z) j 2 ↔ j = a := by
    intro j
    obtain ⟨s,rfl⟩ := (slotEquivFin n l).surjective j
    rw [driver_iff hN hl]
    exact (slotEquivFin n l).injective.eq_iff.symm
  have hclear : ¬ Mixed (table n l) (numericRowLabel X Y Z) a := by
    simpa only [a,mixed_iff hN hl] using (not_isActiveSlot_target (l := l) X Y Z)
  have hiff : Answer (table n l) (numericRowLabel X Y Z) i ↔
      Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i := by
    obtain ⟨s,rfl⟩ := (slotEquivFin n l).surjective i
    rw [answer_iff hN hl,match_iff hN hl]
  dsimp only [cycle]
  rw [affine_on_labels hN hL hn hP hg a i ha hclear,hiff]

theorem bit_all_rows (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) (hP : EitherGrid P L)
    (hg : Calibrated (N n l) g) (X Y Z : Fin n → Bool) (strict : Bool)
    (i : Fin (N n l)) :
    output P (cycle n l L g) (numericRowLabel X Y Z) i =
      if Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i then 1 else 0 := by
  change ⌊affineAnswer ((2:ℝ)^L) (run P (cycle n l L g).blocks
    ((cycle n l L g).embed ∘ numericRowLabel X Y Z) i)⌋₊ = _
  rw [affine_all_rows hN hl hL hn hP hg X Y Z strict i]
  split <;> simp

#print axioms Arithmetic.TickGate.signed_read
#print axioms Arithmetic.TickGate.affine_on_labels
#print axioms Arithmetic.TickGate.affine_all_rows
#print axioms Arithmetic.TickGate.bit_all_rows
end Arithmetic.TickGate
