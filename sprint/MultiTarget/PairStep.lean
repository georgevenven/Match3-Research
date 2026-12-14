import Bank
/-!
An attention stage can be written as a sum over ordered pairs followed by a
purely local map. Here the pair functions may be arbitrary smooth functions
and may even vary with the ordered pair of sites and the output coordinate.
-/
noncomputable section
namespace MultiTarget
open Finset
variable {A B I J O : Type}

abbrev Rule (J I O : Type) := J → O → J → ((I ⊕ I) → ℝ) → ℝ

def pair (X : State A B J I) (r s : J) := Sum.elim (X r) (X s)
variable [Fintype I]
def Admissible (X : State A B J I) (F : Rule J I O) : Prop :=
  ∀ r o s, Regular (pair X r s) (F r o s)

def linearPart (X : State A B J I) (F : Rule J I O) (r : J) (o : O) (s : J)
    (a : A) (b : B) :=
  ∑ i, grad (F r o s) (center (pair X r s)) i * (pair X r s i).xy a b

def block (X : State A B J I) (r s : J) (H : I → I → ℝ) (a : A) (b : B) :=
  ∑ i, ∑ j, H i j * ((X r i).x a * (X s j).y b)

def part (X : State A B J I) (F : Rule J I O) (r : J) (o : O) (s : J)
    (u v : I → I ⊕ I) (i j : I) :=
  hess (F r o s) (center (pair X r s)) (u i) (v j)

theorem mixed_split (X : State A B J I) (F : Rule J I O)
    (r : J) (o : O) (s : J) (a : A) (b : B) :
    let H := part X F r o s
    mixedGate (pair X r s) (F r o s) a b =
    linearPart X F r o s a b +
      (block X r r (H .inl .inl) a b + block X r s (H .inl .inr) a b +
       (block X s r (H .inr .inl) a b + block X s s (H .inr .inr) a b)) := by
  simp only [mixedGate,linearPart,block,part,Fintype.sum_sum_type,sum_add_distrib,pair,
    Sum.elim_inl,Sum.elim_inr]
  ac_rfl

variable [Fintype J]
def layer (X : State A B J I) (F : Rule J I O) (h : Admissible X F) : State A B J O :=
  fun r o => Probe.total (fun s => gate (pair X r s) (F r o s) (h r o s))

def sameBank (X : State A B J I) : Bank A B (J × I × I) :=
  ⟨fun p => (X p.1 p.2.1).x, fun p => (X p.1 p.2.2).y⟩

def outBank (X : State A B J I) (F : Rule J I O) : Bank A B (J × O × I) :=
  ⟨fun p => (X p.1 p.2.2).x,
   fun p b => ∑ s, ∑ j, part X F p.1 p.2.1 s .inl .inr p.2.2 j * (X s j).y b⟩

def inBank (X : State A B J I) (F : Rule J I O) : Bank A B (J × O × I) :=
  ⟨fun p a => ∑ s, ∑ i, part X F p.1 p.2.1 s .inr .inl i p.2.2 * (X s i).x a,
   fun p => (X p.1 p.2.2).y⟩

lemma out_factor (X : State A B J I) (F : Rule J I O) (r : J) (o : O) (a : A) (b : B) :
    (∑ s, block X r s (part X F r o s .inl .inr) a b) =
    ∑ i, (outBank X F).x (r,o,i) a * (outBank X F).y (r,o,i) b := by
  unfold block
  rw [sum_comm]
  simp only [outBank,mul_sum,mul_left_comm]

lemma in_factor (X : State A B J I) (F : Rule J I O) (r : J) (o : O) (a : A) (b : B) :
    (∑ s, block X s r (part X F r o s .inr .inl) a b) =
    ∑ j, (inBank X F).x (r,o,j) a * (inBank X F).y (r,o,j) b := by
  calc
    _ = ∑ s, ∑ j, ∑ i, part X F r o s .inr .inl i j * ((X s i).x a * (X r j).y b) :=
      sum_congr rfl (fun s _ => sum_comm)
    _ = _ := by
      rw [sum_comm]
      simp only [inBank,sum_mul,mul_assoc]

variable [Fintype O] {L : Type} [Fintype L]

def stepBank (P : Bank A B L) (X : State A B J I) (F : Rule J I O) :=
  (P.append (sameBank X)).append ((outBank X F).append (inBank X F))

omit [Fintype J] [Fintype O] in
lemma old_fits (P : Bank A B L) (X : State A B J I) (F : Rule J I O)
    (hP : ∀ s i, P.Fits (X s i).xy) (r : J) (o : O) (s : J) :
    P.Fits (linearPart X F r o s) := by
  unfold linearPart
  apply Bank.fits_sum
  intro i
  have h : P.Fits (pair X r s i).xy := by cases i <;> apply hP
  exact h.scale _

lemma same_fits (X : State A B J I) (r : J) (H : I → I → ℝ) :
    (sameBank X).Fits (block X r r H) := by
  unfold block
  apply Bank.fits_sum
  intro i
  apply Bank.fits_sum
  intro j
  exact ((sameBank X).atom (r,i,j)).scale _

lemma step_fits (P : Bank A B L) (X : State A B J I) (F : Rule J I O)
    (hP : ∀ s i, P.Fits (X s i).xy) (h : Admissible X F) (r : J) (o : O) :
    (stepBank P X F).Fits (layer X F h r o).xy := by
  have hl : P.Fits (fun a b => ∑ s, linearPart X F r o s a b) :=
    Bank.fits_sum (fun s => old_fits P X F hP r o s)
  have hrr : (sameBank X).Fits
      (fun a b => ∑ s, block X r r (part X F r o s .inl .inl) a b) :=
    Bank.fits_sum (fun s => same_fits X r _)
  have hss : (sameBank X).Fits
      (fun a b => ∑ s, block X s s (part X F r o s .inr .inr) a b) :=
    Bank.fits_sum (fun s => same_fits X s _)
  have hrs : (outBank X F).Fits
      (fun a b => ∑ i, (outBank X F).x (r,o,i) a * (outBank X F).y (r,o,i) b) :=
    Bank.fits_sum (fun i => (outBank X F).atom (r,o,i))
  have hsr : (inBank X F).Fits
      (fun a b => ∑ j, (inBank X F).x (r,o,j) a * (inBank X F).y (r,o,j) b) :=
    Bank.fits_sum (fun j => (inBank X F).atom (r,o,j))
  simp only [layer,Probe.total,gate,mixed_split,sum_add_distrib,out_factor,in_factor]
  exact ((hl.keep _).keep _).plus ((((hrr.extend P).keep _).plus ((hrs.keep _).extend _)).plus
    (((hsr.extend _).extend _).plus ((hss.extend P).keep _)))

/-- A single sum over pairs increases the size of the shared list by
    at most N(i² + 2oi), where i and o are input and output dimensions. -/
theorem cost_layer {X : State A B J I} {R : ℕ} (hX : Cost X R)
    (F : Rule J I O) (h : Admissible X F) :
    Cost (layer X F h) (R + Fintype.card J *
      (Fintype.card I ^ 2 + 2 * Fintype.card O * Fintype.card I)) := by
  obtain ⟨L,inst,P,hL,hP⟩ := hX
  refine ⟨_,inferInstance,stepBank P X F, ?_, step_fits P X F hP h⟩
  simp only [Fintype.card_sum,Fintype.card_prod]
  rw [add_assoc]
  apply le_trans (Nat.add_le_add_right hL _)
  exact le_of_eq (by ring)
end MultiTarget
#print axioms MultiTarget.cost_layer
