import Isolated

/-!
Choose one of two inner positions for every nonzero ternary entry.
Alternating the two choices on both sides implements a common linear
map on the mixed coefficients. The binary inputs in each comparison
are valid even when correctness is only promised for zero or one hit.
-/

noncomputable section
namespace Simultaneous
open Finset

variable {I J K L Z : Type*}

def slot (e : K × Bool → L) (p : (I × K) × Bool) := (p.1.1, e (p.1.2,p.2))

lemma slot_inj {e : K × Bool → L} (he : Function.Injective e) :
    Function.Injective (slot (I := I) e) := by
  rintro ⟨⟨i,k⟩,b⟩ ⟨⟨i',k'⟩,b'⟩ h
  simp only [slot,Prod.mk.injEq,he.eq_iff] at h ⊢
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

open scoped Classical in
def chooseBits (e : K × Bool → L) (a : I × K → ℝ) (s : Bool) (p : I × L) : ℝ :=
  if ∃ k b, e (k,b) = p.2 ∧ a (p.1,k) = (if b = s then 1 else -1) then 1 else 0

lemma binary_choose (e : K × Bool → L) (a : I × K → ℝ) (s : Bool) :
    binary (chooseBits e a s) := by
  intro p
  unfold chooseBits
  split <;> simp

lemma choose_on {e : K × Bool → L} (he : Function.Injective e) (a : I × K → ℝ)
    (s : Bool) (p : I × K) (b : Bool) :
    chooseBits e a s (slot e (p,b)) =
      if a p = (if b = s then 1 else -1) then 1 else 0 := by
  classical
  cases b <;> cases s <;> simp [chooseBits,slot,he.eq_iff]

lemma choose_out (e : K × Bool → L) (a : I × K → ℝ) (s : Bool) (p : I × L)
    (hp : p ∉ Set.range (slot (I := I) e)) : chooseBits e a s p = 0 := by
  unfold chooseBits
  apply if_neg
  rintro ⟨k,b,h,_⟩
  exact hp ⟨((p.1,k),b),Prod.ext rfl h⟩

def deltaBits (e : K × Bool → L) (a : I × K → ℝ) :=
  chooseBits e a true - chooseBits e a false

lemma deltaBits_on {e : K × Bool → L} (he : Function.Injective e) {a : I × K → ℝ}
    (ha : ternary a) (p : I × K) (b : Bool) :
    deltaBits e a (slot e (p,b)) = (if b then a p else -a p) := by
  rw [deltaBits,Pi.sub_apply,choose_on he,choose_on he]
  rcases ha p with h|h|h <;> cases b <;> norm_num [h]

lemma deltaBits_out (e : K × Bool → L) (a : I × K → ℝ) (p : I × L)
    (hp : p ∉ Set.range (slot (I := I) e)) : deltaBits e a p = 0 := by
  simp only [deltaBits,Pi.sub_apply,choose_out e a _ p hp,sub_zero]

def paired (e : K × Bool → L) (A : (I × L) × (J × L) → ℝ) (p : (I × K) × (J × K)) :=
  A (slot e (p.1,true),slot e (p.2,true)) + A (slot e (p.1,false),slot e (p.2,false))
    - A (slot e (p.1,true),slot e (p.2,false)) - A (slot e (p.1,false),slot e (p.2,true))

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z]

theorem mixed_delta {e : K × Bool → L} (he : Function.Injective e)
    (A : (I × L) × (J × L) → ℝ) {a : I × K → ℝ} {b : J × K → ℝ}
    (ha : ternary a) (hb : ternary b) :
    mixed A (deltaBits e a) (deltaBits e b) = mixed (paired e A) a b := by
  let F := fun (x : I × L) (y : J × L) => deltaBits e a x * deltaBits e b y * A (x,y)
  have h₁ := Fintype.sum_of_injective (slot (I := I) e) (slot_inj he)
    (fun x => ∑ y, F (slot e x) y) (fun x => ∑ y, F x y)
    (fun x hx => by simp [F,deltaBits_out e a x hx]) (fun _ => rfl)
  have h₂ (x : I × L) := Fintype.sum_of_injective (slot (I := J) e) (slot_inj he)
    (fun y => F x (slot e y)) (F x)
    (fun y hy => by simp [F,deltaBits_out e b y hy]) (fun _ => rfl)
  change (∑ x, ∑ y, F x y) = _
  rw [← h₁]
  simp_rw [← h₂]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [Fintype.sum_prod_type (α₁ := J × K) (α₂ := Bool),Fintype.sum_bool]
  unfold mixed
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [F,deltaBits_on he ha,deltaBits_on he hb,paired,ite_true,Bool.false_eq_true,ite_false]
  ring

def pairMatrix (e : K × Bool → L) (M : Mixed I J L Z) : Mixed I J K Z :=
  Matrix.of (fun z => paired e (M z))

omit [Fintype Z] in
theorem pair_rank_le (e : K × Bool → L) (M : Mixed I J L Z) :
    (pairMatrix e M).rank ≤ M.rank := by
  classical
  let S := fun (b b' : Bool) (p : (I × K) × (J × K)) =>
    (slot e (p.1,b),slot e (p.2,b'))
  let Q : Matrix ((I × L) × (J × L)) ((I × K) × (J × K)) ℝ := Matrix.of (fun x p =>
    (if x = S true true p then (1:ℝ) else 0) + (if x = S false false p then 1 else 0)
      - (if x = S true false p then 1 else 0) - (if x = S false true p then 1 else 0))
  have he : pairMatrix e M = M * Q := by
    ext z p
    simp [Matrix.mul_apply,pairMatrix,paired,Q,S,mul_add,mul_sub,sum_add_distrib,
      sum_sub_distrib,mul_ite]
  rw [he]
  exact Matrix.rank_mul_le_left M Q

#print axioms binary_choose
#print axioms mixed_delta
#print axioms pair_rank_le

end Simultaneous
