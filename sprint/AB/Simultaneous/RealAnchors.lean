import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
Real all-subset intersection scores. The strict signs give a one-sided
interval on every rectangle avoiding the endpoints of a set of anchors.
-/
noncomputable section
namespace Simultaneous
open Finset

variable {X Y K : Type*} [Fintype X] [Fintype Y]

def binary (f : X → ℝ) := ∀ i, f i = 0 ∨ f i = 1
def Hit (x : K → X) (y : K → Y) (f : X → ℝ) (g : Y → ℝ) :=
  ∃ i, f (x i) = 1 ∧ g (y i) = 1

def score (A : X × Y → ℝ) (u : X → ℝ) (v : Y → ℝ) (c : ℝ)
    (f : X → ℝ) (g : Y → ℝ) :=
  c + (∑ i, f i * u i) + (∑ j, g j * v j) + ∑ i, ∑ j, f i * g j * A (i,j)

def Realizes (x : K → X) (y : K → Y) (A : X × Y → ℝ)
    (u : X → ℝ) (v : Y → ℝ) (c : ℝ) :=
  ∀ f g, binary f → binary g → (0 < score A u v c f g ↔ Hit x y f g)

variable (A : X × Y → ℝ) (u : X → ℝ) (v : Y → ℝ) (c : ℝ)
    (f : X → ℝ) (g : Y → ℝ)

def mixed (A : X × Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  ∑ i, ∑ j, f i * g j * A (i,j)

lemma mixed_add_left (r : X → ℝ) :
    mixed A (f+r) g = mixed A f g + mixed A r g := by
  simp only [mixed,Pi.add_apply,add_mul,sum_add_distrib]

lemma mixed_add_right (s : Y → ℝ) :
    mixed A f (g+s) = mixed A f g + mixed A f s := by
  simp only [mixed,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

lemma score_difference (f' : X → ℝ) (g' : Y → ℝ) :
    score A u v c f g + score A u v c f' g' - score A u v c f g' - score A u v c f' g =
      mixed A (f-f') (g-g') := by
  simp only [score,mixed,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

def leftGain (A : X × Y → ℝ) (u : X → ℝ) (g : Y → ℝ) (i : X) :=
  u i + ∑ j, g j * A (i,j)

def rightGain (A : X × Y → ℝ) (v : Y → ℝ) (f : X → ℝ) (j : Y) :=
  v j + ∑ i, f i * A (i,j)

lemma score_add_left (r : X → ℝ) :
    score A u v c (f+r) g = score A u v c f g + ∑ i, r i * leftGain A u g i := by
  simp only [score,leftGain,Pi.add_apply,mul_add,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  ring

lemma score_add_right (s : Y → ℝ) :
    score A u v c f (g+s) = score A u v c f g + ∑ j, s j * rightGain A v f j := by
  simp only [score,rightGain,Pi.add_apply,mul_add,add_mul,sum_add_distrib,mul_sum]
  rw [sum_comm (f := fun j i => s j * (f i * A (i,j)))]
  simp only [← mul_assoc,mul_comm (s _) (f _)]
  ring

variable [DecidableEq X] [DecidableEq Y]
def mask (x : K → X) (L : Finset K) (i : X) := ∑ k ∈ L, if i = x k then (1:ℝ) else 0

omit [Fintype X] in
lemma mask_at {x : K → X} (hx : Function.Injective x) (L : Finset K) (k : K)
    [DecidableEq K] : mask x L (x k) = if k ∈ L then 1 else 0 := by
  simp [mask,hx.eq_iff]

omit [Fintype X] in
lemma mask_binary {x : K → X} (hx : Function.Injective x) (L : Finset K)
    (hf : binary f) (h0 : ∀ k ∈ L, f (x k) = 0) : binary (f+mask x L) := by
  classical
  intro i
  rw [Pi.add_apply]
  by_cases hi : i ∈ Set.range x
  · obtain ⟨k,rfl⟩ := hi
    rw [mask_at hx]
    by_cases hm : k ∈ L
    · right
      rw [if_pos hm,h0 _ hm,zero_add]
    · rw [if_neg hm,add_zero]
      exact hf _
  · have hz : mask x L i = 0 := sum_eq_zero (fun k _ => if_neg (fun h => hi ⟨k,h.symm⟩))
    rw [hz,add_zero]
    exact hf _

lemma mask_sum (x : K → X) (L : Finset K) (r : X → ℝ) :
    ∑ i, mask x L i * r i = ∑ k ∈ L, r (x k) := by
  simp only [mask,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma score_pair (x : K → X) (y : K → Y) (k : K) :
    score A u v c (f+mask x {k}) (g+mask y {k}) =
      score A u v c f g + leftGain A u g (x k) + rightGain A v f (y k) + A (x k,y k) := by
  rw [score_add_right,score_add_left,mask_sum,mask_sum,sum_singleton,sum_singleton]
  simp only [rightGain,Pi.add_apply,add_mul,sum_add_distrib]
  rw [mask_sum,sum_singleton]
  ring

theorem anchor_bound {x : K → X} {y : K → Y} (hx : Function.Injective x)
    (hy : Function.Injective y) (hs : Realizes x y A u v c)
    (L : Finset K) (hL : L.Nonempty) (hf : binary f) (hg : binary g) (h0 : ¬Hit x y f g)
    (hfx : ∀ k ∈ L, f (x k) = 0) (hgy : ∀ k ∈ L, g (y k) = 0) :
    0 < (L.card - (2:ℝ)) * score A u v c f g + ∑ k ∈ L, A (x k,y k) := by
  classical
  have hl : score A u v c (f+mask x L) g ≤ 0 := by
    rw [← not_lt,hs _ _ (mask_binary f hx L hf hfx) hg]
    rintro ⟨k,h1,h2⟩
    by_cases hk : k ∈ L
    · simp [hgy k hk] at h2
    · exact h0 ⟨k,by simpa [mask_at hx,hk] using h1,h2⟩
  have hr : score A u v c f (g+mask y L) ≤ 0 := by
    rw [← not_lt,hs _ _ hf (mask_binary g hy L hg hgy)]
    rintro ⟨k,h1,h2⟩
    by_cases hk : k ∈ L
    · simp [hfx k hk] at h1
    · exact h0 ⟨k,h1,by simpa [mask_at hy,hk] using h2⟩
  have hp : 0 < ∑ k ∈ L, score A u v c (f+mask x {k}) (g+mask y {k}) := by
    refine sum_pos (fun k hk => ?_) hL
    have hfx' : ∀ j ∈ ({k} : Finset K), f (x j) = 0 := by simpa using hfx k hk
    have hgy' : ∀ j ∈ ({k} : Finset K), g (y j) = 0 := by simpa using hgy k hk
    rw [hs _ _ (mask_binary f hx _ hf hfx') (mask_binary g hy _ hg hgy')]
    exact ⟨k,by simp [hfx k hk,mask_at hx],by simp [hgy k hk,mask_at hy]⟩
  rw [score_add_left,mask_sum] at hl
  rw [score_add_right,mask_sum] at hr
  simp only [score_pair,sum_add_distrib,sum_const,nsmul_eq_mul] at hp
  linarith

#print axioms score_difference
#print axioms score_pair
#print axioms anchor_bound

end Simultaneous
