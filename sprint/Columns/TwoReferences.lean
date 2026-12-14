import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
Finite part of the two-reference selection in logarithmic.md.
The only geometric input is an explicit family of large sets on which each
query has an ordered pair.  It is a hypothesis, so this file uses no axiom
asserting Yao-Yao or a communication lower bound.
-/
noncomputable section
namespace TwoReferences
open Finset
open scoped Classical

variable {X Y L O V : Type} [LinearOrder L] {g : ℕ}
  {S : X → Y → L} {A : Finset X} {B : Finset Y}

theorem common {I J : Type} (A : Finset I) (h : A.Nonempty) (f : I → J) :
    ∃ j A', A' ⊆ A ∧ A'.Nonempty ∧ A.card ≤ (A.image f).card * A'.card ∧
      ∀ i ∈ A', f i = j := by
  obtain ⟨j,hj,mx⟩ := (A.image f).exists_max_image
    (fun j ↦ (A.filter fun x ↦ f x = j).card) (h.image f)
  let A' := A.filter fun x ↦ f x = j
  obtain ⟨i,hi,e⟩ := mem_image.mp hj
  refine ⟨j,A',filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,e⟩⟩,?_,fun x hx ↦ (mem_filter.mp hx).2⟩
  calc
    A.card = ∑ y ∈ A.image f, (A.filter fun x ↦ f x = y).card := card_eq_sum_card_image f A
    _ ≤ ∑ _y ∈ A.image f, A'.card := sum_le_sum mx
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

theorem common' {I J : Type} [Fintype J] (A : Finset I) (h : A.Nonempty) (f : I → J) :
    ∃ j A', A' ⊆ A ∧ A'.Nonempty ∧ A.card ≤ Fintype.card J * A'.card ∧
      ∀ i ∈ A', f i = j := by
  obtain ⟨j,A',sub,n,l,e⟩ := common A h f
  exact ⟨j,A',sub,n,l.trans (Nat.mul_le_mul_right _ (card_le_univ _)),e⟩

/-- Every functional has a low and high region in the same family.  We
allow overlap to handle ties and repeated points. -/
def Regions (S : X → Y → L) (g : ℕ) : Prop :=
  ∀ B : Finset Y, B.Nonempty →
   ∃ C : Fin g → Finset Y,
     (∀ i, C i ⊆ B ∧ (C i).Nonempty ∧ B.card ≤ g * (C i).card) ∧
     ∀ x, ∃ i j, ∀ y ∈ C i, ∀ z ∈ C j, S x y ≤ S x z

theorem dominate (h : Regions S g) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ (A' : Finset X) (B' : Finset Y) (z : Y), A' ⊆ A ∧ B' ⊆ B ∧
    A'.Nonempty ∧ B'.Nonempty ∧ z ∈ B ∧
    A.card ≤ (g*g)*A'.card ∧ B.card ≤ g*B'.card ∧
    ∀ x ∈ A', ∀ y ∈ B', S x y ≤ S x z := by
  obtain ⟨C,p,t⟩ := h B hb
  have ex : ∀ x, ∃ u : Fin g × Fin g, ∀ y ∈ C u.1, ∀ z ∈ C u.2, S x y ≤ S x z :=
    fun x ↦ by obtain ⟨i,j,H⟩ := t x; exact ⟨(i,j),H⟩
  choose f hf using ex
  obtain ⟨u,A',sa,na,ma,ea⟩ := common' A ha f
  obtain ⟨z,hz⟩ := (p u.2).2.1
  refine ⟨A',C u.1,z,sa,(p _).1,na,(p _).2.1,(p _).1 hz,?_,(p _).2.2,?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using ma
  · intro x hx y hy
    have H := hf x
    rw [ea x hx] at H
    exact H y hy z hz

def Side (b : Bool) (z c : L) : Prop := if b then z ≤ c else c ≤ z

theorem threshold (h : Regions S g) (ha : A.Nonempty) (hb : B.Nonempty) (c : X → L) :
    ∃ (A' : Finset X) (B' : Finset Y) (b : Bool), A' ⊆ A ∧ B' ⊆ B ∧
    A'.Nonempty ∧ B'.Nonempty ∧
    A.card ≤ (2*g)*A'.card ∧ B.card ≤ g*B'.card ∧
    ∀ x ∈ A', ∀ y ∈ B', Side b (S x y) (c x) := by
  obtain ⟨C,p,t⟩ := h B hb
  have ex : ∀ x, ∃ u : Bool × Fin g, ∀ y ∈ C u.2, Side u.1 (S x y) (c x) := by
    intro x
    obtain ⟨i,j,H⟩ := t x
    by_cases hi : ∀ y ∈ C i, S x y ≤ c x
    · exact ⟨(true,i),hi⟩
    · push_neg at hi
      obtain ⟨a,ha',hb'⟩ := hi
      exact ⟨(false,j),fun y hy ↦ hb'.le.trans (H a ha' y hy)⟩
  choose f hf using ex
  obtain ⟨u,A',sa,na,ma,ea⟩ := common' A ha f
  refine ⟨A',C u.2,u.1,sa,(p _).1,na,(p _).2.1,?_,(p _).2.2,?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using ma
  · intro x hx
    have H := hf x
    rw [ea x hx] at H
    exact H

/-- A property on a rectangle with a separate loss factor in each variable. -/
def Extract (a b : ℕ) (P : Finset X → Finset Y → Prop) : Prop :=
  ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
    ∃ (A' : Finset X) (B' : Finset Y), A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
        A.card ≤ a*A'.card ∧ B.card ≤ b*B'.card ∧ P A' B'

def Pattern (v : Y → O → V) (z y : Y) : O → Prop := fun j ↦ v y j = v z j

def Good (S : X → Y → L) (v : Y → O → V) (cut : X → Y → L)
    (A : Finset X) (B : Finset Y) : Prop :=
  ∃ z w b, (∀ x ∈ A, S x w ≤ S x z) ∧
    (∀ x ∈ A, ∀ y ∈ B, S x y ≤ S x w ∧ Side b (S x y) (cut x w)) ∧
    (∀ y ∈ B, ∀ j, v w j = v z j → v y j = v z j)

theorem good_subset {v : Y → O → V} {cut : X → Y → L} {A' : Finset X} {B' : Finset Y}
    (h : Good S v cut A B) (sa : A' ⊆ A) (sb : B' ⊆ B) : Good S v cut A' B' := by
  obtain ⟨z,w,b,h₀,h₁,h₂⟩ := h
  exact ⟨z,w,b,fun x hx ↦ h₀ x (sa hx),fun x hx y hy ↦ h₁ x (sa hx) y (sb hy),
    fun y hy ↦ h₂ y (sb hy)⟩

theorem one_head (h : Regions S g) (v : Y → O → V) (cut : X → Y → L) {k : ℕ}
    (hn : ∀ (B : Finset Y) (z : Y), (B.image (Pattern v z)).card ≤ k) :
    Extract (2*g^5) (k*g^3) (Good S v cut) := by
  intro A B ha hb
  obtain ⟨A₁,B₁,z,sa₁,sb₁,na₁,nb₁,_,ea₁,eb₁,h₁⟩ := dominate h ha hb
  obtain ⟨p,B₂,sb₂,nb₂,eb₂,h₂⟩ := common B₁ nb₁ (Pattern v z)
  obtain ⟨A₃,B₃,w,sa₃,sb₃,na₃,nb₃,hw,ea₃,eb₃,h₃⟩ := dominate h na₁ nb₂
  obtain ⟨A₄,B₄,b,sa₄,sb₄,na₄,nb₄,ea₄,eb₄,h₄⟩ := threshold h na₃ nb₃ (fun x ↦ cut x w)
  refine ⟨A₄,B₄,sa₄.trans (sa₃.trans sa₁),sb₄.trans (sb₃.trans (sb₂.trans sb₁)),
    na₄,nb₄,?_,?_,z,w,b,?_,?_,?_⟩
  · calc
      A.card ≤ (g*g)*((g*g)*((2*g)*A₄.card)) :=
        ea₁.trans (Nat.mul_le_mul_left _ (ea₃.trans (Nat.mul_le_mul_left _ ea₄)))
      _ = _ := by ring
  · have e := eb₂.trans (Nat.mul_le_mul_right _ (hn B₁ z))
    calc
      B.card ≤ g*(k*(g*(g*B₄.card))) :=
        eb₁.trans (Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _
          (eb₃.trans (Nat.mul_le_mul_left _ eb₄)))))
      _ = _ := by ring
  · exact fun x hx ↦ h₁ x (sa₃ (sa₄ hx)) w (sb₂ hw)
  · exact fun x hx y hy ↦ ⟨h₃ x (sa₄ hx) y (sb₄ hy),h₄ x hx y hy⟩
  · intro y hy j hj
    have e : Pattern v z w = Pattern v z y := (h₂ w hw).trans (h₂ y (sb₃ (sb₄ hy))).symm
    exact Eq.mp (congrFun e j) hj


theorem pattern_bound [Fintype O] (v : Y → O → V) (B : Finset Y) (z : Y) :
    (@Finset.image Y (O → Prop) (fun a b ↦ Classical.propDecidable (a = b)) (Pattern v z) B).card ≤ 2 ^ Fintype.card O := by
  simpa only [Fintype.card_fun, Fintype.card_prop] using
    (card_le_univ (@Finset.image Y (O → Prop) (fun a b ↦ Classical.propDecidable (a = b)) (Pattern v z) B))

def Hereditary (P : Finset X → Finset Y → Prop) : Prop :=
  ∀ ⦃A B A' B'⦄, P A B → A' ⊆ A → B' ⊆ B → P A' B'

variable {a b c d : ℕ} {P Q : Finset X → Finset Y → Prop}

theorem Extract.combine (f : Extract a b P) (g : Extract c d Q) (s : Hereditary P) :
    Extract (a*c) (b*d) (fun A B ↦ P A B ∧ Q A B) := by
  intro A B ha hb
  obtain ⟨A₁,B₁,sa,sb,na,nb,ma,mb,p⟩ := f A B ha hb
  obtain ⟨A₂,B₂,ta,tb,n',n'',m',m'',q⟩ := g A₁ B₁ na nb
  refine ⟨A₂,B₂,ta.trans sa,tb.trans sb,n',n'',?_,?_,s p ta tb,q⟩
  · rw [Nat.mul_assoc]
    exact ma.trans (Nat.mul_le_mul_left _ m')
  · rw [Nat.mul_assoc]
    exact mb.trans (Nat.mul_le_mul_left _ m'')

theorem Extract.swap (f : Extract a b P) :
    Extract b a (fun B A ↦ P A B) := by
  intro B A hb ha
  obtain ⟨A',B',sa,sb,na,nb,ma,mb,p⟩ := f A B ha hb
  exact ⟨B',A',sb,sa,nb,na,mb,ma,p⟩

theorem reciprocal {T : Y → X → L} (h : Regions S g) (h' : Regions T g)
    (v : Y → O → V) (v' : X → O → V)
    (cut : X → Y → L) (cut' : Y → X → L) {k : ℕ}
    (hn : ∀ (B : Finset Y) (z : Y), (B.image (Pattern v z)).card ≤ k)
    (hn' : ∀ (A : Finset X) (z : X), (A.image (Pattern v' z)).card ≤ k) :
    Extract (2*k*g^8) (2*k*g^8)
      (fun A B ↦ Good S v cut A B ∧ Good T v' cut' B A) := by
  have ss : Hereditary (Good S v cut) := fun _ _ _ _ p sa sb ↦ good_subset p sa sb
  have e := (one_head h v cut hn).combine (one_head h' v' cut' hn').swap ss
  rw [show 2*g^5*(k*g^3) = 2*k*g^8 by ring,
      show k*g^3*(2*g^5) = 2*k*g^8 by ring] at e
  exact e

theorem log_cost [Fintype O] {T : Y → X → L} {d : ℕ}
    (h : Regions S (2^d)) (h' : Regions T (2^d))
    (v : Y → O → V) (v' : X → O → V)
    (cut : X → Y → L) (cut' : Y → X → L) :
    Extract (2^(8*d+1+Fintype.card O)) (2^(8*d+1+Fintype.card O))
      (fun A B ↦ Good S v cut A B ∧ Good T v' cut' B A) := by
  have e := reciprocal h h' v v' cut cut' (pattern_bound v) (pattern_bound v')
  rw [show 2*2^Fintype.card O*(2^d)^8 = 2^(8*d+1+Fintype.card O) by
    rw [← pow_mul, Nat.mul_comm d 8, pow_add, pow_succ]; ring] at e
  exact e

theorem all_heads {I : Type} (T : Finset I) (cost : I → ℕ)
    (P : I → Finset X → Finset Y → Prop)
    (s : ∀ i, Hereditary (P i))
    (f : ∀ i, Extract (2^cost i) (2^cost i) (P i)) :
    Extract (2^(∑ i ∈ T, cost i)) (2^(∑ i ∈ T, cost i))
      (fun A B ↦ ∀ i ∈ T, P i A B) := by
  induction T using Finset.induction_on with
  | empty =>
    intro A B ha hb
    exact ⟨A,B,Subset.rfl,Subset.rfl,ha,hb,by simp,by simp,by simp⟩
  | @insert i T hi ih =>
    rw [sum_insert hi, pow_add]
    intro A B ha hb
    obtain ⟨A',B',sa,sb,na,nb,ma,mb,p,q⟩ :=
      (f i).combine ih (s i) A B ha hb
    exact ⟨A',B',sa,sb,na,nb,ma,mb,fun j hj ↦ (mem_insert.mp hj).elim
      (fun e ↦ e.symm ▸ p) (q j)⟩

end TwoReferences
