import Separated
import ThreeHits
import OffRows

/-! From signed answers on all Boolean subsets to a controlled number
of exceptional lines in the tensor of mixed differences. -/
noncomputable section
namespace Arithmetic.Rank
open ThreeHits Finset Arithmetic.OffRows

variable {t : ℕ}
abbrev Form (t : ℕ) := ThreeHits.BilinearForm (Position t) (Position t)

theorem matching (z : Position t) : PartialMatching (Edge z) where
  left_unique := by
    intro x x' y h h'
    exact Prod.ext (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
  right_unique := by
    intro x y y' h h'
    exact Prod.ext (h.2.1.symm.trans h'.2.1) (h.2.2.trans h'.2.2.symm)

def turnOn (U : Finset (Position t)) : Arithmetic.BMM.BoolMatrix t :=
  fun x => decide (x ∈ U)

theorem turnOn_iff (z : Position t) (U V : Finset (Position t)) :
    Arithmetic.BMM.BoolProd (turnOn U) (turnOn V) z ↔ HasHit (Edge z) U V := by
  simp only [Arithmetic.BMM.BoolProd,turnOn,decide_eq_true_eq,HasHit]
  constructor
  · rintro ⟨i,hx,hy⟩
    exact ⟨(z.1,i),hx,(i,z.2),hy,rfl,rfl,rfl⟩
  · rintro ⟨⟨a,i⟩,hx,⟨j,b⟩,hy,h⟩
    rcases z with ⟨m,n⟩
    change a = m ∧ i = j ∧ b = n at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨i,hx,hy⟩

def Answers (B : Position t → Form t) (strict : Bool) : Prop :=
  ∀ z U V, 0 < (B z).score U V ↔
    Arithmetic.BMM.Accept (Arithmetic.BMM.M t) strict
      (Arithmetic.BMM.label t (turnOn U) (turnOn V)) (.target z)

theorem realizes {B : Position t → Form t} {strict : Bool} (ht : 2 ≤ t)
    (h : Answers B strict) (z : Position t) : (B z).Realizes (Edge z) := by
  intro U V
  exact (h z U V).trans ((Arithmetic.BMM.accept_target_pair_iff ht strict _ _ z).trans
    (turnOn_iff z U V))

def anchorCost (b : Form t) (x y : Fin 3 → Position t) : ℤ :=
  b.A (x 0) (y 0) + b.A (x 1) (y 1) + b.A (x 2) (y 2) - 3

def Anchors (b : Form t) (z : Position t) (d : ℕ) : Prop :=
  ∃ x y : Fin 3 → Position t, (∀ i, Edge z (x i) (y i)) ∧
    Function.Injective (fun i => (x i, y i)) ∧ anchorCost b x y ≤ (d : ℤ)

private theorem normalize (b : Form t) (U V : Finset (Position t)) :
    score (fun W => b.c + ∑ y ∈ W, b.v y) b.A b.u U V = b.score U V := by
  rw [score,ThreeHits.BilinearForm.score,Finset.sum_add_distrib]
  ac_rfl

theorem exceptional_lines (b : Form t) (z : Position t) {d : ℕ}
    (hs : b.Realizes (Edge z)) (ha : Anchors b z d) :
    ∃ B C : Finset (Position t), B.card + C.card ≤ 4*d + 7 ∧
      ∀ x y, x ∉ B → y ∉ C → (b.A x y ≠ 0 ↔ Edge z x y) := by
  obtain ⟨x,y,he,hd,hc⟩ := ha
  let A := univ.image x
  let D := univ.image y
  have hA : A.card ≤ 3 := by simpa using (card_image_le (s := univ) (f := x))
  have hD : D.card ≤ 3 := by simpa using (card_image_le (s := univ) (f := y))
  let R := offRows (univ \ A) (univ \ D) b.A (Edge z)
  let J : Finset (Position t × Position t) :=
    univ.filter (fun p => Edge z p.1 p.2 ∧ b.A p.1 p.2 ≤ 0)
  have hJ : (J.image Prod.fst).card ≤ 1 := by
    apply le_trans card_image_le
    exact card_nonpos_diag_le_one (matching z) hs
      (fun _ hj => (mem_filter.mp hj).2.1) (fun _ hj => (mem_filter.mp hj).2.2)
  have hR : R.card ≤ 4 * d := by
    apply offRows_card_le_of_score_bounds_nat (univ \ A) (univ \ D)
      (fun W => b.c + ∑ j ∈ W, b.v j) b.A b.u d (Edge z)
      (fun _ _ _ _ _ _ h₁ h₂ => (matching z).right_unique h₁ h₂)
    intro U hU V hV hno
    have hu : ∀ i, x i ∉ U := fun i hi =>
      (mem_sdiff.mp (hU hi)).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    have hv : ∀ i, y i ∉ V := fun i hi =>
      (mem_sdiff.mp (hV hi)).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    have hno' : ¬HasHit (Edge z) U V := by
      rintro ⟨r,hr,s,hv',h⟩
      exact hno r hr s hv' h
    have hh := three_hits_fin_bounds_sharp (matching z) hs he hd hno' hu hv
    rw [normalize]
    unfold anchorCost at hc
    omega
  refine ⟨(A ∪ R) ∪ J.image Prod.fst,D,?_,?_⟩
  · have h₁ := card_union_le A R
    have h₂ := card_union_le (A ∪ R) (J.image Prod.fst)
    omega
  · intro a c hb hd'
    have hb' : ¬(a ∈ A ∪ R ∨ a ∈ J.image Prod.fst) := fun e => hb (mem_union.mpr e)
    have ha : a ∉ A := fun e => hb' (.inl (mem_union.mpr (.inl e)))
    constructor
    · intro hne
      by_contra bad
      have hmem : a ∈ R := mem_offRows.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,ha⟩,c,mem_sdiff.mpr ⟨mem_univ _,hd'⟩,bad,hne⟩
      exact hb' (.inl (mem_union.mpr (.inr hmem)))
    · intro hit eq
      have hj : (a,c) ∈ J := mem_filter.mpr ⟨mem_univ _, hit, le_of_eq eq⟩
      exact hb' (.inr (mem_image.mpr ⟨(a,c),hj,rfl⟩))

#print axioms realizes
#print axioms exceptional_lines
end Arithmetic.Rank
