import Mathlib.Analysis.Fourier.ZMod

/-!
Two short lists suffice to hit every member of a given family of d dense
sets. The first eligible list is selected using only per-list miss counts.
-/
noncomputable section
namespace ListCover
open Finset
variable {d K t : ℕ}

abbrev Family (d K : ℕ) := Fin d → Finset (Fin K)

def Hitter (P : Family d K) (t : ℕ) : Prop :=
  K^2 < d ∧ (∀ v, #(P v) ≤ t) ∧ ∀ Y : Finset (Fin K), K ≤ 256*#Y →
    #(univ.filter fun v => Disjoint (P v) Y) < K

def missed (Y : Family d K) (R : Finset (Fin d)) (Z : Finset (Fin K)) :=
  R.filter fun i => Disjoint Z (Y i)

def qualified (P Y : Family d K) (R : Finset (Fin d)) (cap : ℕ) :=
  univ.filter fun v => #(missed Y R (P v)) ≤ cap

def pick (P Y : Family d K) (R : Finset (Fin d)) (cap : ℕ) : Finset (Fin K) :=
  if h : (qualified P Y R cap).Nonempty then P ((qualified P Y R cap).min' h) else ∅

def cover (P Y : Family d K) (R : Finset (Fin d)) : Finset (Fin K) :=
  let C := pick P Y R K
  C ∪ pick P Y (missed Y R C) 0

theorem short {P Y : Family d K} {R : Finset (Fin d)} (h : ∀ v, #(P v) ≤ t) (cap : ℕ) :
    #(pick P Y R cap) ≤ t := by
  unfold pick
  split
  · exact h _
  · simp

theorem length {P Y : Family d K} {R : Finset (Fin d)} (h : ∀ v, #(P v) ≤ t) :
    #(cover P Y R) ≤ 2*t := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (short h _) (short h _))

private theorem usable {P Y : Family d K} {R : Finset (Fin d)} {cap : ℕ}
    (h : ∃ v, #(missed Y R (P v)) ≤ cap) :
    #(missed Y R (pick P Y R cap)) ≤ cap := by
  obtain ⟨v,hv⟩ := h
  have hp : (qualified P Y R cap).Nonempty :=
    ⟨v,mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  rw [pick, dif_pos hp]
  exact (mem_filter.mp (min'_mem _ hp)).2

private theorem bound {P Y : Family d K} {R : Finset (Fin d)} (hp : Hitter P t)
    (hy : ∀ i ∈ R, K ≤ 256*#(Y i)) :
    ∑ v, #(missed Y R (P v)) ≤ #R*K := by
  unfold missed
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ R, K := by
      refine sum_le_sum fun i hi => ?_
      rw [←card_filter]
      exact (hp.2.2 _ (hy i hi)).le
    _ = _ := by simp

theorem hits {P Y : Family d K} {R : Finset (Fin d)} (hp : Hitter P t)
    (hy : ∀ i ∈ R, K ≤ 256*#(Y i)) (i) (hi : i ∈ R) :
    ∃ y ∈ cover P Y R, y ∈ Y i := by
  have hu : (univ : Finset (Fin d)).Nonempty := card_pos.mp (by
    simpa using (Nat.zero_le _).trans_lt hp.1)
  let C := pick P Y R K
  let R' := missed Y R C
  have h1 : #R' ≤ K := by
    apply usable
    have hs : ∑ v, #(missed Y R (P v)) ≤ ∑ _ : Fin d, K := by
      have hr : #R ≤ d := by simpa using card_le_univ R
      exact (bound hp hy).trans <| by simpa using Nat.mul_le_mul_right K hr
    obtain ⟨v,_,hv⟩ := exists_le_of_sum_le hu hs
    exact ⟨v,hv⟩
  have h2 : #(missed Y R' (pick P Y R' 0)) ≤ 0 := by
    apply usable
    by_contra! e
    have lb : ∑ _v : Fin d, 1 ≤ ∑ v, #(missed Y R' (P v)) :=
      sum_le_sum fun v _ => e v
    have hy' : ∀ j ∈ R', K ≤ 256*#(Y j) := fun j hj => hy j (mem_filter.mp hj).1
    have bad := (lb.trans (bound hp hy')).trans (Nat.mul_le_mul_right K h1)
    exact hp.1.not_ge (by simpa [sq] using bad)
  apply not_disjoint_iff.mp
  intro he
  obtain ⟨hC,hD⟩ := disjoint_union_left.mp he
  have hir : i ∈ R' := mem_filter.mpr ⟨hi,hC⟩
  exact (Nat.not_lt_of_ge h2) <| card_pos.mpr ⟨i, mem_filter.mpr ⟨hir,hD⟩⟩

end ListCover
