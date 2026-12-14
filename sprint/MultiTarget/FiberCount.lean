import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
/-!
An elementary incidence estimate on a square of lattice points. Each color
class projects onto one axis with slope bounded by one. A nonzero lattice
displacement along such a line determines its color. There must be at least
m²/50 colors. This count uses no quantitative separation between real colors.
-/
namespace MultiTarget.FiberCount
open Finset
open scoped Classical
abbrev Box (m : ℕ) := Fin m × Fin m
variable {m : ℕ}

def coord (b : Bool) (p : Box m) : ℕ := if b then p.1.val else p.2.val

theorem coord_lt (b : Bool) (p : Box m) : coord b p < m := by
  unfold coord; split <;> exact Fin.isLt _

def delta (b : Bool) (p q : Box m) : ℤ := (coord b q : ℤ) - coord b p

structure Lines (f : Box m → ℝ) where
  along : ℝ → Bool
  slope : ∀ (x : ℝ) (p q : Box m), f p = x → f q = x →
    (delta (along x) p q).natAbs ≥ (delta (!(along x)) p q).natAbs
  unique : ∀ (p q r s : Box m), p ≠ q → f p = f q → f r = f s →
    delta true p q = delta true r s → delta false p q = delta false r s → f p = f r

variable {f : Box m → ℝ}
namespace Lines

variable (A : Lines f)

def step (x : ℝ) (d : ℕ) : Prop :=
  ∃ p q, f p = x ∧ f q = x ∧ coord (A.along x) q = coord (A.along x) p + d

lemma projection (x : ℝ) {p q : Box m} (hp : f p = x) (hq : f q = x)
    (h : coord (A.along x) p = coord (A.along x) q) : p = q := by
  have h₁ := A.slope x p q hp hq
  unfold delta at h₁
  cases e : A.along x <;> simp [e,coord] at h₁ h <;>
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma project_pack (x : ℝ) (D : ℕ)
    (h : ∀ i < D, 0 < i → ¬A.step x i) :
    (univ.filter fun p => f p = x).card * D ≤ m+D := by
  let s := univ.filter fun p => f p = x
  let key (p : s × Fin D) : Fin (m+D) :=
    ⟨coord (A.along x) p.1.val + p.2.val,
      by have := coord_lt (A.along x) p.1.val; omega⟩
  have hi : Function.Injective key := by
    rintro ⟨⟨p,hp⟩,i⟩ ⟨⟨q,hq⟩,j⟩ eq
    have hx := (mem_filter.mp hp).2
    have hy := (mem_filter.mp hq).2
    have he : coord (A.along x) p + i.val = coord (A.along x) q + j.val :=
      congrArg Fin.val eq
    rcases lt_trichotomy (coord (A.along x) p) (coord (A.along x) q) with hlt|heq|hgt
    · exact (h (i.val-j.val) (by omega) (by omega) ⟨p,q,hx,hy,by omega⟩).elim
    · have hij : i = j := Fin.ext (by omega)
      exact Prod.ext (Subtype.ext (A.projection x hx hy heq)) hij
    · exact (h (j.val-i.val) (by omega) (by omega) ⟨q,p,hy,hx,by omega⟩).elim
  have e := Fintype.card_le_of_injective key hi
  simpa only [s,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using e

lemma count_steps (V : Finset ℝ) {d : ℕ} (hd : 0 < d) :
    (V.filter fun x => A.step x d).card ≤ 6*d := by
  let s := V.filter fun x => A.step x d
  have h : ∀ x : s, ∃ p q, f p = x.val ∧ f q = x.val ∧
      coord (A.along x.val) q = coord (A.along x.val) p + d :=
    fun x => (mem_filter.mp x.property).2
  choose p q hp hq he using h
  have cap (x : s) : (delta (!(A.along x.val)) (p x) (q x)).natAbs ≤ d := by
    have hk := A.slope x.val (p x) (q x) (hp x) (hq x)
    simpa only [delta,he, Nat.cast_add,add_sub_cancel_left,Int.natAbs_natCast] using hk
  let key (x : s) : Bool × Fin (2*d+1) :=
    (A.along x.val,⟨(delta (!(A.along x.val)) (p x) (q x) + (d:ℤ)).toNat,
      by have := cap x; omega⟩)
  have hi : Function.Injective key := by
    intro x y e
    have b : A.along x.val = A.along y.val := congrArg Prod.fst e
    have e' : (delta (!(A.along x.val)) (p x) (q x) + (d:ℤ)).toNat =
        (delta (!(A.along y.val)) (p y) (q y) + (d:ℤ)).toNat :=
      congrArg (fun r => r.2.val) e
    have hs : delta (!(A.along x.val)) (p x) (q x) =
        delta (!(A.along y.val)) (p y) (q y) := by have := cap x; have := cap y; omega
    have hm : delta (A.along x.val) (p x) (q x) =
        delta (A.along y.val) (p y) (q y) := by
      simp only [delta,he,Nat.cast_add,add_sub_cancel_left]
    have hne : p x ≠ q x := by
      intro en
      have hg := he x
      rw [en] at hg
      omega
    apply Subtype.ext
    rw [← hp x,← hp y]
    apply A.unique (p x) (q x) (p y) (q y) hne ((hp x).trans (hq x).symm)
      ((hp y).trans (hq y).symm)
    all_goals rw [b] at hm hs; cases hb : A.along y.val <;>
      simp only [hb,Bool.not_true,Bool.not_false] at hm hs <;> assumption
  have hv := Fintype.card_le_of_injective key hi
  simp only [s,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe] at hv
  omega

end Lines
end MultiTarget.FiberCount
