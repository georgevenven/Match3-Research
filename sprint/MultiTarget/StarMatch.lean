import StarBound
/-!
The lower bound and the grouped upper bound on the exact tagged Match3
inputs. Worker messages are independent encodings of the two lists.
-/
noncomputable section
namespace StarMasks
open BatchTags MatchPrice.Tags
open scoped Classical
variable {n r p q : ℕ} {strict : Bool} {W C D : Type}

def tags (x y : Bits n) := tokens 0 ((3*n^2)^4) (fun a => x a.swap) y

theorem on_tags (x y : Bits n) (z : Edge n) :
    Accept ((3*n^2)^4) strict (tags x y) (target 0 z) ↔ meet x y z := by
  have h := quartic_batch (d := 0) (fun a : Edge n => x a.swap) y strict z
  simp only [BatchTags.size,Nat.add_zero] at h
  exact h

def Protocol.Solves (P : Protocol n W C D) (strict : Bool) :=
  ∀ x y z, (∃ w, P.claim w z (P.left w x) (P.right w y)) ↔
    Accept ((3*n^2)^4) strict (tags x y) (target 0 z)

theorem Protocol.iff_correct (P : Protocol n W C D) :
    P.Solves strict ↔ P.Correct := by simp only [Solves,Correct,on_tags]

theorem quartic [Fintype W] [Fintype C] [Fintype D] {P : Protocol n W C D}
    (h : P.Solves strict) (hp : Fintype.card C ≤ 2^p) (hq : Fintype.card D ≤ 2^q) :
    n^3 ≤ 4 * Fintype.card W * ((2*p^2+4)+(2*q^2+4)) :=
  Protocol.lower (P.iff_correct.mp h) hp hq

theorem bottleneck [Fintype W] [Fintype C] [Fintype D] {P : Protocol n W C D}
    (h : P.Solves strict) (hn : 0 < n) (hw : Fintype.card W ≤ 3*n^2)
    (hp : Fintype.card C ≤ 2^p) (hq : Fintype.card D ≤ 2^p) :
    n ≤ 48*p^2+96 := Protocol.square (P.iff_correct.mp h) hn hw hp hq

abbrev Worker (n r : ℕ) := Fin n × (Fin r × Fin r)
abbrev Word (r : ℕ) := Fin r → Bool

def grouped (e : Fin n ≃ (Fin r × Fin r)) :
    Protocol n (Worker n r) (Word r) (Word r) where
  left w x a := x (w.1,e.symm (w.2.1,a))
  right w y b := y (w.1,e.symm (w.2.2,b))
  claim w z u v := (e z.2).1 = w.2.1 ∧ (e z.1).1 = w.2.2 ∧
    u (e z.2).2 = true ∧ v (e z.1).2 = true

theorem grouped_correct (e : Fin n ≃ (Fin r × Fin r)) : (grouped e).Solves strict := by
  apply ((grouped e).iff_correct).mpr
  intro x y z
  constructor
  · rintro ⟨w,h₁,h₂,hx,hy⟩
    refine ⟨w.1,?_,?_⟩
    · simpa [grouped,← h₁] using hx
    · simpa [grouped,← h₂] using hy
  · rintro ⟨k,hx,hy⟩
    refine ⟨(k,(e z.2).1,(e z.1).1),rfl,rfl,?_,?_⟩ <;> simp [grouped,hx,hy]

theorem grouped_size (hn : n = r^2) :
    Fintype.card (Worker n r) = n^2 ∧ Fintype.card (Word r) = 2^r := by
  simp only [Worker,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← sq,← hn,sq]
  exact ⟨rfl,True.intro⟩

theorem tight (hn : n = r^2) (strict : Bool) :
    ∃ P : Protocol n (Worker n r) (Word r) (Word r), P.Solves strict ∧
      Fintype.card (Worker n r) = n^2 ∧ Fintype.card (Word r) = 2^r := by
  have he : Fintype.card (Fin n) = Fintype.card (Fin r × Fin r) := by simp [hn,sq]
  exact ⟨grouped (Fintype.equivOfCardEq he),grouped_correct _,grouped_size hn⟩

end StarMasks
#print axioms StarMasks.quartic
#print axioms StarMasks.bottleneck
#print axioms StarMasks.tight
