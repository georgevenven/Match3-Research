import AP
import Triangle

/-!
Lift a finite sum of simple tensors to a single triangle. Step labels
from a progression-free map force consistency of the three local choices.
-/
noncomputable section
namespace Arithmetic.ModSlice
open Finset
open Arithmetic.AP

variable {K I J : Type*} [Field K] {D : ℕ} [Fintype J]

/-- Accept an incident pair if it is the pair for a chosen label. -/
def site (x y : J → Fin D) (f : J → I → K) (i : I) (u v : Fin D) : K :=
  ∑ r, if u = x r ∧ v = y r then f r i else 0

def packed (x y z : J → Fin D) (f g h : J → I → K) : Triangle I K where
  a := D
  b := D
  c := D
  X := site x y f
  Y := site x z g
  Z := site y z h

theorem move_sum {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (F : U → V → W → J → K) :
    ∑ u, ∑ v, ∑ w, ∑ r, F u v w r = ∑ r, ∑ u, ∑ v, ∑ w, F u v w r := by
  rw [sum_comm (γ := J)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (γ := J)]
  apply sum_congr rfl
  intro v _
  exact sum_comm

theorem pack_eval (x y z : J → Fin D)
    (hc : ∀ r s t, (x r = x s ∧ y r = y t ∧ z s = z t) ↔ r = s ∧ s = t)
    (f g h : J → I → K) (i j k : I) :
    (packed x y z f g h).eval i j k = ∑ r, f r i * g r j * h r k := by
  classical
  let F (u v w : Fin D) (r s t : J) : K :=
    (if u = x r ∧ v = y r then f r i else 0) *
    (if u = x s ∧ w = z s then g s j else 0) *
    (if v = y t ∧ w = z t then h t k else 0)
  have hf (r s t : J) :
      ∑ u, ∑ v, ∑ w, F u v w r s t =
        if r = s ∧ s = t then f r i * g s j * h t k else 0 := by
    simp only [← hc r s t]
    simp only [F, ite_and, ite_mul, mul_ite, mul_zero, zero_mul]
    simp [sum_ite_irrel]
    by_cases hx : x r = x s <;> by_cases hy : y r = y t <;> by_cases hz : z s = z t <;>
      simp_all only [ite_false, eq_comm, if_pos]
  calc
    _ = ∑ u, ∑ v, ∑ w, ∑ r, ∑ s, ∑ t, F u v w r s t := by
      simp only [Triangle.eval, packed, site, F, sum_mul]
      simp only [mul_sum, sum_mul]
      iterate 4
        apply sum_congr rfl
        intro _ _
      exact sum_comm
    _ = ∑ r, ∑ s, ∑ t, ∑ u, ∑ v, ∑ w, F u v w r s t := by
      rw [move_sum]
      apply sum_congr rfl
      intro r _
      rw [move_sum]
      apply sum_congr rfl
      intro s _
      exact move_sum _
    _ = _ := by simp [hf, ite_and, sum_ite_irrel]

variable {H : ℕ} {a : J → ℕ}

def leftIdx (_a : J → ℕ) (p : Fin H × J) : Fin (3*H) :=
  ⟨p.1.val, by omega⟩

def midIdx (ha : ∀ j, a j < H) (p : Fin H × J) : Fin (3*H) :=
  ⟨p.1.val + a p.2, by have := ha p.2; omega⟩

def rightIdx (ha : ∀ j, a j < H) (p : Fin H × J) : Fin (3*H) :=
  ⟨p.1.val + 2*a p.2, by have := ha p.2; omega⟩

omit [Fintype J] in
theorem ap_consistency (ha : ∀ j, a j < H) (hap : APFreeMap a)
    (r s t : Fin H × J) :
    (leftIdx a r = leftIdx a s ∧ midIdx ha r = midIdx ha t ∧ rightIdx ha s = rightIdx ha t)
      ↔ r = s ∧ s = t := by
  constructor
  · rintro ⟨hx,hy,hz⟩
    simp only [leftIdx, midIdx, rightIdx, Fin.mk.injEq] at hx hy hz
    have hs := (hap r.2 t.2 s.2).mp (by omega)
    have hh : r.1.val = t.1.val := by rw [hs.1] at hy; omega
    exact ⟨Prod.ext (Fin.ext hx) (hs.1.trans hs.2),
      Prod.ext (Fin.ext (hx.symm.trans hh)) hs.2.symm⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem ap_pack (ha : ∀ j, a j < H) (hap : APFreeMap a)
    (f g h : Fin H × J → I → K) :
    ∃ P : Triangle I K, P.volume = (3*H)^3 ∧
      ∀ i j k, P.eval i j k = ∑ r, f r i * g r j * h r k := by
  refine ⟨packed (leftIdx a) (midIdx ha) (rightIdx ha) f g h,?_,
    pack_eval _ _ _ (ap_consistency ha hap) f g h⟩
  simp only [Triangle.volume, packed]
  ring

#print axioms Arithmetic.ModSlice.pack_eval
#print axioms Arithmetic.ModSlice.ap_consistency
#print axioms Arithmetic.ModSlice.ap_pack
end Arithmetic.ModSlice
