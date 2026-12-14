import AffineExample
import BentExample
import MomentTheorem

/-! The conditional bound can be constant even when every high digit is distinct.
A second family with the same low injectivity needs a linear bound in this method. -/
noncomputable section
namespace MomentExamples
open Finset Balanced FourierLayer MomentDecode CountOracle
variable {N : ℕ} [NeZero N]

theorem dense (mode : Mode) (hn : 3 ≤ N) (h3 : 3 ∣ N) (d : Bool) :
    Function.Injective (fun i : Fin N => AffineExample.x i / N) ∧
    small 2 (N:=N) AffineExample.x ∧
    MomentTheorem.two mode (halves (N:=N) (by omega)) d (N^3) 2 AffineExample.x =
      spec (policy d) (N^3) AffineExample.x := by
  have h : small 2 (N:=N) AffineExample.x := by
    intro i
    rw [support_eq]
    exact AffineExample.support hn _
  exact ⟨(AffineExample.injective hn).2,h,MomentTheorem.two_layers mode (by omega) d
    (dvd_pow_self N (by decide : (3:ℕ) ≠ 0)) _ (fun j => (AffineExample.bounds hn h3 j).1)
    h (AffineExample.injective hn).1⟩

def hits (N : ℕ) :=
  (univ : Finset (Fin N × Fin N × Fin N)).filter fun v =>
    v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2 ∧
    (AffineExample.x v.1 + AffineExample.x v.2.1 + AffineExample.x v.2.2) % N^3 = 0

omit [NeZero N] in
theorem many (hn : 6 ≤ N) (h3 : 3 ∣ N) : (N/6)^2 ≤ #(hits N) := by
  let f : Fin (N/6) × Fin (N/6) → Fin N × Fin N × Fin N :=
    fun i => (⟨i.1.val,by omega⟩, ⟨N/6+i.2.val,by omega⟩, ⟨N-(i.1.val+(N/6+i.2.val)),by omega⟩)
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg (fun w => (w.1.val,w.2.1.val)) hij
    simp only [f,Prod.mk.injEq,add_right_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hs : univ.image f ⊆ hits N := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    simp only [hits,mem_filter,mem_univ,true_and,AffineExample.hit_iff (by omega : 3 ≤ N) h3,f]
    refine ⟨?_,?_,?_,by omega⟩ <;> intro h <;> have := congrArg Fin.val h <;>
      simp only at this <;> omega
  simpa only [card_image_of_injective _ hf,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
    using card_le_card hs

theorem obstruction (hn : 2 ≤ N) :
    (∀ i : Fin N, BentExample.x i < N^3) ∧
    Function.Injective (fun i : Fin N => BentExample.x i % N) ∧
    ∀ S, small S (N:=N) BentExample.x → N/2 ≤ S := by
  refine ⟨fun i => (BentExample.bounds hn i).1,?_,?_⟩
  · intro i j h
    simp only [(BentExample.bounds hn _).2.1] at h
    exact Fin.ext h
  · intro S hs
    have h := hs 0
    rw [support_eq,show BentExample.x (0:Fin N) = 0 by simp [BentExample.x]] at h
    simp only [zero_add] at h
    exact (BentExample.sparse_fails hn).trans h

end MomentExamples
