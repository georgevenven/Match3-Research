import Carry
import Mathlib.Tactic.Ring

/-!
A counting lemma for odd multiply-shift. Translating the seed by a
moves its product by exactly S. Each interval of length S contains at
most one product among D translations, even if the product is not
uniform on ZMod M. The proof works by an explicit injection.
-/
noncomputable section
namespace OrbitPacking
open Finset Carry
variable {M S D L : ℕ} [NeZero M]

omit [NeZero M] in
theorem inject (z o a : ZMod M) (ha : 2*z*a = (S:ZMod M)) (hs : 0 < S) (hm : M = S*D)
    (u u' : ZMod M) (r r' : Fin D) (v v' : ℕ)
    (hv : mult u*z+o = (v:ZMod M)) (hv' : mult u'*z+o = (v':ZMod M))
    (he : u + (r.val:ZMod M)*a = u' + (r'.val:ZMod M)*a)
    (hh : v/S = v'/S) : u = u' ∧ r = r' := by
  have h : ((S*r.val+v : ℕ) : ZMod M) = ((S*r'.val+v' : ℕ) : ZMod M) := by
    push_cast
    rw [← ha,← hv,← hv']
    unfold mult
    linear_combination 2*z*he
  have hh' := Nat.ModEq.of_dvd (show S ∣ M from ⟨D,hm⟩)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  change (S*r.val+v)%S = (S*r'.val+v')%S at hh'
  rw [Nat.mul_add_mod,Nat.mul_add_mod] at hh'
  have hev : v = v' := by
    have h₁ := Nat.div_add_mod v S
    rw [hh,hh'] at h₁
    exact h₁.symm.trans (Nat.div_add_mod v' S)
  subst v'
  rw [Nat.cast_add,Nat.cast_add,add_left_inj] at h
  have ht (i : Fin D) : S*i.val < M := (Nat.mul_lt_mul_of_pos_left i.isLt hs).trans_eq hm.symm
  have hr : r = r' := by
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hs
    simpa only [ZMod.val_natCast_of_lt (ht r),ZMod.val_natCast_of_lt (ht r')] using
      congrArg ZMod.val h
  subst r'
  exact ⟨add_right_cancel he,rfl⟩

theorem count (A : Finset (ZMod M)) (z o a : ZMod M)
    (ha : 2*z*a = (S:ZMod M)) (hs : 0 < S) (hm : M = S*D)
    (hA : ∀ u ∈ A, ∃ v : ℕ, v < L*S ∧ mult u*z+o = (v:ZMod M)) :
    #A * D ≤ L * M := by
  choose v hv hv' using fun u : ↥A => hA u u.property
  let f : ↥A × Fin D → ZMod M × Fin L :=
    fun p => (p.1.val + (p.2.val:ZMod M)*a,⟨v p.1/S,(Nat.div_lt_iff_lt_mul hs).mpr (hv p.1)⟩)
  have hf : Function.Injective f := by
    rintro ⟨u,r⟩ ⟨u',r'⟩ he
    obtain ⟨hu,hr⟩ := inject z o a ha hs hm u.val u'.val r r' (v u) (v u')
      (hv' u) (hv' u') (congrArg Prod.fst he) (congrArg (fun p => p.2.val) he)
    exact Prod.ext (Subtype.ext hu) hr
  rw [mul_comm L]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ZMod.card]
    using Fintype.card_le_of_injective f hf

end OrbitPacking
