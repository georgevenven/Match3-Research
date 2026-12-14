import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

namespace CharacterRoot

theorem represent {A : Type} [AddCommGroup A] [Fintype A] (χ : AddChar A ℂ) (x : A) :
    ∃ r : ZMod (Fintype.card A), ZMod.stdAddChar r = χ x := by
  let n := Fintype.card A
  let u : ℂˣ :=
    ⟨χ x, χ (-x),
      by rw [← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one],
      by rw [← χ.map_add_eq_mul, neg_add_cancel, χ.map_zero_eq_one]⟩
  have hpow : (χ x) ^ n = 1 := by
    rw [← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, χ.map_zero_eq_one]
  have hu : u ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity]
    ext
    simpa [u] using hpow
  obtain ⟨r, hr⟩ :=
    surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar n ⟨u, hu⟩
  refine ⟨r, ?_⟩
  have hval := congrArg (fun w : rootsOfUnity n ℂ => ((w.val : ℂˣ) : ℂ)) hr
  simpa [ZMod.stdAddChar_apply, u] using hval

end CharacterRoot
