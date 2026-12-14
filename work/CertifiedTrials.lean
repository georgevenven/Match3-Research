import MinTrials

/-! Certified trial aggregation: each trial either returns the exact wrap count
or abstains (`none`). Across `r` trials, pick any non-`none` report per wrap
and sum the three wrap counts when all three succeed. -/
noncomputable section
namespace CertifiedTrials
open Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {N r : ℕ}

abbrev Reports (Ω : Type) (N : ℕ) := Fin 3 → Ω → Fin N → Option ℕ

def bad (F : Reports Ω N) (w : Fin 3) (i : Fin N) :=
  univ.filter (fun u => F w u i = none)

def take (f : Fin r → Option ℕ) : Option ℕ :=
  if h : ∃ j, f j ≠ none then f (Classical.choose h) else none

omit [Fintype Ω] in
def run (F : Reports Ω N) (U : Fin r → Ω) (i : Fin N) : Option ℕ :=
  if h : ∀ w : Fin 3, (take (fun j => F w (U j) i)).isSome then
    some (∑ w : Fin 3, (take (fun j => F w (U j) i)).get (h w))
  else
    none

private theorem take_eq_some_of_exists {f : Fin r → Option ℕ} {y : ℕ}
    (h : ∀ j, f j = some y ∨ f j = none) (hex : ∃ j, f j ≠ none) :
    take f = some y := by
  simp only [take, dif_pos hex]
  rcases h (Classical.choose hex) with hy | hnone
  · exact hy
  · exact absurd hnone (Classical.choose_spec hex)

private theorem take_eq_none_of_forall {f : Fin r → Option ℕ}
    (hall : ∀ j, f j = none) :
    take f = none := by
  have hnot : ¬ ∃ j, f j ≠ none := by
    push_neg
    exact hall
  simp [take, hnot]

theorem decode (F : Reports Ω N) (U : Fin r → Ω) (Y : Fin 3 → Fin N → ℕ)
    (h : ∀ w u i, F w u i = some (Y w i) ∨ F w u i = none) :
    (∀ i, run F U i = some (∑ w, Y w i) ∨ run F U i = none) ∧
    (U ∉ MinTrials.failures (bad F) r ↔ ∀ i, run F U i = some (∑ w, Y w i)) := by
  have hrun : ∀ i,
      (∀ w, ∃ j, F w (U j) i ≠ none) → run F U i = some (∑ w, Y w i) := by
    intro i hall
    have htake : ∀ w, take (fun j => F w (U j) i) = some (Y w i) := fun w =>
      take_eq_some_of_exists (fun j => h w (U j) i) (hall w)
    have hsome : ∀ w : Fin 3, (take (fun j => F w (U j) i)).isSome := fun w => by
      simp [htake w]
    simp only [run, dif_pos hsome]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    simp [htake w]
  have hnone : ∀ i,
      (¬ ∀ w, ∃ j, F w (U j) i ≠ none) → run F U i = none := by
    intro i hnot
    push_neg at hnot
    obtain ⟨w, hw⟩ := hnot
    have htw : take (fun j => F w (U j) i) = none := take_eq_none_of_forall hw
    have hnsome : ¬ ∀ w' : Fin 3, (take (fun j => F w' (U j) i)).isSome := by
      intro hs
      have := hs w
      simp [htw] at this
    simp [run, hnsome]
  constructor
  · intro i
    by_cases hall : ∀ w, ∃ j, F w (U j) i ≠ none
    · exact Or.inl (hrun i hall)
    · exact Or.inr (hnone i hall)
  · constructor
    · intro hU i
      apply hrun i
      intro w
      by_contra hnot
      push_neg at hnot
      apply hU
      simp only [MinTrials.failures, mem_biUnion, RepeatBound.fail, bad, mem_filter, mem_univ,
        true_and]
      exact ⟨w, i, hnot⟩
    · intro hall hU
      simp only [MinTrials.failures, mem_biUnion, RepeatBound.fail, bad, mem_filter, mem_univ,
        true_and] at hU
      obtain ⟨w, i, hwi⟩ := hU
      have hnot : ¬ ∀ w', ∃ j, F w' (U j) i ≠ none := by
        push_neg
        exact ⟨w, hwi⟩
      have h1 := hall i
      have h2 := hnone i hnot
      rw [h2] at h1
      exact Option.noConfusion h1

end CertifiedTrials
