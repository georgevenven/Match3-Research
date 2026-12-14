import RepeatBound

/-! For each of three wrap targets and each row, take the least measured
upper count. Different targets and rows may choose different samples.
One independent seed is shared by all rows and wraps of a trial. -/
noncomputable section
namespace MinTrials
open scoped Classical
open Finset
variable {Ω : Type} [Fintype Ω] {N r : ℕ}

abbrev Scores (Ω : Type) (N : ℕ) := Fin 3 → Ω → Fin N → ℕ
def best [NeZero r] (f : Fin r → ℕ) := univ.inf' univ_nonempty f

theorem le_best [NeZero r] {n : ℕ} {f : Fin r → ℕ} (h : ∀ j, n ≤ f j) : n ≤ best f :=
  le_inf' univ_nonempty _ (fun j _ => h j)

theorem best_le [NeZero r] (f : Fin r → ℕ) (j : Fin r) : best f ≤ f j :=
  inf'_le _ (mem_univ j)

theorem best_pos [NeZero r] (f : Fin r → ℕ) : 0 < best f ↔ ∀ j, 0 < f j :=
  ⟨fun h j => h.trans_le (best_le f j), fun h => le_best (n:=1) h⟩

def solve [NeZero r] (F : Scores Ω N) (U : Fin r → Ω) (i : Fin N) :=
  ∑ w, best (fun j => F w (U j) i)

omit [Fintype Ω] in
theorem boolean [NeZero r] (F : Scores Ω N) (U : Fin r → Ω) (i : Fin N) :
    0 < solve F U i ↔ ∃ w, ∀ j, 0 < F w (U j) i := by
  simp only [solve,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,true_and,best_pos]

def failures (A : Fin 3 → Fin N → Finset Ω) (r : ℕ) :=
  univ.biUnion (fun w => RepeatBound.fail (A w) r)

theorem aggregate [NeZero r] (F : Scores Ω N) (A : Fin 3 → Fin N → Finset Ω)
    (Y : Fin 3 → Fin N → ℕ) (lo : ∀ w u i, Y w i ≤ F w u i)
    (good : ∀ w u i, u ∉ A w i → F w u i = Y w i) (U : Fin r → Ω) :
    (∀ i, (∑ w, Y w i) ≤ solve F U i) ∧
    (U ∉ failures A r → ∀ i, solve F U i = ∑ w, Y w i) := by
  constructor
  · exact fun i => sum_le_sum fun w _ => le_best fun j => lo w (U j) i
  intro h i
  apply sum_congr rfl
  intro w hw
  have h' : ∃ j, U j ∉ A w i := by
    by_contra! h'
    apply h
    simp only [failures,mem_biUnion,RepeatBound.fail,mem_filter,mem_univ,true_and]
    exact ⟨w,i,h'⟩
  obtain ⟨j,hj⟩ := h'
  exact le_antisymm ((best_le _ j).trans_eq (good w _ i hj)) (le_best fun l => lo w (U l) i)

theorem few (A : Fin 3 → Fin N → Finset Ω) (r : ℕ)
    (ha : ∀ w i, #(A w i) * 2 ≤ Fintype.card Ω) :
    #(failures A r) * 2^r ≤ 3*N*(Fintype.card Ω)^r := by
  classical
  calc
    _ ≤ (∑ w, #(RepeatBound.fail (A w) r))*2^r := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ w, #(RepeatBound.fail (A w) r)*2^r := sum_mul _ _ _
    _ ≤ ∑ _w : Fin 3, N*(Fintype.card Ω)^r := by
      refine sum_le_sum fun w _ => ?_
      simpa using RepeatBound.bound (B:=2) (D:=1) (A w) r (fun i => by simpa using ha w i)
    _ = 3*N*(Fintype.card Ω)^r := by simp [mul_assoc]

end MinTrials
