import Resolution

/-!
Turn the simultaneous label test into a finite weighted multiplication
problem. At least n²(n-1) coefficients survive and every off-support entry is zero.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset OAI.LinearAlgebra.MatrixExponent.Rectangle
open scoped Classical
variable {n L d : ℕ} {strict : Bool} {T : Signals n}
variable {P Q : Response n L} {θ : Edge n → ℝ}

lemma Almost.row (ha : Almost T) (i j : Fin n) :
    n - 1 ≤ ∑ k, if gains T i j k = 0 then 0 else 1 := by
  let p := fun k => gains T i j k = 0
  have hs : (univ.filter p).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun k hk l hl => ha i j k l (mem_filter.mp hk).2 (mem_filter.mp hl).2
  have he := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ,Fintype.card_fin] at he
  have hh : n - 1 ≤ (univ.filter (fun k => ¬p k)).card := by omega
  simpa only [card_filter,ite_not,p] using hh

theorem Almost.density (ha : Almost T) :
    n^2 * (n-1) ≤ supportSize (gains T) := by
  calc
    _ = ∑ _j : Fin n, ∑ _i : Fin n, (n-1) := by simp; ring
    _ ≤ _ := by
      unfold supportSize
      exact sum_le_sum fun j _ => sum_le_sum fun i _ => ha.row i j

theorem Solves.density (h : Solves P d strict θ) (hm : Mixed P T) (hq : Mixed Q T)
    {steps : ℝ} (grid : Grid Q steps) (hn : 4 ≤ n) (budget : 4*steps ≤ dynamicFactor L) :
    Quiet T ∧ n^2*(n-1) ≤ supportSize (gains T) := by
  have h₀ := h.quiet hm hq grid hn budget
  exact ⟨h₀,(h.almost hm (by omega) h₀).density⟩

variable {W : Type} [Fintype W]

/-- The additive correction may use each input list in full and can depend on z.
    It need not be a linear function, differentiable or finitely quantized. -/
def Sketch.plus (S : Sketch n W) (f g : ListOf n L → Edge n → ℝ) : Response n L :=
  fun X Y z => S.compute X Y z + f X z + g Y z

theorem Sketch.mixed (S : Sketch n W) (f g : ListOf n L → Edge n → ℝ) :
    Mixed (S.plus f g) S.kernel := by
  unfold Sketch.plus
  simp_rw [evaluation]
  exact with_sides S.kernel f g

theorem Sketch.density {S : Sketch n W} {f g : ListOf n L → Edge n → ℝ}
    (h : Solves (S.plus f g) d strict θ) {steps : ℝ}
    (grid : Grid (fun (X Y : ListOf n L) z => S.compute X Y z) steps)
    (hn : 4 ≤ n) (budget : 4*steps ≤ dynamicFactor L) :
    Quiet S.kernel ∧ n^2*(n-1) ≤ supportSize (gains S.kernel) := by
  have e : Mixed (fun (X Y : ListOf n L) z => S.compute X Y z) S.kernel := by
    simp_rw [evaluation]; exact fun _ _ _ _ _ => rfl
  exact h.density (S.mixed f g) e grid hn budget

end MultiTarget.Signed
#print axioms MultiTarget.Signed.Solves.density
#print axioms MultiTarget.Signed.Sketch.density
