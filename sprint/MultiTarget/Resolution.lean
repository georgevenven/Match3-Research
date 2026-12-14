import Rectangle
/-!
Resolution is required only on a representative with the correct mixed
differences. Arbitrary row-only and column-only terms and a separate threshold
per output can subsequently be added using any precision.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
variable {n L d : ℕ} {strict : Bool} {T : Signals n}
variable {P Q : Response n L} {θ : Edge n → ℝ}

theorem two_fresh (hn : 4 ≤ n) (x y : Edge n) :
    ∃ k l, Fresh x y k ∧ Fresh x y l ∧ k ≠ l := by
  let V : Finset (Fin n) := {x.2,y.1}
  have hv : V.card ≤ 2 := by
    exact (card_insert_le x.2 {y.1}).trans (by simp)
  have h₁ := card_sdiff_add_card_eq_card (subset_univ V)
  rw [card_univ,Fintype.card_fin] at h₁
  have h₂ : 1 < (univ \ V).card := by omega
  obtain ⟨k,hk,l,hl,he⟩ := one_lt_card.mp h₂
  simp only [V, mem_sdiff, mem_univ, true_and,mem_insert,mem_singleton,not_or] at hk hl
  exact ⟨k,l,hk,hl,he⟩

/-- A different step size may be used for each output. -/
def Grid (Q : Response n L) (steps : ℝ) : Prop :=
  ∀ z, ∃ δ : ℝ, 0 < δ ∧ ∀ X Y, ∃ t : ℤ, |(t:ℝ)| ≤ steps ∧ Q X Y z = (t:ℝ)*δ

theorem Grid.resolution {steps : ℝ} (h : Grid Q steps) (z : Edge n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X X' Y Y',
      (cycle Q X X' Y Y' z ≠ 0 → δ ≤ |cycle Q X X' Y Y' z|) ∧
      cycle Q X X' Y Y' z ≤ 4 * steps * δ := by
  obtain ⟨δ,hd,ht⟩ := h z
  refine ⟨δ,hd,?_⟩
  intro X X' Y Y'
  obtain ⟨a,ha,ea⟩ := ht X Y
  obtain ⟨b,hb,eb⟩ := ht X' Y'
  obtain ⟨c,hc,ec⟩ := ht X Y'
  obtain ⟨u,hu,eu⟩ := ht X' Y
  let k := a+b-c-u
  have he : cycle Q X X' Y Y' z = (k:ℝ)*δ := by
    rw [cycle,ea,eb,ec,eu]
    unfold k
    push_cast
    ring
  rw [he]
  constructor
  · intro h₀
    have hk : k ≠ 0 := by intro hk; simp [hk] at h₀
    have hs : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [abs_mul,abs_of_pos hd]
    exact le_mul_of_one_le_left hd.le hs
  · apply mul_le_mul_of_nonneg_right _ hd.le
    unfold k
    push_cast
    linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hu).1]

lemma unit_cycle (T : Signals n) (x y z : Edge n) :
    cycle (score T) (repeated L x 1) (repeated L x 0)
      (repeated L y 1) (repeated L y 0) z = T x y z := by
  unfold cycle
  rw [one_score,empty_score]
  simp [score,repeated,cell,Fin.sum_univ_succ]

lemma full_cycle (T : Signals n) (z : Edge n) (k l : Fin n) :
    cycle (score T) (repeated L (z.2,k) (L+1)) (repeated L (z.2,l) (L+1))
      (repeated L (k,z.1) (L+1)) (repeated L (l,z.1) (L+1)) z =
    ((L:ℝ)+1)^2 * gap T z k l := by
  simp only [cycle,full_score,gap]
  ring

/-- No assumption on either separate-side function used in P or Q. -/
theorem Solves.quiet (h : Solves P d strict θ) (hm : Mixed P T) (hq : Mixed Q T)
    {steps : ℝ} (grid : Grid Q steps) (hn : 4 ≤ n) (budget : 4 * steps ≤ dynamicFactor L) :
    Quiet T := by
  intro x y z bad
  by_contra nz
  obtain ⟨k,l,hk,hl,he⟩ := two_fresh hn x y
  have H := h.suppress hm (by omega) bad hk hl he
  obtain ⟨δ,hδ,hc⟩ := grid.resolution z
  have lo := (hc (repeated L x 1) (repeated L x 0)
    (repeated L y 1) (repeated L y 0)).1
  rw [hq,unit_cycle] at lo
  have hi := (hc (repeated L (z.2,k) (L+1)) (repeated L (z.2,l) (L+1))
    (repeated L (k,z.1) (L+1)) (repeated L (l,z.1) (L+1))).2
  rw [hq,full_cycle] at hi
  apply (not_lt_of_ge hi)
  calc
    _ ≤ dynamicFactor L * δ := mul_le_mul_of_nonneg_right budget hδ.le
    _ ≤ dynamicFactor L * |T x y z| :=
      mul_le_mul_of_nonneg_left (lo nz) (by unfold dynamicFactor; positivity)
    _ < _ := by
      rw [dynamicFactor,mul_assoc]
      exact mul_lt_mul_of_pos_left H (by positivity)

/-- Each fiber can lose at most one true entry. -/
def Almost (T : Signals n) : Prop :=
  ∀ i j k l, gains T i j k = 0 → gains T i j l = 0 → k = l

theorem Solves.almost (h : Solves P d strict θ) (hm : Mixed P T) (hn : 3 ≤ n)
    (h₀ : Quiet T) : Almost T := by
  intro i j k l hk hl
  by_contra he
  have hg := h.gap_pos hm hn (j,i) he
  have e₁ := h₀ (i,k) (l,j) (j,i) (fun h => he h.1)
  have e₂ := h₀ (i,l) (k,j) (j,i) (fun h => he h.1.symm)
  unfold gains at hk hl
  simp [gap,hk,hl,e₁,e₂] at hg

end MultiTarget.Signed
#print axioms MultiTarget.Signed.Solves.quiet
#print axioms MultiTarget.Signed.Solves.almost
