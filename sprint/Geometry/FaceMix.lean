import FaceSum

/-! Recover an unweighted subset matrix by allowing a different small
    exceptional set at each column. -/
noncomputable section
namespace MatchPrice
open Finset Module
open scoped Classical

variable {F V E X Y I : Type} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {a b m r k : ℕ}

/-- A column uses a single selected factorization. The row side pays
for all choices. The column side pays only once. -/
lemma Factors.byColumn [Fintype I] (M : I → X → Y → F)
    (h : ∀ i, Factors (M i) a b) (s : Y → I) :
    Factors (fun x y => M (s y) x y) (Fintype.card I * a) b := by
  unfold Factors at h
  choose J inst u v hu hv he using h
  let V' (y : Y) (x : Σ i, J i) := if s y = x.1 then v x.1 y x.2 else 0
  refine ⟨(Σ i, J i), inferInstance, fun x t => u t.1 x t.2, V', ?_, ?_, ?_⟩
  · intro x
    rw [nz_eq,Fintype.sum_sigma]
    have ht := sum_le_sum (s := (univ : Finset I)) (fun i _ => hu i x)
    simpa only [nz_eq,sum_const,smul_eq_mul,card_univ] using ht
  · intro y
    rw [nz_eq, Fintype.sum_sigma, sum_eq_single (s y)]
    · simpa only [V',ite_true,nz_eq] using hv (s y) y
    · intro i _ hi
      simp [V',Ne.symm hi]
    · simp
  · intro x y
    rw [Fintype.sum_sigma,sum_eq_single (s y)]
    · simpa [V'] using he (s y) x y
    · intro i _ hi
      simp [V',Ne.symm hi]
    · simp

namespace Face
variable [DecidableEq E]

/-- A maximal cancellation determines a minimal surviving superset. -/
lemma select {S y : Finset E} (f : Finset E → F) (hy : y ⊆ S)
    (h : f S ≠ 0) (h0 : ∀ T ⊆ S, #T < k → f T = 0) :
    ∃ A ⊆ S, y ⊆ A ∧ k ≤ #A ∧ f A ≠ 0 ∧ ∀ T ⊂ A, y ⊆ T → f T = 0 := by
  let G := S.powerset.filter fun T => y ⊆ T ∧ f T ≠ 0
  have hs : S ∈ G := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hy,h⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image G card ⟨S,hs⟩
  obtain ⟨ha,hya,hne⟩ := mem_filter.mp hA
  have has := mem_powerset.mp ha
  refine ⟨A,has,hya,le_of_not_gt (fun e => hne (h0 A has e)),hne,?_⟩
  intro T ht hyt
  by_contra h1
  exact not_le.mpr (card_lt_card ht)
    (hmin T (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans has),hyt,h1⟩))

variable [Fintype X]

/-- Group all rows agreeing on A. Only r original rows are needed per
group, even if the group has exponentially many members. -/
lemma group {s : X → Finset E} {t : Y → Finset E}
    (u : X → V) (v : Y → V →ₗ[F] F) (hr : finrank F V ≤ r)
    (h : Factors (fun x y => bit F (t y ⊆ s x) * v y (u x)) a b)
    (c : X → F) (A : Finset E) :
    Factors (fun z y => if t y ⊆ A then
      ∑ x, if s x ∩ A = z ∩ A then bit F (t y ⊆ s x) * (c x * v y (u x)) else 0
      else 0) (r*a) b := by
  let P (z : Finset E) : Finset X := {x | s x ∩ A = z ∩ A}
  let vec (z : Finset E) := ∑ x ∈ P z, c x • u x
  have hc (z : Finset E) :
      ∃ (p : Finset X) (w : X → F), #p ≤ r ∧ (∀ x ∈ p, x ∈ P z) ∧
        ∑ x ∈ p, w x • u x = vec z := by
    let g : ↥(P z) → X := Subtype.val
    have hm : vec z ∈ Submodule.span F (Set.range (u ∘ g)) := by
      apply Submodule.sum_mem
      intro x hx
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
    obtain ⟨p,w,hp,hg,he⟩ := fiber_combo u g
      ((Submodule.finrank_le _).trans hr) hm
    exact ⟨p,w,hp,fun x hx => by obtain ⟨i,rfl⟩ := hg x hx; exact i.property,he⟩
  choose p w hp hsub he using hc
  have hh := (h.mixRows p w id hp).scale (fun _ => 1) (fun y => bit F (t y ⊆ A))
  suffices eq : ∀ (z : Finset E) (y : Y),
      (if t y ⊆ A then
        ∑ x, if s x ∩ A = z ∩ A then bit F (t y ⊆ s x) * (c x * v y (u x)) else 0
        else 0) = 1 * (∑ x ∈ p z, w z x * (bit F (t (id y) ⊆ s x) * v (id y) (u x))) *
          bit F (t y ⊆ A) by
    simp_rw [eq]
    exact hh
  intro z y
  by_cases hy : t y ⊆ A
  · have hbit (x : X) (hx : x ∈ P z) : bit F (t y ⊆ s x) = bit F (t y ⊆ z) := by
      have heq := (mem_filter.mp hx).2
      apply bit_iff
      rw [show t y ⊆ s x ↔ t y ⊆ s x ∩ A by simp [subset_inter_iff,hy],heq]
      simp [subset_inter_iff,hy]
    rw [ite_eq_left hy,bit_true _ hy,one_mul,mul_one,← sum_filter]
    change (∑ x ∈ P z, _) = _
    have hv : v y (vec z) = v y (∑ x ∈ p z, w z x • u x) := congrArg _ (he z).symm
    trans bit F (t y ⊆ z) * v y (vec z)
    · unfold vec
      rw [map_sum,Finset.mul_sum]
      exact sum_congr rfl fun x hx => by rw [hbit x hx,map_smul,smul_eq_mul]
    · rw [hv,map_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [id_eq,hbit x (hsub z x hx),map_smul,smul_eq_mul]
      ring
  · simp [hy,bit]
end Face
end MatchPrice
