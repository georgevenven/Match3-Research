import Lemmas.Assembly

private def cubeSplit {m₁ m₂ m : ℕ} (e : Fin m₁ ⊕ Fin m₂ ≃ Fin m) :
    SBCube m ≃ SBCube m₁ × SBCube m₂ :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) Bool)

private theorem tensor_step {m₁ m₂ m : ℕ} (e : Fin m₁ ⊕ Fin m₂ ≃ Fin m)
    {ψ₁ : SBCube m₁ → ℝ} {ψ₂ : SBCube m₂ → ℝ} {d₁ d₂ : ℕ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hnorm₁ : (∑ x, |ψ₁ x|) = 1) (hnorm₂ : (∑ x, |ψ₂ x|) = 1)
    (hval₁ : c₁ ≤ ψ₁ (fun _ => false)) (hval₂ : c₂ ≤ ψ₂ (fun _ => false))
    (hcoeff₁ : ∀ I : Finset (Fin m₁), I.card < d₁ → sbCoeff ψ₁ I = 0)
    (hcoeff₂ : ∀ I : Finset (Fin m₂), I.card < d₂ → sbCoeff ψ₂ I = 0) :
    ∃ ψ : SBCube m → ℝ,
      (∑ x, |ψ x|) = 1 ∧
      c₁ * c₂ ≤ ψ (fun _ => false) ∧
      ∀ I : Finset (Fin m), I.card < d₁ + d₂ → sbCoeff ψ I = 0 := by
  let ψ : SBCube m → ℝ := fun x => ψ₁ (cubeSplit e x).1 * ψ₂ (cubeSplit e x).2
  refine ⟨ψ, ?_, ?_, ?_⟩
  · calc
      (∑ x : SBCube m, |ψ x|)
          = ∑ p : SBCube m₁ × SBCube m₂, |ψ₁ p.1 * ψ₂ p.2| :=
              Fintype.sum_equiv (cubeSplit e) _ _ fun _ => rfl
      _ = ∑ x₁ : SBCube m₁, ∑ x₂ : SBCube m₂, |ψ₁ x₁| * |ψ₂ x₂| := by
              rw [Fintype.sum_prod_type]
              simp_rw [abs_mul]
      _ = (∑ x₁ : SBCube m₁, |ψ₁ x₁|) * (∑ x₂ : SBCube m₂, |ψ₂ x₂|) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 := by rw [hnorm₁, hnorm₂, mul_one]
  · exact mul_le_mul hval₁ hval₂ hc₂ (hc₁.trans hval₁)
  · intro I hI
    let inlEmb : Fin m₁ ↪ Fin m := Function.Embedding.inl.trans e.toEmbedding
    let inrEmb : Fin m₂ ↪ Fin m := Function.Embedding.inr.trans e.toEmbedding
    let I₁ : Finset (Fin m₁) := Finset.univ.filter (fun i => e (Sum.inl i) ∈ I)
    let I₂ : Finset (Fin m₂) := Finset.univ.filter (fun j => e (Sum.inr j) ∈ I)
    have hdisj : Disjoint (I₁.map inlEmb) (I₂.map inrEmb) := by
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rcases Finset.mem_map.mp hk₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hk₂ with ⟨j, _, hj⟩
      have hcontra := e.injective hj
      cases hcontra
    have hunion : I₁.map inlEmb ∪ I₂.map inrEmb = I := by
      ext k
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, inlEmb, inrEmb, Function.Embedding.trans_apply, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply, Equiv.coe_toEmbedding]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
      · intro hk
        cases h : e.symm k with
        | inl i =>
          left
          have heq : e (Sum.inl i) = k := by rw [← h, e.apply_symm_apply]
          exact ⟨i, heq.symm ▸ hk, heq⟩
        | inr j =>
          right
          have heq : e (Sum.inr j) = k := by rw [← h, e.apply_symm_apply]
          exact ⟨j, heq.symm ▸ hk, heq⟩
    have hcard : I₁.card + I₂.card = I.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hchar (x : SBCube m) :
        sbChar I x = sbChar I₁ (cubeSplit e x).1 * sbChar I₂ (cubeSplit e x).2 := by
      unfold sbChar
      rw [← hunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      rfl
    have hsum :
        (∑ x : SBCube m, ψ x * sbChar I x) =
          (∑ x₁ : SBCube m₁, ψ₁ x₁ * sbChar I₁ x₁) *
          (∑ x₂ : SBCube m₂, ψ₂ x₂ * sbChar I₂ x₂) := by
      calc
        (∑ x : SBCube m, ψ x * sbChar I x)
            = ∑ x : SBCube m,
                (ψ₁ (cubeSplit e x).1 * sbChar I₁ (cubeSplit e x).1) *
                (ψ₂ (cubeSplit e x).2 * sbChar I₂ (cubeSplit e x).2) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [hchar x]
                dsimp [ψ]
                ring
        _ = ∑ p : SBCube m₁ × SBCube m₂,
              (ψ₁ p.1 * sbChar I₁ p.1) * (ψ₂ p.2 * sbChar I₂ p.2) :=
              Fintype.sum_equiv (cubeSplit e) _ _ fun _ => rfl
        _ = ∑ x₁ : SBCube m₁, ∑ x₂ : SBCube m₂,
              (ψ₁ x₁ * sbChar I₁ x₁) * (ψ₂ x₂ * sbChar I₂ x₂) :=
              Fintype.sum_prod_type _
        _ = (∑ x₁ : SBCube m₁, ψ₁ x₁ * sbChar I₁ x₁) *
            (∑ x₂ : SBCube m₂, ψ₂ x₂ * sbChar I₂ x₂) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hlt : I₁.card < d₁ ∨ I₂.card < d₂ := by omega
    rcases hlt with h₁ | h₂
    · have hc := hcoeff₁ I₁ h₁
      unfold sbCoeff at hc
      have hz : (∑ x₁ : SBCube m₁, ψ₁ x₁ * sbChar I₁ x₁) = 0 :=
        (div_eq_zero_iff.mp hc).resolve_right (by positivity)
      simp [sbCoeff, hsum, hz]
    · have hc := hcoeff₂ I₂ h₂
      unfold sbCoeff at hc
      have hz : (∑ x₂ : SBCube m₂, ψ₂ x₂ * sbChar I₂ x₂) = 0 :=
        (div_eq_zero_iff.mp hc).resolve_right (by positivity)
      simp [sbCoeff, hsum, hz]

theorem tensor_cube_witness {b q m : ℕ} (hb : 1 ≤ b) (hfit : q*b ≤ m) :
    ∃ ψ : SBCube m → ℝ,
      (∑ x, |ψ x|) = 1 ∧
      (1/4:ℝ)^q ≤ ψ (fun _ => false) ∧
      ∀ I : Finset (Fin m), I.card < q*sbDegree b → sbCoeff ψ I = 0 := by
  induction q generalizing m with
  | zero =>
    let ψ₀ : SBCube m → ℝ := fun x => if x = (fun _ => false) then 1 else 0
    refine ⟨ψ₀, ?_, ?_, ?_⟩
    · have habs : ∀ x : SBCube m, |ψ₀ x| = if x = (fun _ => false) then 1 else 0 := by
        intro x
        by_cases hx : x = (fun _ => false) <;> simp [ψ₀, hx]
      simp [habs]
    · simp [ψ₀]
    · intro I hI
      simp at hI
  | succ q ih =>
    have hbm : b ≤ m := by
      have : 1 * b ≤ (q + 1) * b := Nat.mul_le_mul_right b (Nat.succ_pos q)
      omega
    have hfit' : q * b ≤ m - b := by
      have hq : q * b + b = (q + 1) * b := by rw [Nat.succ_mul]
      omega
    obtain ⟨ψ₁, hnorm₁, hval₁, hcoeff₁⟩ := sb_cube_witness hb
    obtain ⟨ψ₂, hnorm₂, hval₂, hcoeff₂⟩ := ih hfit'
    let e : Fin b ⊕ Fin (m - b) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (by omega : b + (m - b) = m))
    have hval₁' : (1/4 : ℝ) ≤ ψ₁ (fun _ => false) := by linarith
    obtain ⟨ψ, hnorm, hval, hcoeff⟩ :=
      tensor_step e (by positivity : (0 : ℝ) ≤ 1/4) (by positivity : (0 : ℝ) ≤ (1/4 : ℝ)^q)
        hnorm₁ hnorm₂ hval₁' hval₂ hcoeff₁ hcoeff₂
    refine ⟨ψ, hnorm, ?_, ?_⟩
    · rw [pow_succ']
      exact hval
    · intro I hI
      apply hcoeff I
      have hdeg : sbDegree b + q * sbDegree b = (q + 1) * sbDegree b := by
        rw [Nat.succ_mul, Nat.add_comm]
      omega

#print axioms tensor_cube_witness
