import ChannelMargins

noncomputable section
namespace WeightedMargins

open Finset

variable {A : Type} [Fintype A] {R n P : ℝ}

def form (w : A → A → ℕ) (f : A → ℂ) : ℂ :=
  ∑ a, ∑ b, (w a b : ℂ) * (f a * f b)

def rounded (R : ℝ) (w : A → A → ℕ) (f : A → ℂ) : ℂ :=
  Grid.qc R (form w f)

private lemma card_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (univ.filter (fun i : Fin m => i.1 < k)).card = k := by
  have hcard : (univ.filter (fun i : Fin m => i.1 < k)).card = (univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi => (⟨i.1, (mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
    · intro _ _
      exact mem_univ _
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, rfl⟩
  simpa using hcard

private lemma form_eq_channel {m : ℕ} (hm : 0 < m) (w : A → A → ℕ)
    (hw : ∀ a b, w a b ≤ m) (h : A → ℂ) :
    ChannelMargins.form (fun x y : A × Fin m => decide (x.2.1 < w x.1 y.1 ∧ y.2.1 = 0))
      (fun x => h x.1) = form w h := by
  unfold ChannelMargins.form form
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  calc (∑ i : Fin m, ∑ y : A × Fin m,
          if decide (i.1 < w a y.1 ∧ y.2.1 = 0) then h a * h y.1 else 0)
      = ∑ i : Fin m, ∑ b : A, ∑ j : Fin m,
          if decide (i.1 < w a b ∧ j.1 = 0) then h a * h b else 0 :=
        sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    _ = ∑ b : A, ∑ i : Fin m, ∑ j : Fin m,
          if decide (i.1 < w a b ∧ j.1 = 0) then h a * h b else 0 := sum_comm
    _ = ∑ b : A, (w a b : ℂ) * (h a * h b) := by
        refine sum_congr rfl fun b _ => ?_
        have hinner : ∀ i : Fin m,
            (∑ j : Fin m, if decide (i.1 < w a b ∧ j.1 = 0) then h a * h b else 0) =
              if i.1 < w a b then h a * h b else 0 := fun i => by
          rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0)
            simp [hne]
          · intro hmem
            exact (hmem (mem_univ _)).elim
        simp_rw [hinner]
        rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_lt (hw a b)]

theorem bound (hr : 4 ≤ R) (hn : 1 ≤ n) (hp : 1 ≤ P)
    (hk : (Fintype.card A : ℝ) * P * (n + 1) ≤ R)
    (w : A → A → ℕ) (hw : ∀ a b, (w a b : ℝ) ≤ P)
    (f g : A → ℂ) (hg : ∀ a, ‖g a‖ ≤ n) (he : ∀ a, ‖f a - g a‖ ≤ 1 / R ^ 8) :
    ‖rounded R w f‖ ≤ 4 * R ^ 2 ∧ ‖rounded R w f - form w g‖ ≤ 1 / R ^ 4 := by
  let m : ℕ := Nat.floor P
  have hm_pos : 0 < m := by
    have : 1 ≤ m := Nat.le_floor (by simpa using hp)
    omega
  have hm_le : (m : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hwm : ∀ a b, w a b ≤ m := fun a b => Nat.le_floor (hw a b)
  have hk' : (Fintype.card (A × Fin m) : ℝ) * (n + 1) ≤ R := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hK0 : (0 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ n + 1 := by linarith
    have h1 : (Fintype.card A : ℝ) * (m : ℝ) ≤ (Fintype.card A : ℝ) * P :=
      mul_le_mul_of_nonneg_left hm_le hK0
    have h2 : (Fintype.card A : ℝ) * (m : ℝ) * (n + 1) ≤ (Fintype.card A : ℝ) * P * (n + 1) :=
      mul_le_mul_of_nonneg_right h1 hn0
    linarith
  let w' : (A × Fin m) → (A × Fin m) → Bool :=
    fun x y => decide (x.2.1 < w x.1 y.1 ∧ y.2.1 = 0)
  have hbound :=
    ChannelMargins.bound hr hn hk' w' (fun x => f x.1) (fun x => g x.1)
      (fun x => hg x.1) (fun x => he x.1)
  have hform_f : ChannelMargins.form w' (fun x => f x.1) = form w f :=
    form_eq_channel hm_pos w hwm f
  have hform_g : ChannelMargins.form w' (fun x => g x.1) = form w g :=
    form_eq_channel hm_pos w hwm g
  have hround : ChannelMargins.rounded R w' (fun x => f x.1) = rounded R w f := by
    unfold ChannelMargins.rounded rounded
    rw [hform_f]
  rwa [hround, hform_g] at hbound

end WeightedMargins
