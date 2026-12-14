import Physical

/-!
A distinguished sender carries three ticks. Its normalized contribution
is exactly one tick when it is the unique high score and zero otherwise.
The same dyadic logit and value work in both attention primitives.
-/
noncomputable section
namespace Arithmetic.TickGate
open Finset PosFree BucketNet
open scoped Classical
variable {n L : ℕ} {g R : ℝ}

/-- The second score is -g, with total unrounded low-score mass in [1.5,2]. -/
def Calibrated (n : ℕ) (g : ℝ) : Prop :=
  3/2 ≤ (n:ℝ) * Real.exp (-g) ∧ (n:ℝ) * Real.exp (-g) ≤ 2

theorem calibration (hn : 10 ≤ n) :
    ∃ k : ℕ, k ≤ 2*n ∧ Calibrated n ((k:ℝ)/4) := by
  let P := fun k : ℕ => (n:ℝ) ≤ 2 * Real.exp ((k:ℝ)/4)
  have he : P (2*n) := by
    unfold P
    push_cast
    linarith [Real.add_one_le_exp (2*(n:ℝ)/4)]
  have hex : ∃ k, P k := ⟨_,he⟩
  let k := Nat.find hex
  have h := Nat.find_spec hex
  change (n:ℝ) ≤ 2 * Real.exp ((k:ℝ)/4) at h
  have hk : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega] at h
    norm_num at h
    omega
  have hprev := Nat.find_min hex (show k - 1 < Nat.find hex by change k - 1 < k; omega)
  change ¬(n:ℝ) ≤ 2 * Real.exp (((k-1:ℕ):ℝ)/4) at hprev
  rw [Nat.cast_sub hk,Nat.cast_one] at hprev
  have ha : 3/4 ≤ Real.exp (-(1:ℝ)/4) := by
    linarith [Real.add_one_le_exp (-(1:ℝ)/4)]
  rw [show ((k:ℝ)-1)/4 = (k:ℝ)/4 + -(1:ℝ)/4 by ring,Real.exp_add] at hprev
  refine ⟨k,Nat.find_min' hex he,?_⟩
  rw [Calibrated,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  exact ⟨by nlinarith [Real.exp_pos ((k:ℝ)/4)],h⟩

def Close (S : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ x, 0 ≤ x → 0 ≤ r x ∧ r x ≤ x ∧ x ≤ r x + 1/S

theorem exact_close {S : ℝ} (hs : 0 < S) : Close S id := by
  intro x hx
  exact ⟨hx,le_rfl,le_add_of_nonneg_right (by positivity)⟩

theorem grid_close (hr : 4 ≤ R) : Close (R^192) (Grid.q R) := by
  intro x hx
  refine ⟨Grid.q_nonneg hr hx, Grid.q_le hr _, ?_⟩
  linarith only [(abs_le.mp (Grid.q_err hr x)).1]

private theorem high_calc {m D S : ℝ} (hm : 10 ≤ m) (hs : 16*m ≤ S)
    (hD : 2 ≤ D) (hD' : m*D ≤ 3*m-2) {r : ℝ → ℝ} (hr : Close S r) :
    1 ≤ 3*r (1/D) ∧ 3*r (1/D) < 2 := by
  have hpos : 0 < D := by linarith
  have hspos : 0 < S := by linarith
  have hmpos : 0 < m := by linarith
  obtain ⟨_,hhi,hlo⟩ := hr (1/D) (by positivity)
  have hdu : D ≤ 3 := le_of_mul_le_mul_left (by linarith : m*D ≤ m*3) hmpos
  have h1 : 1/D ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hD
  have h2 : (1:ℝ)/3 + 1/S ≤ 1/D := by
    rw [le_div_iff₀ hpos,add_mul,show 1/S*D = D/S by ring]
    have ha : D/S ≤ 3/(16*m) := div_le_div₀ (by norm_num) hdu (by positivity) hs
    have hb : 3/(16*m) ≤ 1 - (1/3)*D := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  constructor <;> linarith

private theorem low_calc {D S : ℝ} (hD : 3 < D) {r : ℝ → ℝ} (hr : Close S r) :
    0 ≤ 3*r (1/D) ∧ 3*r (1/D) < 1 := by
  have hpos : 0 < D := by linarith
  have ht : 1/D < 1/3 := one_div_lt_one_div_of_lt (by norm_num) hD
  obtain ⟨h0,h1,_⟩ := hr (1/D) (by positivity)
  constructor <;> linarith

private theorem mass (S : ℝ) (hn : 10 ≤ n) (hs : 16*(n:ℝ) ≤ S)
    {β : ℝ} (hb : 7/5 ≤ (n:ℝ)*β) (hb' : (n:ℝ)*β ≤ 2)
    (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A)
    {r : ℝ → ℝ} (hr : Close S r) :
    let D := ∑ j : Fin n, if j ∈ A then (1:ℝ) else β
    if ∃ j ∈ A, j ≠ a then 0 ≤ 3*r (1/D) ∧ 3*r (1/D) < 1
    else 1 ≤ 3*r (1/D) ∧ 3*r (1/D) < 2 := by
  have hn' : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  have hbn : 0 ≤ β := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (n:ℝ)*β) (by linarith : (0:ℝ) < n)
  have hbu : β ≤ 1/5 := by nlinarith
  have hd : (∑ j : Fin n, if j ∈ A then (1:ℝ) else β) =
      (n:ℝ)*β + A.card*(1-β) := by
    have eq (j : Fin n) : (if j ∈ A then (1:ℝ) else β) = β + (if j ∈ A then 1-β else 0) := by
      split <;> ring
    simp_rw [eq]
    rw [sum_add_distrib,← sum_filter]
    simp
    ring
  rw [hd]
  dsimp only
  split
  · rename_i h
    obtain ⟨j,hj,hj'⟩ := h
    have hcard : (2:ℝ) ≤ A.card := by
      exact_mod_cast (show 2 ≤ A.card from one_lt_card.mpr ⟨j,hj,a,ha,hj'⟩)
    have hb2 : 2*β ≤ (n:ℝ)*β/5 := by nlinarith
    apply low_calc _ hr
    nlinarith
  · rename_i h
    have he : A = {a} := by
      ext j
      rw [mem_singleton]
      exact ⟨fun hj => by_contra (fun hne => h ⟨j,hj,hne⟩),fun e => e.symm ▸ ha⟩
    rw [he,card_singleton,Nat.cast_one]
    apply high_calc hn' hs _ _ hr
    · linarith
    · nlinarith

def logit (A : Finset (Fin n)) (g : ℝ) (j : Fin n) := if j ∈ A then (0:ℝ) else -g
def mark (a : Fin n) (R : ℝ) (j : Fin n) := if j = a then 3/R^192 else 0

private theorem tick_calc (hn : 10 ≤ n) (hR : 4 ≤ R) (hs : 16*(n:ℝ) ≤ R^192)
    (hg : Calibrated n g) (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A)
    {r : ℝ → ℝ} (hr : Close (R^192) r) (hr1 : r 1 = 1) :
    Grid.q R (r (1 / ∑ j, r (Real.exp (logit A g j))) * (3/R^192)) =
      if ∃ j ∈ A, j ≠ a then 0 else 1/R^192 := by
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < R^192 := by positivity
  let β := r (Real.exp (-g))
  have hne : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlo : (n:ℝ)*(1/R^192) ≤ 1/16 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hS0 (by norm_num)]
    linarith only [hs]
  obtain ⟨_,hhi,hlo'⟩ := hr _ (Real.exp_pos (-g)).le
  have hb : 7/5 ≤ (n:ℝ)*β := by
    unfold β
    linarith only [hg.1,hlo,mul_le_mul_of_nonneg_left hlo' (Nat.cast_nonneg (α := ℝ) n)]
  have hb' : (n:ℝ)*β ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hhi (by positivity)) hg.2
  have he (j : Fin n) : r (Real.exp (logit A g j)) =
      if j ∈ A then (1:ℝ) else β := by
    unfold logit
    split <;> simp [hr1,β]
  have hm := mass _ hn hs hb hb' A a ha hr
  simp_rw [he]
  let D := ∑ j : Fin n, if j ∈ A then (1:ℝ) else β
  change Grid.q R (r (1/D) * (3/R^192)) = _
  rw [Grid.q, mul_assoc,div_mul_cancel₀ _ hS0.ne',mul_comm _ (3:ℝ)]
  dsimp only at hm
  by_cases hh : ∃ j ∈ A, j ≠ a
  · rw [if_pos hh] at hm ⊢
    have ht : ⌊3 * r (1/D)⌋ = 0 := Int.floor_eq_zero_iff.mpr hm
    rw [ht,Int.cast_zero,zero_div]
  · rw [if_neg hh] at hm ⊢
    have ht : ⌊3 * r (1/D)⌋ = 1 := Int.floor_eq_iff.mpr (by
      rw [Int.cast_one,show (1:ℝ) + 1 = 2 by norm_num]; exact hm)
    rw [ht,Int.cast_one]

theorem probe (hn : 10 ≤ n) (hL : 2 ≤ L) (hnL : n ≤ 2^L)
    {P : Primitive} (hP : EitherGrid P L)
    (hg : Calibrated n g) (A : Finset (Fin n)) (a : Fin n) (ha : a ∈ A) :
    P.eval (logit A g) (mark a ((2:ℝ)^L)) =
      if ∃ j ∈ A, j ≠ a then 0 else 1/((2:ℝ)^L)^192 := by
  let R := (2:ℝ)^L
  have hR : 4 ≤ R := le_trans (by norm_num : (4:ℝ) ≤ 2^2)
    (pow_le_pow_right₀ (by norm_num) hL)
  have hs : 16*(n:ℝ) ≤ R^192 := by
    have h0 : 16 * n ≤ (2^L)^192 := by
      apply le_trans _ (Bucket.two_pow_192_ge_sixteen_sq hL hnL)
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    unfold R
    exact_mod_cast h0
  have had : logit A g a = 0 := if_pos ha
  rcases hP with rfl|rfl
  · change FullHead.head R _ (mark a R) = _
    unfold FullHead.head
    dsimp only
    rw [sum_eq_single a]
    · rw [had,Real.exp_zero,FullHead.grid_one,mark,if_pos rfl]
      exact tick_calc hn hR hs hg A a ha (grid_close hR) (FullHead.grid_one L)
    · intro j _ hne
      simp [mark,hne,Grid.q]
    · simp
  · change Grid.q R ((∑ j, Real.exp (logit A g j) * mark a R j) / _) = _
    rw [sum_eq_single a]
    · rw [had,Real.exp_zero,one_mul,mark,if_pos rfl]
      have ht := tick_calc hn hR hs hg A a ha (exact_close (by unfold R; positivity)) rfl
      simp only [id_eq] at ht
      rw [one_div,inv_mul_eq_div] at ht
      exact ht
    · intro j _ hne
      simp [mark,hne]
    · simp

#print axioms Arithmetic.TickGate.calibration
#print axioms Arithmetic.TickGate.probe
end Arithmetic.TickGate
