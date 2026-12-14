import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ExpEliminate

/-!
# Positive `TP₂` Matrices, Neighboring Potentials, and Relative Kernel Lower Bounds

Formalizes the final finite step of Section 1 of `sprint/scalar_depth.md`:

1. **Neighboring potentials for positive `TP₂` matrices**:
   For `P : Fin n → Fin n → ℝ` with strictly positive entries and all 2×2 minors nonnegative
   (`TP2 P`: `P i l * P j k ≤ P i k * P j l` for `i < j`, `k < l`), define positive weights
   `a = potential P` by `a 0 = 1` and `a (m + 1) = a m * (P m m / P m (m + 1))`.
   By induction in both directions from the diagonal using `TP2`,
   `P i j * a j ≤ P i i * a i` for all `i, j : Fin n` (`entry_mul_potential_le`).

2. **No nonzero nonnegative subinvariant vector**:
   Evaluating at a coordinate `i₀` maximizing `y i / a i` yields `0 < y i₀` and
   `∑ j, P i₀ j * y j ≤ n * P i₀ i₀ * y i₀` (`exists_coord_sum_le_diag`).
   Hence when every diagonal entry satisfies `P i i ≤ L`, no nonzero nonnegative vector `y`
   can obey `∀ i, y i ≤ ε * ∑ j, P i j * y j` when `n * ε * L < 1`
   (`not_le_mul_sum_of_tp2`), nor `∀ i, y i < ε * ∑ j, P i j * y j` when `n * ε * L ≤ 1`
   (`not_lt_mul_sum_of_tp2`).

3. **Relative kernel lower bound corollary**:
   For a nonnegative square matrix `F` with left inverse `G` (`G * F = I`) and
   `P = |G| * F` satisfying positivity, `TP2`, and diagonal bound `≤ L`,
   `ExpEliminate.RelKernelLowerBound` holds for the kernel `(i, j) ↦ F j i`
   (equivalently `E` with `F = Eᵀ`) whenever `n * ε * L ≤ 1`, and in particular at
   `ε = 1 / (n * L)` (`relKernelLowerBound_of_abs_inv_mul`,
   `relKernelLowerBound_of_transpose_abs_inv_mul`, `relKernelLowerBound_inv_card_mul`).
-/

namespace PositiveCycle

open Finset

/-- Total positivity of order 2 (`TP₂`): every 2×2 minor of `P` is nonnegative, i.e.,
`P i l * P j k ≤ P i k * P j l` whenever `i < j` and `k < l`. -/
def TP2 {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop :=
  ∀ ⦃i j k l : Fin n⦄, i < j → k < l → P i l * P j k ≤ P i k * P j l

/-- Recursive definition of the neighboring potential weights on `ℕ`, with `a 0 = 1` and
`a (m + 1) = a m * (P m m / P m (m + 1))` for `m + 1 < n`. -/
noncomputable def potentialAux {n : ℕ} (P : Fin n → Fin n → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      if h : m + 1 < n then
        potentialAux P m *
          (P ⟨m, Nat.lt_of_succ_lt h⟩ ⟨m, Nat.lt_of_succ_lt h⟩ /
            P ⟨m, Nat.lt_of_succ_lt h⟩ ⟨m + 1, h⟩)
      else 1

/-- Positive neighboring potential `a : Fin n → ℝ` satisfying `a 0 = 1` and
`a (m + 1) / a m = P m m / P m (m + 1)` for `m + 1 < n`. -/
noncomputable def potential {n : ℕ} (P : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  potentialAux P i.1

lemma potentialAux_pos {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) : ∀ m : ℕ, 0 < potentialAux P m
  | 0 => zero_lt_one
  | m + 1 => by
      dsimp [potentialAux]
      split_ifs with h
      · exact mul_pos (potentialAux_pos hpos m) (div_pos (hpos _ _) (hpos _ _))
      · exact zero_lt_one

/-- Every neighboring potential weight `potential P i` is strictly positive when `P` has
strictly positive entries. -/
theorem potential_pos {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (i : Fin n) : 0 < potential P i :=
  potentialAux_pos hpos i.1

/-- Adjacent potential identity: `P m (m + 1) * a (m + 1) = P m m * a m`. -/
theorem potential_step {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) {m : ℕ} (hm1 : m + 1 < n) :
    P ⟨m, Nat.lt_of_succ_lt hm1⟩ ⟨m + 1, hm1⟩ * potential P ⟨m + 1, hm1⟩ =
      P ⟨m, Nat.lt_of_succ_lt hm1⟩ ⟨m, Nat.lt_of_succ_lt hm1⟩ *
        potential P ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
  have hne : P ⟨m, Nat.lt_of_succ_lt hm1⟩ ⟨m + 1, hm1⟩ ≠ 0 := (hpos _ _).ne'
  simp only [potential, potentialAux, dif_pos hm1]
  field_simp [hne]

private lemma entry_mul_potential_step_right {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) {i : Fin n} {m : ℕ}
    (hm1 : m + 1 < n) (him : i.1 ≤ m) :
    P i ⟨m + 1, hm1⟩ * potential P ⟨m + 1, hm1⟩ ≤
      P i ⟨m, Nat.lt_of_succ_lt hm1⟩ * potential P ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
  let im : Fin n := ⟨m, Nat.lt_of_succ_lt hm1⟩
  let im1 : Fin n := ⟨m + 1, hm1⟩
  have hstep := potential_step hpos hm1
  have ha_pos : 0 < potential P im := potential_pos hpos im
  have hminor : P i im1 * P im im ≤ P i im * P im im1 := by
    rcases eq_or_lt_of_le him with heq | hlt
    · have hi_eq : i = im := Fin.ext heq
      rw [hi_eq, mul_comm]
    · exact htp2 hlt (Nat.lt_succ_self m)
  refine le_of_mul_le_mul_right ?_ (hpos im im1)
  calc (P i im1 * potential P im1) * P im im1
      = P i im1 * (P im im1 * potential P im1) := by ring
    _ = P i im1 * (P im im * potential P im) := by rw [hstep]
    _ = (P i im1 * P im im) * potential P im := by ring
    _ ≤ (P i im * P im im1) * potential P im :=
        mul_le_mul_of_nonneg_right hminor ha_pos.le
    _ = (P i im * potential P im) * P im im1 := by ring

private lemma entry_mul_potential_step_left {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) {i : Fin n} {m : ℕ}
    (hm1 : m + 1 < n) (hmi : m < i.1) :
    P i ⟨m, Nat.lt_of_succ_lt hm1⟩ * potential P ⟨m, Nat.lt_of_succ_lt hm1⟩ ≤
      P i ⟨m + 1, hm1⟩ * potential P ⟨m + 1, hm1⟩ := by
  let im : Fin n := ⟨m, Nat.lt_of_succ_lt hm1⟩
  let im1 : Fin n := ⟨m + 1, hm1⟩
  have hstep := potential_step hpos hm1
  have ha_pos : 0 < potential P im := potential_pos hpos im
  have hminor : P im im1 * P i im ≤ P im im * P i im1 :=
    htp2 hmi (Nat.lt_succ_self m)
  refine le_of_mul_le_mul_right ?_ (hpos im im1)
  calc (P i im * potential P im) * P im im1
      = (P im im1 * P i im) * potential P im := by ring
    _ ≤ (P im im * P i im1) * potential P im :=
        mul_le_mul_of_nonneg_right hminor ha_pos.le
    _ = P i im1 * (P im im * potential P im) := by ring
    _ = P i im1 * (P im im1 * potential P im1) := by rw [← hstep]
    _ = (P i im1 * potential P im1) * P im im1 := by ring

private lemma entry_mul_potential_le_right {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) (i : Fin n) :
    ∀ {k : ℕ} (hk : k < n), i.1 ≤ k →
      P i ⟨k, hk⟩ * potential P ⟨k, hk⟩ ≤ P i i * potential P i := by
  intro k hk hik
  induction k, hik using Nat.le_induction with
  | base =>
      have : (⟨i.1, hk⟩ : Fin n) = i := Fin.ext rfl
      rw [this]
  | succ m him ih =>
      exact (entry_mul_potential_step_right hpos htp2 hk him).trans
        (ih (Nat.lt_of_succ_lt hk))

private lemma entry_mul_potential_le_left {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) (i : Fin n) :
    ∀ (d : ℕ) (j : Fin n), j.1 + d = i.1 →
      P i j * potential P j ≤ P i i * potential P i := by
  intro d
  induction d with
  | zero =>
      intro j hj
      have hj_eq : j = i := Fin.ext (by simpa using hj)
      rw [hj_eq]
  | succ d ih =>
      intro j hj
      have hji : j.1 < i.1 := by omega
      have hj1 : j.1 + 1 < n := by omega
      have hstep := entry_mul_potential_step_left hpos htp2 hj1 hji
      have hj_eq : (⟨j.1, Nat.lt_of_succ_lt hj1⟩ : Fin n) = j := Fin.ext rfl
      rw [hj_eq] at hstep
      have hnext : (⟨j.1 + 1, hj1⟩ : Fin n).1 + d = i.1 := by
        change j.1 + 1 + d = i.1
        omega
      exact hstep.trans (ih ⟨j.1 + 1, hj1⟩ hnext)

/-- Potential domination for positive `TP₂` matrices:
`P i j * a j ≤ P i i * a i` for all `i, j : Fin n`, where `a = potential P`. -/
theorem entry_mul_potential_le {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) (i j : Fin n) :
    P i j * potential P j ≤ P i i * potential P i := by
  rcases le_total i.1 j.1 with h | h
  · have := entry_mul_potential_le_right hpos htp2 i j.2 h
    simpa using this
  · exact entry_mul_potential_le_left hpos htp2 i (i.1 - j.1) j (Nat.add_sub_of_le h)

/-- Existential form of positive potential domination: there exist strictly positive weights
`a : Fin n → ℝ` satisfying `P i j * a j ≤ P i i * a i` for all `i, j`. -/
theorem exists_positive_weights_dom {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ ∀ i j, P i j * a j ≤ P i i * a i :=
  ⟨potential P, potential_pos hpos, entry_mul_potential_le hpos htp2⟩

/-- At a coordinate `i₀` maximizing `y i / potential P i`, every nonzero nonnegative vector `y`
satisfies `0 < y i₀` and `∑ j, P i₀ j * y j ≤ n * P i₀ i₀ * y i₀`. -/
theorem exists_coord_sum_le_diag {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0) :
    ∃ i₀ : Fin n, 0 < y i₀ ∧ ∑ j : Fin n, P i₀ j * y j ≤ (n : ℝ) * P i₀ i₀ * y i₀ := by
  obtain ⟨i₁, hi₁⟩ := hy_ne
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  let a : Fin n → ℝ := potential P
  have ha_pos : ∀ i, 0 < a i := potential_pos hpos
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i => y i / a i)
  set M := Finset.univ.sup' hne (fun i => y i / a i)
  have hM_eq : y i₀ / a i₀ = M := hi₀_eq.symm
  have hy₁_pos : 0 < y i₁ := lt_of_le_of_ne (hy_nonneg i₁) (Ne.symm hi₁)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hy₁_pos (ha_pos i₁))
    (Finset.le_sup' (fun i => y i / a i) (Finset.mem_univ i₁))
  have hy₀_eq : y i₀ = M * a i₀ := by
    rw [← hM_eq, div_mul_cancel₀ _ (ha_pos i₀).ne']
  have hy₀_pos : 0 < y i₀ := by
    rw [hy₀_eq]
    exact mul_pos hM_pos (ha_pos i₀)
  refine ⟨i₀, hy₀_pos, ?_⟩
  have hterm : ∀ j : Fin n, P i₀ j * y j ≤ P i₀ i₀ * y i₀ := by
    intro j
    have hyj_le : y j ≤ M * a j := by
      have hdiv : y j / a j ≤ M :=
        Finset.le_sup' (fun i => y i / a i) (Finset.mem_univ j)
      exact (div_le_iff₀ (ha_pos j)).mp hdiv
    calc P i₀ j * y j
        ≤ P i₀ j * (M * a j) :=
          mul_le_mul_of_nonneg_left hyj_le (hpos i₀ j).le
      _ = M * (P i₀ j * a j) := by ring
      _ ≤ M * (P i₀ i₀ * a i₀) :=
          mul_le_mul_of_nonneg_left (entry_mul_potential_le hpos htp2 i₀ j) hM_pos.le
      _ = P i₀ i₀ * (M * a i₀) := by ring
      _ = P i₀ i₀ * y i₀ := by rw [hy₀_eq]
  calc ∑ j : Fin n, P i₀ j * y j
      ≤ ∑ _j : Fin n, P i₀ i₀ * y i₀ := Finset.sum_le_sum fun j _ => hterm j
    _ = (n : ℝ) * (P i₀ i₀ * y i₀) := by simp [nsmul_eq_mul]
    _ = (n : ℝ) * P i₀ i₀ * y i₀ := by ring

/-- Uniform diagonal-bound version of `exists_coord_sum_le_diag`: if `P i i ≤ L` for all `i`,
then some coordinate `i₀` satisfies `0 < y i₀` and `∑ j, P i₀ j * y j ≤ n * L * y i₀`. -/
theorem exists_coord_sum_le {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {L : ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hdiag : ∀ i, P i i ≤ L)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0) :
    ∃ i₀ : Fin n, 0 < y i₀ ∧ ∑ j : Fin n, P i₀ j * y j ≤ (n : ℝ) * L * y i₀ := by
  obtain ⟨i₀, hy₀_pos, hsum⟩ := exists_coord_sum_le_diag hpos htp2 hy_nonneg hy_ne
  refine ⟨i₀, hy₀_pos, hsum.trans ?_⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (n : ℝ) * P i₀ i₀ ≤ (n : ℝ) * L :=
    mul_le_mul_of_nonneg_left (hdiag i₀) hn_nonneg
  exact mul_le_mul_of_nonneg_right h1 hy₀_pos.le

/-- Main finite-step obstruction (`sprint/scalar_depth.md` Section 1):
given a matrix `P` on `Fin n` with positive entries, nonnegative 2×2 minors (`TP2`),
and diagonal entries `≤ L`, no nonzero nonnegative vector `y` satisfies
`y i ≤ ε * ∑ j, P i j * y j` for all `i` when `n * ε * L < 1`. -/
theorem not_le_mul_sum_of_tp2 {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {ε L : ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hdiag : ∀ i, P i i ≤ L)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0)
    (hεL : (n : ℝ) * ε * L < 1)
    (hle : ∀ i, y i ≤ ε * ∑ j : Fin n, P i j * y j) : False := by
  obtain ⟨i₀, hy₀_pos, hsum⟩ := exists_coord_sum_le hpos htp2 hdiag hy_nonneg hy_ne
  have hle₀ := hle i₀
  by_cases hε : 0 ≤ ε
  · have hbound : y i₀ ≤ ((n : ℝ) * ε * L) * y i₀ := by
      calc y i₀
          ≤ ε * ∑ j : Fin n, P i₀ j * y j := hle₀
        _ ≤ ε * ((n : ℝ) * L * y i₀) := mul_le_mul_of_nonneg_left hsum hε
        _ = ((n : ℝ) * ε * L) * y i₀ := by ring
    have hlt : ((n : ℝ) * ε * L) * y i₀ < 1 * y i₀ :=
      mul_lt_mul_of_pos_right hεL hy₀_pos
    linarith
  · have hS_nonneg : 0 ≤ ∑ j : Fin n, P i₀ j * y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hpos i₀ j).le (hy_nonneg j)
    have hmul_nonpos : ε * ∑ j : Fin n, P i₀ j * y j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) hS_nonneg
    linarith

/-- Sharp strict-inequality companion to `not_le_mul_sum_of_tp2`:
no nonzero nonnegative vector `y` satisfies `y i < ε * ∑ j, P i j * y j` for all `i`
when `n * ε * L ≤ 1`. -/
theorem not_lt_mul_sum_of_tp2 {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {ε L : ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hdiag : ∀ i, P i i ≤ L)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0)
    (hεL : (n : ℝ) * ε * L ≤ 1)
    (hlt : ∀ i, y i < ε * ∑ j : Fin n, P i j * y j) : False := by
  obtain ⟨i₀, hy₀_pos, hsum⟩ := exists_coord_sum_le hpos htp2 hdiag hy_nonneg hy_ne
  have hlt₀ := hlt i₀
  by_cases hε : 0 ≤ ε
  · have hbound : y i₀ < ((n : ℝ) * ε * L) * y i₀ := by
      calc y i₀
          < ε * ∑ j : Fin n, P i₀ j * y j := hlt₀
        _ ≤ ε * ((n : ℝ) * L * y i₀) := mul_le_mul_of_nonneg_left hsum hε
        _ = ((n : ℝ) * ε * L) * y i₀ := by ring
    have hle : ((n : ℝ) * ε * L) * y i₀ ≤ 1 * y i₀ :=
      mul_le_mul_of_nonneg_right hεL hy₀_pos.le
    linarith
  · have hS_nonneg : 0 ≤ ∑ j : Fin n, P i₀ j * y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hpos i₀ j).le (hy_nonneg j)
    have hmul_nonpos : ε * ∑ j : Fin n, P i₀ j * y j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) hS_nonneg
    linarith

private lemma left_inv_apply {n : ℕ} {F G : Fin n → Fin n → ℝ}
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (c : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k) = c i := by
  calc ∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k)
      = ∑ j : Fin n, ∑ k : Fin n, G i j * F j k * c k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ j : Fin n, G i j * F j k * c k := Finset.sum_comm
    _ = ∑ k : Fin n, (∑ j : Fin n, G i j * F j k) * c k := by
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * c k := by
          refine Finset.sum_congr rfl fun k _ => by rw [hGF i k]
    _ = c i := by simp

private lemma abs_mul_sum_eq_mul_P_sum {n : ℕ} {F G P : Fin n → Fin n → ℝ}
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (c : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|) =
      ε * ∑ k : Fin n, P i k * |c k| := by
  calc ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|)
      = ∑ j : Fin n, ∑ k : Fin n, ε * ((|G i j| * F j k) * |c k|) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ j : Fin n, ε * ((|G i j| * F j k) * |c k|) := Finset.sum_comm
    _ = ε * ∑ k : Fin n, ∑ j : Fin n, (|G i j| * F j k) * |c k| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ = ε * ∑ k : Fin n, (∑ j : Fin n, |G i j| * F j k) * |c k| := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ε * ∑ k : Fin n, P i k * |c k| := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => by rw [hP_eq i k]

/-- Transfer from `|F c| ≤ ε * F |c|` to `|c| ≤ ε * P |c|` when `G * F = I` and `P = |G| * F`. -/
theorem abs_le_mul_sum_of_abs_apply_le {n : ℕ} {F G P : Fin n → Fin n → ℝ}
    {c : Fin n → ℝ} {ε : ℝ}
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hFc : ∀ j, |∑ k : Fin n, F j k * c k| ≤ ε * ∑ k : Fin n, F j k * |c k|) :
    ∀ i, |c i| ≤ ε * ∑ k : Fin n, P i k * |c k| := by
  intro i
  calc |c i|
      = |∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k)| := by
          rw [left_inv_apply hGF c i]
    _ ≤ ∑ j : Fin n, |G i j * (∑ k : Fin n, F j k * c k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |G i j| * |∑ k : Fin n, F j k * c k| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hFc j) (abs_nonneg _)
    _ = ε * ∑ k : Fin n, P i k * |c k| := abs_mul_sum_eq_mul_P_sum hP_eq c ε i

/-- Strict transfer from `|F c| < ε * F |c|` to `|c| < ε * P |c|` when `G * F = I` and
`P = |G| * F` (each row of `G` is nonzero since `(G * F)_{ii} = 1`). -/
theorem abs_lt_mul_sum_of_abs_apply_lt {n : ℕ} {F G P : Fin n → Fin n → ℝ}
    {c : Fin n → ℝ} {ε : ℝ}
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hFc : ∀ j, |∑ k : Fin n, F j k * c k| < ε * ∑ k : Fin n, F j k * |c k|) :
    ∀ i, |c i| < ε * ∑ k : Fin n, P i k * |c k| := by
  intro i
  have hrow_ne : ∃ j : Fin n, G i j ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hdiag := hGF i i
    simp [hall] at hdiag
  obtain ⟨j₀, hj₀⟩ := hrow_ne
  calc |c i|
      = |∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k)| := by
          rw [left_inv_apply hGF c i]
    _ ≤ ∑ j : Fin n, |G i j * (∑ k : Fin n, F j k * c k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |G i j| * |∑ k : Fin n, F j k * c k| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ < ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|) := by
          refine Finset.sum_lt_sum
            (fun j _ => mul_le_mul_of_nonneg_left (hFc j).le (abs_nonneg _))
            ⟨j₀, Finset.mem_univ j₀,
              mul_lt_mul_of_pos_left (hFc j₀) (abs_pos.mpr hj₀)⟩
    _ = ε * ∑ k : Fin n, P i k * |c k| := abs_mul_sum_eq_mul_P_sum hP_eq c ε i

/-- Corollary producing `ExpEliminate.RelKernelLowerBound` for a nonnegative square matrix `F`
with left inverse `G` (`G * F = I`) and `P = |G| * F` having positive entries, `TP2`, and
diagonal entries `≤ L`, whenever `n * ε * L ≤ 1`. -/
theorem relKernelLowerBound_of_abs_inv_mul {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {F G P : Fin n → Fin n → ℝ} {ε L : ℝ}
    (hF_nonneg : ∀ j i, 0 ≤ F j i)
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hP_pos : ∀ i j, 0 < P i j)
    (hP_tp2 : TP2 P)
    (hP_diag : ∀ i, P i i ≤ L)
    (hεL : (n : ℝ) * ε * L ≤ 1) :
    ExpEliminate.RelKernelLowerBound Finset.univ hne Finset.univ (fun i j => F j i) ε := by
  intro c ⟨i₁, _, hi₁⟩
  by_contra hfail
  push_neg at hfail
  have hfail' : ∀ j : Fin n,
      |∑ i : Fin n, c i * F j i| < ε * Finset.univ.sup' hne (fun i => |c i| * F j i) :=
    fun j => hfail j (Finset.mem_univ j)
  have ⟨j₀, _⟩ := hne
  have hsup_nonneg : ∀ j : Fin n, 0 ≤ Finset.univ.sup' hne (fun i => |c i| * F j i) := by
    intro j
    exact le_trans (mul_nonneg (abs_nonneg (c j₀)) (hF_nonneg j j₀))
      (Finset.le_sup' (fun i => |c i| * F j i) (Finset.mem_univ j₀))
  have hε_nonneg : 0 ≤ ε := by
    by_contra hε
    have hmul : ε * Finset.univ.sup' hne (fun i => |c i| * F j₀ i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) (hsup_nonneg j₀)
    have h0 := hfail' j₀
    have habs := abs_nonneg (∑ i : Fin n, c i * F j₀ i)
    linarith
  have hFc_lt : ∀ j : Fin n,
      |∑ k : Fin n, F j k * c k| < ε * ∑ k : Fin n, F j k * |c k| := by
    intro j
    have hsum_eq : (∑ k : Fin n, F j k * c k) = ∑ i : Fin n, c i * F j i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hsup_le : Finset.univ.sup' hne (fun i => |c i| * F j i) ≤
        ∑ k : Fin n, F j k * |c k| := by
      refine Finset.sup'_le hne _ fun i _ => ?_
      rw [mul_comm |c i| (F j i)]
      exact Finset.single_le_sum
        (fun k _ => mul_nonneg (hF_nonneg j k) (abs_nonneg (c k))) (Finset.mem_univ i)
    rw [hsum_eq]
    exact lt_of_lt_of_le (hfail' j) (mul_le_mul_of_nonneg_left hsup_le hε_nonneg)
  have hlt_P := abs_lt_mul_sum_of_abs_apply_lt hGF hP_eq hFc_lt
  exact not_lt_mul_sum_of_tp2 hP_pos hP_tp2 hP_diag (fun i => abs_nonneg (c i))
    ⟨i₁, abs_ne_zero.mpr hi₁⟩ hεL hlt_P

/-- Kernel-oriented form of `relKernelLowerBound_of_abs_inv_mul` for `E : Fin n → Fin n → ℝ`
directly (corresponding to `F = Eᵀ` in `sprint/scalar_depth.md` Section 1):
given `G` with `G * Eᵀ = I` and `P = |G| * Eᵀ` positive, `TP2`, with diagonal `≤ L`,
`ExpEliminate.RelKernelLowerBound` holds for `E` whenever `n * ε * L ≤ 1`. -/
theorem relKernelLowerBound_of_transpose_abs_inv_mul {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {E G P : Fin n → Fin n → ℝ} {ε L : ℝ}
    (hE_nonneg : ∀ i j, 0 ≤ E i j)
    (hGE : ∀ i k, ∑ j : Fin n, G i j * E k j = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * E k j)
    (hP_pos : ∀ i j, 0 < P i j)
    (hP_tp2 : TP2 P)
    (hP_diag : ∀ i, P i i ≤ L)
    (hεL : (n : ℝ) * ε * L ≤ 1) :
    ExpEliminate.RelKernelLowerBound Finset.univ hne Finset.univ E ε :=
  relKernelLowerBound_of_abs_inv_mul hne (F := fun j i => E i j)
    (fun j i => hE_nonneg i j) hGE hP_eq hP_pos hP_tp2 hP_diag hεL

/-- Explicit-constant specialization of `relKernelLowerBound_of_abs_inv_mul` at `ε = 1 / (n * L)`. -/
theorem relKernelLowerBound_inv_card_mul {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {F G P : Fin n → Fin n → ℝ} {L : ℝ}
    (hF_nonneg : ∀ j i, 0 ≤ F j i)
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hP_pos : ∀ i j, 0 < P i j)
    (hP_tp2 : TP2 P)
    (hP_diag : ∀ i, P i i ≤ L) :
    ExpEliminate.RelKernelLowerBound Finset.univ hne Finset.univ (fun i j => F j i)
      (1 / ((n : ℝ) * L)) := by
  have ⟨i₀, _⟩ := hne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  have hL_pos : 0 < L := lt_of_lt_of_le (hP_pos i₀ i₀) (hP_diag i₀)
  have hεL : (n : ℝ) * (1 / ((n : ℝ) * L)) * L ≤ 1 := by
    have hmul : (n : ℝ) * (1 / ((n : ℝ) * L)) * L = 1 := by
      field_simp [hn_pos.ne', hL_pos.ne']
    linarith
  exact relKernelLowerBound_of_abs_inv_mul hne hF_nonneg hGF hP_eq hP_pos hP_tp2 hP_diag hεL

end PositiveCycle
