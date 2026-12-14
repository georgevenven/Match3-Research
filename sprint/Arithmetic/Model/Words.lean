import BucketNet
import TraceWords

/-!
Finite common stored alphabet (`TraceWords.Fits`) for `BucketNet.net`
under both `PosFree.fixed ((2 : ℝ) ^ L)` and `PosFree.outputGrid ((2 : ℝ) ^ L)`.
The proof uses only the explicit matrix weights, key bounds, binary payloads,
and grid return bounds, with no dependency on cycle code or combinatorial correctness.
-/

noncomputable section
namespace BucketNet

open PosFree SparseLayer Finset TraceWords
open scoped Classical

def wordTicks (L : ℕ) : ℤ := (2 : ℤ) ^ (384 * L)

def words (L : ℕ) : Finset ℝ :=
  (Icc (-(wordTicks L)) (wordTicks L)).image (fun z : ℤ => (z : ℝ) / ((2 : ℝ) ^ L) ^ 192)

theorem words_card (L : ℕ) : (words L).card ≤ 2 ^ (384 * L + 2) := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  have hc : wordTicks L + 1 - -wordTicks L = ((2 * 2 ^ (384 * L) + 1 : ℕ) : ℤ) := by
    unfold wordTicks
    push_cast
    ring
  rw [hc, Int.toNat_natCast, pow_add]
  have h1 : 1 ≤ 2 ^ (384 * L) := Nat.one_le_two_pow
  omega

theorem words_card_500 (L : ℕ) : (words L).card ≤ 2 ^ (500 * L + 500) :=
  (words_card L).trans (Nat.pow_le_pow_right (by omega) (by omega))

private lemma four_le_two_pow {L : ℕ} (hL : 2 ≤ L) : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL

private lemma pow_192_eq (L : ℕ) :
    ((2 : ℝ) ^ L) ^ 192 = (((2 : ℤ) ^ (192 * L) : ℤ) : ℝ) := by
  rw [← pow_mul, Nat.mul_comm L 192]
  push_cast
  rfl

private lemma pow_384_eq (L : ℕ) :
    ((2 : ℝ) ^ L) ^ 384 = ((wordTicks L : ℤ) : ℝ) := by
  rw [← pow_mul, Nat.mul_comm L 384]
  unfold wordTicks
  push_cast
  rfl

private lemma mem_words_of_div {L : ℕ} {z : ℤ} (hz : |z| ≤ wordTicks L) :
    (z : ℝ) / ((2 : ℝ) ^ L) ^ 192 ∈ words L :=
  mem_image_of_mem _ (mem_Icc.mpr (abs_le.mp hz))

private lemma int_cast_mem_words {L : ℕ} (z : ℤ) (hz : |(z : ℝ)| ≤ ((2 : ℝ) ^ L) ^ 192) :
    (z : ℝ) ∈ words L := by
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ L) ^ 192 := by positivity
  have hpow : ((2 : ℝ) ^ L) ^ 192 = (((2 : ℤ) ^ (192 * L) : ℤ) : ℝ) := pow_192_eq L
  have heq : (z : ℝ) = ((z * (2 : ℤ) ^ (192 * L) : ℤ) : ℝ) / ((2 : ℝ) ^ L) ^ 192 := by
    rw [Int.cast_mul, ← hpow, mul_div_cancel_right₀ _ hpos.ne']
  rw [heq]
  apply mem_words_of_div
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_mul, ← hpow, abs_mul, abs_of_pos hpos]
  calc |(z : ℝ)| * ((2 : ℝ) ^ L) ^ 192
      ≤ ((2 : ℝ) ^ L) ^ 192 * ((2 : ℝ) ^ L) ^ 192 :=
        mul_le_mul_of_nonneg_right hz hpos.le
    _ = ((2 : ℝ) ^ L) ^ 384 := by ring
    _ = ((wordTicks L : ℤ) : ℝ) := pow_384_eq L

theorem zero_mem_words (L : ℕ) : (0 : ℝ) ∈ words L := by
  have h0 : ((0 : ℤ) : ℝ) = 0 := by norm_num
  rw [← h0]
  apply int_cast_mem_words 0
  rw [h0, abs_zero]
  positivity

private lemma one_mem_words (L : ℕ) : (1 : ℝ) ∈ words L := by
  have h1 : ((1 : ℤ) : ℝ) = 1 := by norm_num
  rw [← h1]
  apply int_cast_mem_words 1
  rw [h1, abs_one]
  exact one_le_pow₀ (one_le_pow₀ (by norm_num))

private lemma bit_mem_words (L : ℕ) (p : Prop) : bit p ∈ words L := by
  by_cases h : p <;> simp [bit, h, zero_mem_words, one_mem_words]

private lemma bit_abs_le_one (p : Prop) : |bit p| ≤ 1 := by
  by_cases h : p <;> simp [bit, h]

private lemma abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.sub_one_lt_floor x
  have h3 := neg_abs_le x
  have h4 := le_abs_self x
  rw [abs_le]
  constructor <;> linarith

private lemma proj_zero (x : Vec) : project x (0 : Vec) = 0 :=
  SparseLayer.project_zero x

private lemma fin6_vec {α : Type} {P : α → Prop} {a0 a1 a2 a3 a4 a5 : α}
    (h0 : P a0) (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) :
    ∀ o : F, P (![a0, a1, a2, a3, a4, a5] o) := by
  intro o
  fin_cases o
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma fin6_proj_mem {S : Finset ℝ} {x a0 a1 a2 a3 a4 a5 : Vec}
    (h0 : project x a0 ∈ S) (h1 : project x a1 ∈ S) (h2 : project x a2 ∈ S)
    (h3 : project x a3 ∈ S) (h4 : project x a4 ∈ S) (h5 : project x a5 ∈ S) :
    ∀ o : F, project x (![a0, a1, a2, a3, a4, a5] o) ∈ S :=
  fin6_vec (P := fun r => project x r ∈ S) h0 h1 h2 h3 h4 h5

private lemma fin6_proj_abs {x a0 a1 a2 a3 a4 a5 : Vec}
    (h0 : |project x a0| ≤ 1) (h1 : |project x a1| ≤ 1) (h2 : |project x a2| ≤ 1)
    (h3 : |project x a3| ≤ 1) (h4 : |project x a4| ≤ 1) (h5 : |project x a5| ≤ 1) :
    ∀ o : F, |project x (![a0, a1, a2, a3, a4, a5] o)| ≤ 1 :=
  fin6_vec (P := fun r => |project x r| ≤ 1) h0 h1 h2 h3 h4 h5

private lemma select_mem {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) {k : F} {c : ℝ} (hc : c ∈ S)
    (u : F) : select k c u ∈ S := by
  unfold select
  split_ifs
  · exact hc
  · exact h0

private lemma gap_le_pow5 {L : ℕ} (hL : 2 ≤ L) :
    192 * (L : ℝ) ≤ ((2 : ℝ) ^ L) ^ 5 := by
  have hR4 : (4 : ℝ) ≤ (2 : ℝ) ^ L := four_le_two_pow hL
  have h256 : (256 : ℝ) ≤ ((2 : ℝ) ^ L) ^ 4 := by
    calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
      _ ≤ ((2 : ℝ) ^ L) ^ 4 := pow_le_pow_left₀ (by norm_num) hR4 4
  have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast Nat.lt_two_pow_self.le
  calc 192 * (L : ℝ)
      ≤ ((2 : ℝ) ^ L) ^ 4 * (2 : ℝ) ^ L :=
        mul_le_mul (by linarith) hL_le (Nat.cast_nonneg L) (by positivity)
    _ = ((2 : ℝ) ^ L) ^ 5 := by ring

private lemma two_gap_le_pow6 {L : ℕ} (hL : 2 ≤ L) :
    2 * (192 * (L : ℝ)) ≤ ((2 : ℝ) ^ L) ^ 6 := by
  have hR4 : (4 : ℝ) ≤ (2 : ℝ) ^ L := four_le_two_pow hL
  have hg : 192 * (L : ℝ) ≤ ((2 : ℝ) ^ L) ^ 5 := gap_le_pow5 hL
  calc 2 * (192 * (L : ℝ))
      ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ L) ^ 5 :=
        mul_le_mul (by linarith) hg (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ L) ^ 6 := by ring

private lemma pow_le_192 {L d : ℕ} (hd : d ≤ 192) :
    ((2 : ℝ) ^ L) ^ d ≤ ((2 : ℝ) ^ L) ^ 192 :=
  pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd

private lemma neg_gap_mem_words {L : ℕ} (hL : 2 ≤ L) : -(192 * (L : ℝ)) ∈ words L := by
  let z : ℤ := -(192 * (L : ℤ))
  have hz : (z : ℝ) = -(192 * (L : ℝ)) := by simp [z]
  rw [← hz]
  apply int_cast_mem_words z
  rw [hz, abs_neg, abs_of_nonneg (by positivity)]
  exact (gap_le_pow5 hL).trans (pow_le_192 (by decide))

private lemma two_gap_mem_words {L : ℕ} (hL : 2 ≤ L) : 2 * (192 * (L : ℝ)) ∈ words L := by
  let z : ℤ := 2 * (192 * (L : ℤ))
  have hz : (z : ℝ) = 2 * (192 * (L : ℝ)) := by simp [z]
  rw [← hz]
  apply int_cast_mem_words z
  rw [hz, abs_of_nonneg (by positivity)]
  exact (two_gap_le_pow6 hL).trans (pow_le_192 (by decide))

private lemma key_mem_words {L k : ℕ} (hk : k ≤ 2 ^ L) :
    (k : ℝ) ∈ words L := by
  let z : ℤ := (k : ℤ)
  have hz : (z : ℝ) = (k : ℝ) := by simp [z]
  rw [← hz]
  apply int_cast_mem_words z
  rw [hz, abs_of_nonneg (Nat.cast_nonneg k)]
  have hk' : (k : ℝ) ≤ ((2 : ℝ) ^ L) ^ 1 := by
    rw [pow_one]
    exact_mod_cast hk
  exact hk'.trans (pow_le_192 (by decide))

private lemma key_sq_mem_words {L k : ℕ} (hk : k ≤ 2 ^ L) :
    (k : ℝ) ^ 2 ∈ words L := by
  let z : ℤ := (k : ℤ) ^ 2
  have hz : (z : ℝ) = (k : ℝ) ^ 2 := by simp [z]
  rw [← hz]
  apply int_cast_mem_words z
  rw [hz, abs_of_nonneg (sq_nonneg _)]
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hk
  have hsq : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2
  exact hsq.trans (pow_le_192 (by decide))

private lemma key_sq_neg_gap_mem_words {L k : ℕ} (hL : 2 ≤ L) (hk : k ≤ 2 ^ L) :
    (k : ℝ) ^ 2 * -(192 * (L : ℝ)) ∈ words L := by
  let z : ℤ := (k : ℤ) ^ 2 * -(192 * (L : ℤ))
  have hz : (z : ℝ) = (k : ℝ) ^ 2 * -(192 * (L : ℝ)) := by simp [z]
  rw [← hz]
  apply int_cast_mem_words z
  rw [hz, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hk
  have hsq : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2
  have hprod : (k : ℝ) ^ 2 * (192 * (L : ℝ)) ≤ ((2 : ℝ) ^ L) ^ 7 := by
    calc (k : ℝ) ^ 2 * (192 * (L : ℝ))
        ≤ ((2 : ℝ) ^ L) ^ 2 * ((2 : ℝ) ^ L) ^ 5 :=
          mul_le_mul hsq (gap_le_pow5 hL) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ L) ^ 7 := by ring
  exact hprod.trans (pow_le_192 (by decide))

private lemma key_two_gap_mem_words {L k : ℕ} (hL : 2 ≤ L) (hk : k ≤ 2 ^ L) :
    (k : ℝ) * (2 * (192 * (L : ℝ))) ∈ words L := by
  let z : ℤ := (k : ℤ) * (2 * (192 * (L : ℤ)))
  have hz : (z : ℝ) = (k : ℝ) * (2 * (192 * (L : ℝ))) := by simp [z]
  rw [← hz]
  apply int_cast_mem_words z
  rw [hz, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (by positivity)]
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hk
  have hprod : (k : ℝ) * (2 * (192 * (L : ℝ))) ≤ ((2 : ℝ) ^ L) ^ 7 := by
    calc (k : ℝ) * (2 * (192 * (L : ℝ)))
        ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ L) ^ 6 :=
          mul_le_mul hk' (two_gap_le_pow6 hL) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ L) ^ 7 := by ring
  exact hprod.trans (pow_le_192 (by decide))

private lemma first_score_mem_words {L k₁ k₂ : ℕ} (hL : 2 ≤ L)
    (hk₁ : k₁ ≤ 2 ^ L) (hk₂ : k₂ ≤ 2 ^ L) :
    -(192 * (L : ℝ)) * ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 ∈ words L := by
  let z : ℤ := -(192 * (L : ℤ)) * ((k₁ : ℤ) - (k₂ : ℤ)) ^ 2
  have hz : (z : ℝ) = -(192 * (L : ℝ)) * ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 := by simp [z]
  rw [← hz]
  apply int_cast_mem_words z
  rw [hz, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
  have h1 : (k₁ : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hk₁
  have h2 : (k₂ : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hk₂
  have h01 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
  have h02 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
  have hdiff_sq : ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := by nlinarith
  have hprod : 192 * (L : ℝ) * ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 7 := by
    calc 192 * (L : ℝ) * ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2
        ≤ ((2 : ℝ) ^ L) ^ 5 * ((2 : ℝ) ^ L) ^ 2 :=
          mul_le_mul (gap_le_pow5 hL) hdiff_sq (sq_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ L) ^ 7 := by ring
  exact hprod.trans (pow_le_192 (by decide))

theorem first_score_nonpos (labels : Labels) (L : ℕ) (τ : ℝ) (x y : ℕ) :
    score (first (192 * (L : ℝ)) τ) () (enc labels x) (enc labels y) ≤ 0 := by
  rw [first_score]
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  nlinarith [sq_nonneg ((labels.key x : ℝ) - (labels.key y : ℝ))]

theorem last_score_nonpos (L : ℕ) (m t m' t' : Prop) :
    score (last (192 * (L : ℝ))) () (flags m t) (flags m' t') ≤ 0 := by
  rw [last_score]
  split_ifs
  · exact le_rfl
  · linarith [Nat.cast_nonneg (α := ℝ) L]

theorem fixed_eval_mem_words {n L : ℕ} (hL : 2 ≤ L) (hn : n ≤ 2 ^ L)
    (t v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    (PosFree.fixed ((2 : ℝ) ^ L)).eval t v ∈ words L := by
  let R : ℝ := (2 : ℝ) ^ L
  have hR4 : (4 : ℝ) ≤ R := four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR192_nonneg : (0 : ℝ) ≤ R ^ 192 := by positivity
  let e : Fin n → ℝ := fun j => Grid.q R (Real.exp (t j))
  let Z : ℝ := ∑ j : Fin n, e j
  let term : Fin n → ℤ := fun j => ⌊Grid.q R (e j / Z) * v j * R ^ 192⌋
  have heq : (PosFree.fixed R).eval t v = ((∑ j : Fin n, term j : ℤ) : ℝ) / R ^ 192 := by
    change FullHead.head R t v = _
    unfold FullHead.head
    simp only [Grid.q, Int.cast_sum, sum_div]
    rfl
  rw [heq]
  apply mem_words_of_div
  have he_nonneg : ∀ j, 0 ≤ e j := fun j => Grid.q_nonneg hR4 (Real.exp_pos (t j)).le
  have hZ_nonneg : 0 ≤ Z := sum_nonneg fun j _ => he_nonneg j
  have hterm : ∀ j : Fin n, |(term j : ℝ)| ≤ R ^ 193 := by
    intro j
    have hle : e j ≤ Z := single_le_sum (fun k _ => he_nonneg k) (mem_univ j)
    have hratio0 : 0 ≤ e j / Z := div_nonneg (he_nonneg j) hZ_nonneg
    have hratio1 : e j / Z ≤ 1 := div_le_one_of_le₀ hle hZ_nonneg
    have hq0 : 0 ≤ Grid.q R (e j / Z) := Grid.q_nonneg hR4 hratio0
    have hq1 : Grid.q R (e j / Z) ≤ 1 := (Grid.q_le hR4 _).trans hratio1
    have harg : |Grid.q R (e j / Z) * v j * R ^ 192| ≤ R ^ 192 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hR192_nonneg]
      calc Grid.q R (e j / Z) * |v j| * R ^ 192
          ≤ 1 * 1 * R ^ 192 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hq1 (hv j) (abs_nonneg _) zero_le_one) hR192_nonneg
        _ = R ^ 192 := by ring
    have h1_le : (1 : ℝ) ≤ R ^ 192 := one_le_pow₀ hR1
    have hstep : R ^ 192 + 1 ≤ R ^ 193 := by
      calc R ^ 192 + 1 ≤ 2 * R ^ 192 := by linarith
        _ ≤ R * R ^ 192 := mul_le_mul_of_nonneg_right (by linarith) hR192_nonneg
        _ = R ^ 193 := by ring
    exact (abs_floor_le _).trans ((add_le_add_right harg 1).trans hstep)
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_sum]
  have hnR : (n : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hn
  calc |∑ j : Fin n, (term j : ℝ)|
      ≤ ∑ j : Fin n, |(term j : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, R ^ 193 := sum_le_sum fun j _ => hterm j
    _ = (n : ℝ) * R ^ 193 := by simp
    _ ≤ R * R ^ 193 := mul_le_mul_of_nonneg_right hnR (by positivity)
    _ = R ^ 194 := by ring
    _ ≤ R ^ 384 := pow_le_pow_right₀ hR1 (by norm_num)
    _ = ((wordTicks L : ℤ) : ℝ) := pow_384_eq L

theorem outputGrid_eval_mem_words {n L : ℕ} (hL : 2 ≤ L) (hn0 : 0 < n)
    (t v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    (PosFree.outputGrid ((2 : ℝ) ^ L)).eval t v ∈ words L := by
  let R : ℝ := (2 : ℝ) ^ L
  have hR4 : (4 : ℝ) ≤ R := four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR192_nonneg : (0 : ℝ) ≤ R ^ 192 := by positivity
  let m : ℝ := (∑ j : Fin n, Real.exp (t j) * v j) / ∑ j : Fin n, Real.exp (t j)
  change (⌊m * R ^ 192⌋ : ℝ) / R ^ 192 ∈ words L
  apply mem_words_of_div
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, mem_univ _⟩
  have hZ : 0 < ∑ j : Fin n, Real.exp (t j) := sum_pos (fun j _ => Real.exp_pos _) hne
  have hm : |m| ≤ 1 := by
    dsimp [m]
    rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    calc |∑ j : Fin n, Real.exp (t j) * v j|
        ≤ ∑ j : Fin n, |Real.exp (t j) * v j| := abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, Real.exp (t j) * |v j| := by
          refine sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ∑ j : Fin n, Real.exp (t j) * 1 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (Real.exp_pos _).le
      _ = 1 * ∑ j : Fin n, Real.exp (t j) := by simp
  have h1_le : (1 : ℝ) ≤ R ^ 192 := one_le_pow₀ hR1
  rw [← Int.cast_le (R := ℝ), Int.cast_abs]
  calc |(⌊m * R ^ 192⌋ : ℝ)|
      ≤ |m * R ^ 192| + 1 := abs_floor_le _
    _ = |m| * R ^ 192 + 1 := by rw [abs_mul, abs_of_nonneg hR192_nonneg]
    _ ≤ 1 * R ^ 192 + 1 := add_le_add_right (mul_le_mul_of_nonneg_right hm hR192_nonneg) 1
    _ ≤ 2 * R ^ 192 := by linarith
    _ ≤ R * R ^ 192 := mul_le_mul_of_nonneg_right (by linarith) hR192_nonneg
    _ = R ^ 193 := by ring
    _ ≤ R ^ 384 := pow_le_pow_right₀ hR1 (by norm_num)
    _ = ((wordTicks L : ℤ) : ℝ) := pow_384_eq L

private lemma enc_mem_words {L : ℕ} (labels : Labels)
    (hkey : ∀ u, labels.key u ≤ 2 ^ L) (u : ℕ) (o : F) :
    enc labels u o ∈ words L := by
  unfold enc
  exact fin6_vec (one_mem_words L) (key_mem_words (hkey u)) (key_sq_mem_words (hkey u))
    (bit_mem_words L _) (bit_mem_words L _) (bit_mem_words L _) o

private lemma flags_mem_words (L : ℕ) (m t : Prop) (o : F) :
    flags m t o ∈ words L := by
  unfold flags
  exact fin6_vec (bit_mem_words L _) (bit_mem_words L _) (bit_mem_words L _)
    (bit_mem_words L _) (zero_mem_words L) (zero_mem_words L) o

private lemma first_v_abs_le_one (labels : Labels) (g τ : ℝ) (u : ℕ) (o : F) :
    |project (enc labels u) ((first g τ).V () o)| ≤ 1 := by
  unfold first
  refine fin6_proj_abs ?_ ?_ ?_ ?_ ?_ ?_ o
  · rw [project_select, mul_one]; exact bit_abs_le_one _
  · rw [project_select, mul_one]; exact bit_abs_le_one _
  · rw [project_select, mul_one]; exact bit_abs_le_one _
  · rw [proj_zero, abs_zero]; exact zero_le_one
  · rw [proj_zero, abs_zero]; exact zero_le_one
  · rw [proj_zero, abs_zero]; exact zero_le_one

private lemma last_v_abs_le_one (g : ℝ) (m t : Prop) (o : F) :
    |project (flags m t) ((last g).V () o)| ≤ 1 := by
  unfold last
  refine fin6_proj_abs ?_ ?_ ?_ ?_ ?_ ?_ o
  · rw [project_select, mul_one]; exact bit_abs_le_one _
  · rw [proj_zero, abs_zero]; exact zero_le_one
  · rw [proj_zero, abs_zero]; exact zero_le_one
  · rw [proj_zero, abs_zero]; exact zero_le_one
  · rw [proj_zero, abs_zero]; exact zero_le_one
  · rw [proj_zero, abs_zero]; exact zero_le_one

private lemma first_blockOK {n L : ℕ} {P : Primitive} (hL : 2 ≤ L)
    (labels : Labels) (hkey : ∀ u, labels.key u ≤ 2 ^ L) (τ : ℝ)
    (hP : ∀ (t v : Fin n → ℝ), (∀ j, |v j| ≤ 1) → P.eval t v ∈ words L)
    (x : Fin n → ℕ) :
    BlockOK (words L) P (first (192 * (L : ℝ)) τ) (enc labels ∘ x) := by
  let g : ℝ := 192 * (L : ℝ)
  have h0 : (0 : ℝ) ∈ words L := zero_mem_words L
  have h1 : (1 : ℝ) ∈ words L := one_mem_words L
  have hng : -g ∈ words L := neg_gap_mem_words hL
  have h2g : 2 * g ∈ words L := two_gap_mem_words hL
  have hq : MatrixOK (words L) (first g τ).Q (enc labels ∘ x) := by
    refine ⟨?_, ?_⟩
    · intro h o u
      cases h
      unfold first
      exact fin6_vec (P := fun r : Vec => r u ∈ words L)
        (select_mem h0 hng u) (select_mem h0 h2g u) (select_mem h0 hng u) h0 h0 h0 o
    · intro i h o
      cases h
      unfold first
      refine fin6_proj_mem ?_ ?_ ?_ ?_ ?_ ?_ o
      · rw [project_select]
        exact key_sq_neg_gap_mem_words hL (hkey (x i))
      · rw [project_select]
        exact key_two_gap_mem_words hL (hkey (x i))
      · rw [project_select]
        change (1 : ℝ) * (-g) ∈ words L
        rw [one_mul]
        exact hng
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
  have hk : MatrixOK (words L) (first g τ).K (enc labels ∘ x) := by
    refine ⟨?_, ?_⟩
    · intro h o u
      cases h
      unfold first
      exact fin6_vec (P := fun r : Vec => r u ∈ words L)
        (select_mem h0 h1 u) (select_mem h0 h1 u) (select_mem h0 h1 u) h0 h0 h0 o
    · intro i h o
      cases h
      unfold first
      refine fin6_proj_mem ?_ ?_ ?_ ?_ ?_ ?_ o
      · rw [project_select, mul_one]; exact h1
      · rw [project_select, mul_one]; exact key_mem_words (hkey (x i))
      · rw [project_select, mul_one]; exact key_sq_mem_words (hkey (x i))
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
  have hv : MatrixOK (words L) (first g τ).V (enc labels ∘ x) := by
    refine ⟨?_, ?_⟩
    · intro h o u
      cases h
      unfold first
      exact fin6_vec (P := fun r : Vec => r u ∈ words L)
        (select_mem h0 h1 u) (select_mem h0 h1 u) (select_mem h0 h1 u) h0 h0 h0 o
    · intro i h o
      cases h
      unfold first
      refine fin6_proj_mem ?_ ?_ ?_ ?_ ?_ ?_ o
      · rw [project_select, mul_one]; exact bit_mem_words L _
      · rw [project_select, mul_one]; exact bit_mem_words L _
      · rw [project_select, mul_one]; exact bit_mem_words L _
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
  have hhead : ∀ i h o, coord P (first g τ) (enc labels ∘ x) i h o ∈ words L := by
    intro i h o
    cases h
    exact hP _ _ (fun j => first_v_abs_le_one labels g τ (x j) o)
  refine ⟨hq, hk, hv, ?_, hhead, ?_⟩
  · intro h i j
    cases h
    change score (first g τ) () (enc labels (x i)) (enc labels (x j)) ∈ words L
    rw [first_score]
    exact first_score_mem_words hL (hkey (x i)) (hkey (x j))
  · intro i o
    rw [raw, Fintype.sum_unique]
    exact hhead i () o

private lemma last_blockOK {n L : ℕ} {P : Primitive} (hL : 2 ≤ L)
    (hP : ∀ (t v : Fin n → ℝ), (∀ j, |v j| ≤ 1) → P.eval t v ∈ words L)
    (m t : Fin n → Prop) :
    BlockOK (words L) P (last (192 * (L : ℝ))) (fun i => flags (m i) (t i)) := by
  let g : ℝ := 192 * (L : ℝ)
  have h0 : (0 : ℝ) ∈ words L := zero_mem_words L
  have h1 : (1 : ℝ) ∈ words L := one_mem_words L
  have hng : -g ∈ words L := neg_gap_mem_words hL
  have hbit_ng : ∀ p : Prop, bit p * (-g) ∈ words L := fun p => by
    by_cases hp : p <;> simp [bit, hp, h0, hng]
  have hq : MatrixOK (words L) (last g).Q (fun i => flags (m i) (t i)) := by
    refine ⟨?_, ?_⟩
    · intro h o u
      cases h
      unfold last
      exact fin6_vec (P := fun r : Vec => r u ∈ words L)
        (select_mem h0 hng u) (select_mem h0 hng u) h0 h0 h0 h0 o
    · intro i h o
      cases h
      unfold last
      refine fin6_proj_mem ?_ ?_ ?_ ?_ ?_ ?_ o
      · rw [project_select]; exact hbit_ng _
      · rw [project_select]; exact hbit_ng _
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
  have hk : MatrixOK (words L) (last g).K (fun i => flags (m i) (t i)) := by
    refine ⟨?_, ?_⟩
    · intro h o u
      cases h
      unfold last
      exact fin6_vec (P := fun r : Vec => r u ∈ words L)
        (select_mem h0 h1 u) (select_mem h0 h1 u) h0 h0 h0 h0 o
    · intro i h o
      cases h
      unfold last
      refine fin6_proj_mem ?_ ?_ ?_ ?_ ?_ ?_ o
      · rw [project_select, mul_one]; exact bit_mem_words L _
      · rw [project_select, mul_one]; exact bit_mem_words L _
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
  have hv : MatrixOK (words L) (last g).V (fun i => flags (m i) (t i)) := by
    refine ⟨?_, ?_⟩
    · intro h o u
      cases h
      unfold last
      exact fin6_vec (P := fun r : Vec => r u ∈ words L)
        (select_mem h0 h1 u) h0 h0 h0 h0 h0 o
    · intro i h o
      cases h
      unfold last
      refine fin6_proj_mem ?_ ?_ ?_ ?_ ?_ ?_ o
      · rw [project_select, mul_one]; exact bit_mem_words L _
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
      · rw [proj_zero]; exact h0
  have hhead : ∀ i h o, coord P (last g) (fun j => flags (m j) (t j)) i h o ∈ words L := by
    intro i h o
    cases h
    exact hP _ _ (fun j => last_v_abs_le_one g (m j) (t j) o)
  refine ⟨hq, hk, hv, ?_, hhead, ?_⟩
  · intro h i j
    cases h
    rw [last_score]
    split_ifs
    · exact h0
    · exact hng
  · intro i o
    rw [raw, Fintype.sum_unique]
    exact hhead i () o

theorem fits_of_eval {n L : ℕ} {P : Primitive} (hL : 2 ≤ L) (hn : n ≤ 2 ^ L)
    (labels : Labels) (hkey : ∀ u, labels.key u ≤ n) (τ : ℝ)
    (hP : ∀ (t v : Fin n → ℝ), (∀ j, |v j| ≤ 1) → P.eval t v ∈ words L) (M : ℕ) :
    Fits (words L) P (net labels (192 * (L : ℝ)) τ) n M := by
  intro x _
  have hkey2 : ∀ u, labels.key u ≤ 2 ^ L := fun u => (hkey u).trans hn
  let g : ℝ := 192 * (L : ℝ)
  let X₀ : Fin n → Vec := enc labels ∘ x
  let m : Fin n → Prop := fun i => τ ≤ raw P (first g τ) X₀ i 0 ∧ τ ≤ raw P (first g τ) X₀ i 1
  let t : Fin n → Prop := fun i => τ ≤ raw P (first g τ) X₀ i 2
  have hstep1 : step P (first g τ) X₀ = fun i => flags (m i) (t i) := rfl
  have hlast := last_blockOK hL hP m t
  rw [net, Uses]
  refine ⟨fun i o => enc_mem_words labels hkey2 (x i) o,
    first_blockOK hL labels hkey2 τ hP x, ?_⟩
  rw [Uses, hstep1]
  refine ⟨fun i o => flags_mem_words L (m i) (t i) o, hlast, ?_⟩
  rw [Uses]
  intro i o
  exact hlast.sum i o

theorem fits_fixed {n L : ℕ} (hL : 2 ≤ L) (hn : n ≤ 2 ^ L)
    (labels : Labels) (hkey : ∀ u, labels.key u ≤ n) (M : ℕ) :
    Fits (words L) (PosFree.fixed ((2 : ℝ) ^ L))
      (net labels (192 * (L : ℝ)) (1 / (2 * (n : ℝ)))) n M :=
  fits_of_eval hL hn labels hkey _ (fixed_eval_mem_words hL hn) M

theorem fits_outputGrid {n L : ℕ} (hL : 2 ≤ L) (hn0 : 0 < n) (hn : n ≤ 2 ^ L)
    (labels : Labels) (hkey : ∀ u, labels.key u ≤ n) (M : ℕ) :
    Fits (words L) (PosFree.outputGrid ((2 : ℝ) ^ L))
      (net labels (192 * (L : ℝ)) (1 / (2 * (n : ℝ)))) n M :=
  fits_of_eval hL hn labels hkey _ (outputGrid_eval_mem_words hL hn0) M

theorem fits_both {n L : ℕ} (hL : 2 ≤ L) (hn0 : 0 < n) (hn : n ≤ 2 ^ L)
    (labels : Labels) (hkey : ∀ u, labels.key u ≤ n) :
    (0 : ℝ) ∈ words L ∧
    (words L).card ≤ 2 ^ (384 * L + 2) ∧
    ∀ M : ℕ,
      Fits (words L) (PosFree.fixed ((2 : ℝ) ^ L))
        (net labels (192 * (L : ℝ)) (1 / (2 * (n : ℝ)))) n M ∧
      Fits (words L) (PosFree.outputGrid ((2 : ℝ) ^ L))
        (net labels (192 * (L : ℝ)) (1 / (2 * (n : ℝ)))) n M :=
  ⟨zero_mem_words L, words_card L,
    fun M => ⟨fits_fixed hL hn labels hkey M, fits_outputGrid hL hn0 hn labels hkey M⟩⟩

#print axioms BucketNet.words_card
#print axioms BucketNet.words_card_500
#print axioms BucketNet.zero_mem_words
#print axioms BucketNet.first_score_nonpos
#print axioms BucketNet.last_score_nonpos
#print axioms BucketNet.fixed_eval_mem_words
#print axioms BucketNet.outputGrid_eval_mem_words
#print axioms BucketNet.fits_fixed
#print axioms BucketNet.fits_outputGrid
#print axioms BucketNet.fits_both

end BucketNet
