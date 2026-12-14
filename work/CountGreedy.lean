import TaggedOracle
import PrimeLoss
import Mathlib.Tactic.Ring

/-!
The input to each choice is the array of observed counts. The additive
contribution from genuine triples is independent of the modulus. A tie
always goes to the numerically smallest prime in the given pool.
-/
noncomputable section
namespace CountGreedy
open Finset CountOracle TaggedOracle PrimeLoss
open scoped Classical
variable {N C b L R : ℕ} {r : Rule N} {O : Oracle N} {P : Finset ℕ}

def leaders (P : Finset ℕ) (f : ℕ → ℕ) :=
  P.filter fun p => ∀ q ∈ P, f p ≤ f q

theorem present (hP : P.Nonempty) (f : ℕ → ℕ) : (leaders P f).Nonempty := by
  obtain ⟨p,hp,h⟩ := exists_min_image P f hP
  exact ⟨p,mem_filter.mpr ⟨hp,h⟩⟩

def pick (P : Finset ℕ) (f : ℕ → ℕ) :=
  if h : P.Nonempty then (leaders P f).min' (present h f) else 1

theorem best (hP : P.Nonempty) (f : ℕ → ℕ) :
    pick P f ∈ P ∧ ∀ p ∈ P, f (pick P f) ≤ f p := by
  rw [pick,dif_pos hP]
  exact mem_filter.mp (min'_mem _ _)

theorem pick_congr {f g : ℕ → ℕ} (h : ∀ p ∈ P, f p = g p) :
    pick P f = pick P g := by
  have he : leaders P f = leaders P g := by
    ext p
    simp only [leaders,mem_filter]
    refine and_congr_right fun hp => ?_
    exact forall_congr' fun q => forall_congr' fun hq => by rw [h p hp,h q hq]
  unfold pick
  split
  · congr 1
  · rfl

theorem total (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :
    ∑ i, hits r x t b i = (∑ i, exactAt r x t i) + bad r x t b := by
  unfold hits exactAt bad qty
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro k _
  by_cases he : CountOracle.add x i j k = t
  · simp [he]
  · simp [he]

theorem total_both (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :
    ∑ i, both r x t b p i = (∑ i, exactAt r x t i) + extra r x t b p := by
  unfold both exactAt extra qty
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro k _
  by_cases he : CountOracle.add x i j k = t
  · simp [he]
  · simp [he]

theorem initial (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :
    bad r x t 1 ≤ N^3 := by
  have h : ∑ _ : Fin N, ∑ _ : Fin N, ∑ _ : Fin N, (1:ℕ) = N^3 := by
    simp; ring
  rw [← h]
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro k _
  split <;> decide

def score (O : Oracle N) (C b t : ℕ) (x : Fin N → ℕ) (p : ℕ) :=
  ∑ i, probe O C (b*p) t x i

def advance (O : Oracle N) (C : ℕ) (P : Finset ℕ) (x : Fin N → ℕ) (t b : ℕ) :=
  b * pick P (score O C b t x)

def run (O : Oracle N) (C : ℕ) (P : Finset ℕ) (x : Fin N → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | s+1 => advance O C P x t (run O C P x t s)

theorem step (ho : implements r C O) (hP : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hb : 0 < b) (hc : 90*(b*R) ≤ C)
    (x : Fin N → ℕ) (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ)
    (ht : t < 2^L) :
    let a := advance O C P x t b
    0 < a ∧ a ≤ b*R ∧ #P * bad r x t a ≤ bad r x t b * L := by
  let f := score O C b t x
  have h := best hP f
  have he (p) (h₁ : p ∈ P) : f p = (∑ i, exactAt r x t i) + bad r x t (b*p) := by
    have ht' := (Nat.mul_le_mul_left 90 (Nat.mul_le_mul_left b (hr p h₁))).trans hc
    unfold f score
    rw [probe_eq ho (Nat.mul_pos hb (hp p h₁).pos) ht',total]
  refine ⟨Nat.mul_pos hb (hp _ h.1).pos,Nat.mul_le_mul_left b (hr _ h.1),?_⟩
  have hv (p) (h₁ : p ∈ P) : bad r x t (advance O C P x t b) ≤ extra r x t b p := by
    have h₂ := h.2 p h₁
    rw [he _ h.1,he _ h₁] at h₂
    exact (Nat.le_of_add_le_add_left h₂).trans (weak _ _ _ _ _)
  refine le_trans ?_ (shrink r x t b P hp hx ht)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hv

theorem bound (ho : implements r C O) (hP : P.Nonempty) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (s : ℕ) (hc : 90*R^s ≤ C) :
    let a := run O C P x t s
    0 < a ∧ a ≤ R^s ∧ #P^s * bad r x t a ≤ N^3 * L^s := by
  induction s with
  | zero => simpa only [run,pow_zero,one_mul,mul_one,le_refl,true_and] using
      And.intro (by decide : 0 < 1) (initial r x t)
  | succ s ih =>
    have hc' := (Nat.mul_le_mul_left 90 (Nat.pow_le_pow_right hR (Nat.le_succ s))).trans hc
    let a := run O C P x t s
    obtain ⟨ha,ha',hi⟩ := ih hc'
    rw [pow_succ] at hc
    have hba := (Nat.mul_le_mul_left 90 (Nat.mul_le_mul_right R ha')).trans hc
    obtain ⟨hz,hz',hh⟩ := step ho hP hp hr ha hba x hx t ht
    refine ⟨hz,hz'.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ha'),?_⟩
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans (by
      rw [← mul_assoc,pow_succ L s,← mul_assoc]; exact Nat.mul_le_mul_right _ hi)

end CountGreedy
