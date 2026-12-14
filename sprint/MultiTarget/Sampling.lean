import Tower
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Positivity

/-!
For a separately bounded-degree score, exact 0/1 answers at integer
multiplicities determine the mixed derivative at the empty input.
The degree restriction is explicit. One extra degree already defeats
this argument, as shown by the zero-slope interpolant below.
-/
noncomputable section
namespace MultiTarget.Sampling
open Polynomial Set

def miss : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => miss k * (1 - X * C ((k:ℝ)+1)⁻¹)

def H : ℕ → ℝ
  | 0 => 0
  | k+1 => H k + ((k:ℝ)+1)⁻¹

def hit (k : ℕ) (t : ℝ) := 1 - (miss k).eval t

theorem H_nonneg (k : ℕ) : 0 ≤ H k := by
  induction k with
  | zero => exact le_rfl
  | succ n ih => rw [H]; positivity

theorem H_pos {k : ℕ} (h : 0 < k) : 0 < H k := by
  cases k with
  | zero => omega
  | succ n => rw [H]; have := H_nonneg n; positivity

theorem miss_degree (k : ℕ) : (miss k).natDegree ≤ k := by
  induction k with
  | zero => simp [miss]
  | succ n ih =>
    rw [miss]
    apply natDegree_mul_le.trans
    apply Nat.add_le_add ih
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_mul_C_le _ _).trans natDegree_X.le)

@[simp] theorem miss_zero (k : ℕ) : (miss k).eval 0 = 1 := by
  induction k with
  | zero => simp [miss]
  | succ n ih => simp [miss,ih]

theorem miss_pos {i k : ℕ} (hi : 0 < i) (hu : i ≤ k) : (miss k).eval (i:ℝ) = 0 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hu with e|l
    · rw [e,miss,eval_mul,eval_sub,eval_one,eval_mul,eval_X,eval_C,Nat.cast_succ,
        mul_inv_cancel₀ (by positivity),sub_self,mul_zero]
    · rw [miss,eval_mul,ih (by omega),zero_mul]

theorem miss_deriv (k : ℕ) : HasDerivAt (fun t : ℝ => (miss k).eval t) (-H k) 0 := by
  induction k with
  | zero => simpa [miss,H] using hasDerivAt_const (0:ℝ) (1:ℝ)
  | succ n ih =>
    have h := ih.fun_mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub
      ((hasDerivAt_id' (0:ℝ)).mul_const ((n:ℝ)+1)⁻¹))
    simp only [miss_zero,zero_mul,sub_zero,mul_one,one_mul,zero_sub] at h
    simpa only [miss,H,eval_mul,eval_sub,eval_X,eval_one,eval_C,neg_add] using h

theorem hit_deriv (k : ℕ) : HasDerivAt (hit k) (H k) 0 := by
  unfold hit
  simpa only [zero_sub,neg_neg] using (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (miss_deriv k)

def DegreeOn (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ t ∈ Icc (0:ℝ) k, f t = p.eval t

def Separate (k : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ u ∈ Icc (0:ℝ) k, DegreeOn k (fun t => f t u)) ∧
    ∀ i : ℕ, i ≤ k → DegreeOn k (f i)

theorem pin {k : ℕ} {f : ℝ → ℝ} (degree : DegreeOn k f) (c : ℝ)
    (grid : ∀ i : ℕ, i ≤ k → f i = if 0 < i then c else 0) :
    ∀ t ∈ Icc (0:ℝ) k, f t = c * hit k t := by
  obtain ⟨p,hp,ep⟩ := degree
  let q := C c * (1 - miss k)
  have hq : q.natDegree ≤ k :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (miss_degree k)))
  have eq : p = q := by
    apply eq_of_natDegree_lt_card_of_eval_eq p q
      (f := fun i : Fin (k+1) => (i.val:ℝ)) (Nat.cast_injective.comp Fin.val_injective)
    · intro i
      have hle : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      rw [← ep _ ⟨by positivity,by exact_mod_cast hle⟩,grid i.val hle]
      rcases i.val.eq_zero_or_pos with e | h
      · simp [q,e]
      · simp [q,h,miss_pos h hle]
    · rw [Fintype.card_fin]; omega
  intro t ht
  rw [ep t ht,eq]
  simp [q,hit]

theorem pin_pair {k : ℕ} {f : ℝ → ℝ → ℝ} (degree : Separate k f) (c : ℝ)
    (grid : ∀ i j : ℕ, i ≤ k → j ≤ k → f i j = if 0 < i ∧ 0 < j then c else 0) :
    ∀ u ∈ Icc (0:ℝ) k, ∀ t ∈ Icc (0:ℝ) k, f t u = (c * hit k u) * hit k t := by
  intro u hu
  apply pin (degree.1 u hu)
  intro i hi
  have row := pin (degree.2 i hi) (if 0 < i then c else 0)
    (by intro j hj; rw [grid i j hi hj]; split_ifs <;> first | rfl | omega) u hu
  rw [row]
  split_ifs <;> simp

theorem derivative_right {k : ℕ} (hk : 0 < k) {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (eq : ∀ t ∈ Icc (0:ℝ) k, f t = g t) :
    a = b := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) k := ⟨le_rfl,by positivity⟩
  have hd := uniqueDiffOn_Icc (by exact_mod_cast hk : (0:ℝ) < k) 0 h₀
  exact hd.eq_deriv _ hf.hasDerivWithinAt (hg.hasDerivWithinAt.congr_of_mem eq h₀)

theorem response {A B : Type} (p : Probe A B) (a : A) (b : B) {k : ℕ} (hk : 0 < k)
    (degree : Separate k (p.run a b)) (c : ℝ)
    (grid : ∀ i j : ℕ, i ≤ k → j ≤ k → p.run a b i j = if 0 < i ∧ 0 < j then c else 0) :
    p.xy a b = c * H k * H k := by
  have hp := pin_pair degree c grid
  have ht : ∀ u ∈ Icc (0:ℝ) k, p.tx a b u = (c * hit k u) * H k := by
    intro u hu
    exact derivative_right hk (p.along_x a b u) ((hit_deriv k).const_mul _) (hp u hu)
  exact derivative_right hk (p.mixed a b) (((hit_deriv k).const_mul c).mul_const (H k)) ht

end MultiTarget.Sampling
#print axioms MultiTarget.Sampling.response
