import Incidence
import Mathlib.Tactic.GCongr
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
A bound for a product through a sparse middle matrix.
The only price axioms needed are subadditivity and a rank-one estimate.
-/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical
variable {F X Y I J Z : Type} [Field F] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- The normalized spectral value at a rectangle of height-to-width ratio 1:2. -/
structure Price (F X Y : Type) [Field F] [Fintype X] [Fintype Y] where
  val : (X → Y → F) → ℝ
  nonneg : ∀ M, 0 ≤ val M
  zero : val (fun _ _ => 0) = 0
  add : ∀ M N, val (fun x y => M x y + N x y) ≤ val M + val N
  atom : ∀ (u : X → F) (v : Y → F), val (fun x y => u x * v y) ^ 3 ≤ (nz u : ℝ) * nz v

/-- The weighted AM-GM step, written without fractional powers. -/
lemma charge {p a d S T : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (h : p^3 ≤ a^2*d) : 3*S^2*T*p ≤ 2*S^3*a + T^3*d := by
  have odd3 : Odd 3 := ⟨1, rfl⟩
  apply odd3.pow_le_pow.mp
  calc
    _ = 27*S^6*T^3*p^3 := by ring
    _ ≤ 27*S^6*T^3*(a^2*d) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have hp : 0 ≤ (T^3*d-S^3*a)^2 * (T^3*d+8*S^3*a) := by positivity
      linarith only [hp]

lemma Price.sum_le (P : Price F X Y) (f : I → X → Y → F) :
    P.val (fun x y => ∑ i, f i x y) ≤ ∑ i, P.val (f i) := by
  suffices h : ∀ s : Finset I, P.val (fun x y => ∑ i ∈ s, f i x y) ≤ ∑ i ∈ s, P.val (f i) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using P.zero.le
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (P.add (f i) (fun x y => ∑ j ∈ s, f j x y)).trans (add_le_add le_rfl ih)

def combine (v : J → Y → F) (c : J → F) : Y → F := fun y => ∑ j, c j * v j y

lemma nz_combine_le {a : ℕ} (v : J → Y → F) (c : J → F)
    (h : ∀ j, c j ≠ 0 → nz (v j) ≤ a) : nz (combine v c) ≤ a * nz c := by
  let s := univ.filter (fun j => c j ≠ 0)
  have he : combine v c = fun y => ∑ j ∈ s, c j * v j y := by
    funext y
    symm
    exact sum_subset (filter_subset _ _) fun j hj hn => by
      have h0 : c j = 0 := by simpa [s, hj] using hn
      simp [h0]
  rw [he]
  refine (nz_sum s (fun j y => c j * v j y)).trans ?_
  have hs := sum_le_sum (s := s) (fun j hj => (nz_scale (c j) (v j)).trans (h j (mem_filter.mp hj).2))
  simpa only [sum_const, smul_eq_mul, s, nz, Nat.mul_comm] using hs

/-- Orient an edge to the endpoint of larger support. At that endpoint,
all of its neighbors can be combined in one rank-one term. -/
theorem Price.stars (P : Price F X Y) (u : I → X → F) (v : J → Y → F)
    (C : I → J → F) {A : ℕ} (ha : 0 < A)
    (hu : ∑ i, nz (u i) ≤ A) (hv : ∑ j, nz (v j) ≤ A) :
    P.val (fun x y => ∑ i, ∑ j, C i j * u i x * v j y) ^ 3 ≤
       4 * (A : ℝ)^2 * (∑ i, nz (C i) : ℕ) := by
  let L : I → J → F := fun i j => if nz (v j) ≤ nz (u i) then C i j else 0
  let R : J → I → F := fun j i => if nz (v j) ≤ nz (u i) then 0 else C i j
  have hL (i : I) : nz (combine v (L i)) ≤ nz (u i) * nz (L i) := by
    apply nz_combine_le
    intro j h
    exact of_not_not (fun h' => h (ite_eq_right h'))
  have hR (j : J) : nz (combine u (R j)) ≤ nz (v j) * nz (R j) := by
    apply nz_combine_le
    intro i h
    exact le_of_not_ge (fun h' => h (ite_eq_left h'))
  have hcount : (∑ i, nz (L i)) + (∑ j, nz (R j)) = ∑ i, nz (C i) := by
    simp only [nz_eq]
    rw [sum_comm (s := (univ : Finset J)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : nz (v j) ≤ nz (u i) <;> simp [L, R, h]
  let U := fun i x y => u i x * combine v (L i) y
  let V := fun j x y => combine u (R j) x * v j y
  let M := fun x y => ∑ i, ∑ j, C i j * u i x * v j y
  have heq : M = fun x y => (∑ i, U i x y) + ∑ j, V j x y := by
    funext x y
    simp only [M, U, V, combine, mul_sum, sum_mul]
    rw [sum_comm (s := (univ : Finset J)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : nz (v j) ≤ nz (u i) <;> simp [L, R, h]
    ring
  let S := P.val M
  let T := 2 * (A : ℝ)
  have hS : 0 ≤ S := P.nonneg _
  have hT : 0 < T := by unfold T; positivity
  have hsum : S ≤ (∑ i, P.val (U i)) + ∑ j, P.val (V j) := by
    unfold S
    rw [heq]
    exact (P.add _ _).trans (add_le_add (P.sum_le U) (P.sum_le V))
  have left (i : I) : 3*S^2*T*P.val (U i) ≤ 2*S^3*nz (u i) + T^3*nz (L i) := by
    apply charge (by positivity) (by positivity) hS hT.le
    refine (P.atom (u i) (combine v (L i))).trans ?_
    rw [sq, mul_assoc]
    gcongr
    exact_mod_cast hL i
  have right (j : J) : 3*S^2*T*P.val (V j) ≤ 2*S^3*nz (v j) + T^3*nz (R j) := by
    apply charge (by positivity) (by positivity) hS hT.le
    refine (P.atom (combine u (R j)) (v j)).trans ?_
    rw [mul_comm (nz (combine u (R j)) : ℝ), sq, mul_assoc]
    gcongr
    exact_mod_cast hR j
  have hboth := add_le_add (sum_le_sum (s := univ) (fun i _ => left i))
    (sum_le_sum (s := univ) (fun j _ => right j))
  simp only [sum_add_distrib, ← mul_sum] at hboth
  have ha' : (∑ i, (nz (u i) : ℝ)) + ∑ j, (nz (v j) : ℝ) ≤ T := by
    unfold T
    rw [two_mul]
    exact_mod_cast Nat.add_le_add hu hv
  have he' : (∑ i, (nz (L i) : ℝ)) + ∑ j, (nz (R j) : ℝ) = ↑(∑ i, nz (C i)) := by
    exact_mod_cast hcount
  have hall : S ^ 3 ≤ T ^ 2 * ↑(∑ i, nz (C i)) := by
    apply le_of_mul_le_mul_left _ hT
    have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3*S^2*T by positivity)
    have h2 := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2*S^3 by positivity)
    have h3 := congrArg (fun e : ℝ => T^3*e) he'
    linarith only [hboth, h1, h2, h3]
  unfold T at hall
  rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num] at hall
  exact hall

end MatchPrice
