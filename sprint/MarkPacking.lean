import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Packing the marks: deterministic infrequent-workers lemma

Given finite sets of bits `I`, queries `Q` (`|Q| ≤ 2 r²`), and workers `W` (`|W| ≤ 4 r²`)
with `r ≥ 1`, and a marking relation `E : I → Q → W → Prop` satisfying the capacity bound
that every pair of subsets `(T, Z)` marks at most `a * (|T| + |Z|)` bits `i`, the number of
pairs `(i, t)` incident to some worker `z` of degree at most `r` in graph `i` is at most
`24 * a * r ^ 3`.

The proof samples independent uniform colorings `(f, g) : (Q → Fin r) × (W → Fin r)`,
selecting cells mapped to `0 : Fin r`, and establishes exact natural-number moment bounds
and Cauchy–Schwarz without division or real-valued probability spaces.
-/

noncomputable section

namespace MarkPacking

open Finset
open scoped Classical

section Counting

variable {α : Type*} [Fintype α]

/-- Every value `c : Fin r` occurs equally often as `f x` over all functions `f : α → Fin r`. -/
private lemma card_filter_eval_eq (x : α) {r : ℕ} (c₀ c : Fin r) :
    #(univ.filter fun f : α → Fin r => f x = c) =
      #(univ.filter fun f : α → Fin r => f x = c₀) := by
  refine Finset.card_bij (fun f _ => fun a => Equiv.swap c c₀ (f a)) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rw [hf, Equiv.swap_apply_left]
  · intro f₁ _ f₂ _ h
    funext a
    exact (Equiv.swap c c₀).injective (congrFun h a)
  · intro g hg
    refine ⟨fun a => Equiv.swap c c₀ (g a), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [hg, Equiv.swap_apply_right]
    · funext a
      exact Equiv.swap_apply_self c c₀ (g a)

/-- Exact single-coordinate counting over `α → Fin r`. -/
lemma mul_card_filter_eval_eq (x : α) {r : ℕ} (c₀ : Fin r) :
    r * #(univ.filter fun f : α → Fin r => f x = c₀) = Fintype.card (α → Fin r) := by
  have hfib :=
    Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (α → Fin r)))
      (t := (univ : Finset (Fin r))) (f := fun f => f x) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [hfib]
  trans ∑ _c : Fin r, #(univ.filter fun f : α → Fin r => f x = c₀)
  · simp [Finset.sum_const]
  · refine Finset.sum_congr rfl fun c _ => ?_
    exact (card_filter_eval_eq x c₀ c).symm

/-- Every pair `(c₁, c₂) : Fin r × Fin r` occurs equally often as `(f x, f y)` when `x ≠ y`. -/
private lemma card_filter_eval_pair_eq {x y : α} (hxy : x ≠ y) {r : ℕ}
    (c₀ c₁ c₂ : Fin r) :
    #(univ.filter fun f : α → Fin r => f x = c₁ ∧ f y = c₂) =
      #(univ.filter fun f : α → Fin r => f x = c₀ ∧ f y = c₀) := by
  let φ : (α → Fin r) → (α → Fin r) := fun f a =>
    if a = x then Equiv.swap c₁ c₀ (f a)
    else if a = y then Equiv.swap c₂ c₀ (f a)
    else f a
  have hinv : ∀ f, φ (φ f) = f := by
    intro f
    funext a
    by_cases hax : a = x
    · simp [φ, hax]
    · by_cases hay : a = y
      · simp [φ, hay, hxy.symm]
      · simp [φ, hax, hay]
  refine Finset.card_bij (fun f _ => φ f) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨?_, ?_⟩
    · simp [φ, hf.1]
    · simp [φ, hxy.symm, hf.2]
  · intro f₁ _ f₂ _ h
    dsimp only at h
    calc
      f₁ = φ (φ f₁) := (hinv f₁).symm
      _ = φ (φ f₂) := by rw [h]
      _ = f₂ := hinv f₂
  · intro g hg
    refine ⟨φ g, ?_, hinv g⟩
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    refine ⟨?_, ?_⟩
    · simp [φ, hg.1]
    · simp [φ, hxy.symm, hg.2]

/-- Exact two-coordinate counting over `α → Fin r` for distinct `x ≠ y`. -/
lemma sq_mul_card_filter_eval_pair_eq {x y : α} (hxy : x ≠ y) {r : ℕ} (c₀ : Fin r) :
    r ^ 2 * #(univ.filter fun f : α → Fin r => f x = c₀ ∧ f y = c₀) =
      Fintype.card (α → Fin r) := by
  have hfib :=
    Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (α → Fin r)))
      (t := (univ : Finset (Fin r × Fin r))) (f := fun f => (f x, f y))
      (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [hfib]
  trans ∑ _p : Fin r × Fin r, #(univ.filter fun f : α → Fin r => f x = c₀ ∧ f y = c₀)
  · simp [Finset.sum_const, sq]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have heq :
        (univ.filter fun f : α → Fin r => (f x, f y) = p) =
          (univ.filter fun f : α → Fin r => f x = p.1 ∧ f y = p.2) := by
      ext f
      simp [Prod.ext_iff]
    rw [heq]
    exact (card_filter_eval_pair_eq hxy c₀ p.1 p.2).symm

end Counting

section Core

variable {I Q W : Type*} [Fintype I] [Fintype Q] [Fintype W]

/-- Degree of worker `z` in the marking graph for bit `i`. -/
def workerDeg (E : I → Q → W → Prop) (i : I) (z : W) : ℕ :=
  #(univ.filter fun t : Q => E i t z)

/-- Set of bit indices `i` with an edge internal to `(T, Z)`. -/
def markedIndices (E : I → Q → W → Prop) (T : Finset Q) (Z : Finset W) : Finset I :=
  univ.filter fun i : I => ∃ t ∈ T, ∃ z ∈ Z, E i t z

/-- Capacity property: every `(T, Z)` marks at most `a * (#T + #Z)` bits `i`. -/
def HasCapacity (E : I → Q → W → Prop) (a : ℕ) : Prop :=
  ∀ (T : Finset Q) (Z : Finset W), #(markedIndices E T Z) ≤ a * (#T + #Z)

/-- Queries `t` incident to some worker of degree `≤ r` in graph `i`. -/
def infrequentQueries (E : I → Q → W → Prop) (r : ℕ) (i : I) : Finset Q :=
  univ.filter fun t : Q => ∃ z : W, E i t z ∧ workerDeg E i z ≤ r

/-- Pairs `(i, t)` incident to some worker of degree `≤ r` in graph `i`. -/
def infrequentPairs (E : I → Q → W → Prop) (r : ℕ) : Finset (I × Q) :=
  univ.filter fun p : I × Q => ∃ z : W, E p.1 p.2 z ∧ workerDeg E p.1 z ≤ r

private abbrev Sample (Q W : Type*) (r : ℕ) := (Q → Fin r) × (W → Fin r)

private lemma card_sample_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < Fintype.card (Sample Q W r) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Fintype.card_pos

private lemma card_filter_sample_prod {r : ℕ}
    (P : (Q → Fin r) → Prop) (R : (W → Fin r) → Prop)
    [DecidablePred P] [DecidablePred R] [DecidablePred fun ω : Sample Q W r => P ω.1 ∧ R ω.2] :
    #(univ.filter fun ω : Sample Q W r => P ω.1 ∧ R ω.2) =
      #(univ.filter P) * #(univ.filter R) := by
  have h :
      (univ.filter fun ω : Sample Q W r => P ω.1 ∧ R ω.2) =
        (univ.filter P) ×ˢ (univ.filter R) := by
    ext ⟨f, g⟩
    simp
  rw [h, Finset.card_product]

private lemma mul_card_sample_fst {r : ℕ} (c₀ : Fin r) (t : Q) :
    r * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀) =
      Fintype.card (Sample Q W r) := by
  have h :
      #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀) =
        #(univ.filter fun f : Q → Fin r => f t = c₀) * Fintype.card (W → Fin r) := by
    have h1 := card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun f => f t = c₀) (fun _ => True)
    convert h1 using 1
    · congr 1; ext ω; simp
    · simp [Finset.card_univ]
  rw [h, ← mul_assoc, mul_card_filter_eval_eq t c₀, Fintype.card_prod]

private lemma mul_card_sample_snd {r : ℕ} (c₀ : Fin r) (z : W) :
    r * #(univ.filter fun ω : Sample Q W r => ω.2 z = c₀) =
      Fintype.card (Sample Q W r) := by
  have h :
      #(univ.filter fun ω : Sample Q W r => ω.2 z = c₀) =
        Fintype.card (Q → Fin r) * #(univ.filter fun g : W → Fin r => g z = c₀) := by
    have h1 := card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun _ => True) (fun g => g z = c₀)
    convert h1 using 1
    · congr 1; ext ω; simp
    · simp [Finset.card_univ]
  rw [h, mul_left_comm, mul_card_filter_eval_eq z c₀, Fintype.card_prod]

private lemma sq_mul_card_sample_edge {r : ℕ} (c₀ : Fin r) (t : Q) (z : W) :
    r ^ 2 * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 z = c₀) =
      Fintype.card (Sample Q W r) := by
  have hprod :
      #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 z = c₀) =
        #(univ.filter fun f : Q → Fin r => f t = c₀) *
          #(univ.filter fun g : W → Fin r => g z = c₀) := by
    convert card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun f => f t = c₀) (fun g => g z = c₀)
  rw [hprod]
  calc
    r ^ 2 * (#(univ.filter fun f : Q → Fin r => f t = c₀) *
        #(univ.filter fun g : W → Fin r => g z = c₀))
      = (r * #(univ.filter fun f : Q → Fin r => f t = c₀)) *
        (r * #(univ.filter fun g : W → Fin r => g z = c₀)) := by ring
    _ = Fintype.card (Q → Fin r) * Fintype.card (W → Fin r) := by
        rw [mul_card_filter_eval_eq t c₀, mul_card_filter_eval_eq z c₀]
    _ = Fintype.card (Sample Q W r) := (Fintype.card_prod _ _).symm

private lemma pow4_mul_card_sample_pair_le {r : ℕ} (c₀ : Fin r)
    (w : Q → W) (t₁ t₂ : Q) :
    r ^ 4 *
      #(univ.filter fun ω : Sample Q W r =>
        ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀) ≤
      (if t₁ = t₂ then r ^ 2 * Fintype.card (Sample Q W r) else 0) +
      (if w t₂ = w t₁ then r * Fintype.card (Sample Q W r) else 0) +
      Fintype.card (Sample Q W r) := by
  set M := Fintype.card (Sample Q W r)
  have hprod :
      #(univ.filter fun ω : Sample Q W r =>
          ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀) =
        #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
          #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀) := by
    convert card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun f => f t₁ = c₀ ∧ f t₂ = c₀)
      (fun g => g (w t₁) = c₀ ∧ g (w t₂) = c₀) using 1
    congr 1; ext ω; simp [and_assoc]
  rw [hprod]
  by_cases ht : t₁ = t₂
  · subst ht
    have hq :
        #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₁ = c₀) =
          #(univ.filter fun f : Q → Fin r => f t₁ = c₀) := by
      congr 1; ext f; simp
    have hw :
        #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₁) = c₀) =
          #(univ.filter fun g : W → Fin r => g (w t₁) = c₀) := by
      congr 1; ext g; simp
    rw [hq, hw]
    have heq :
        r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀) *
            #(univ.filter fun g : W → Fin r => g (w t₁) = c₀)) = r ^ 2 * M := by
      calc
        r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀) *
            #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))
          = r ^ 2 * ((r * #(univ.filter fun f : Q → Fin r => f t₁ = c₀)) *
              (r * #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))) := by ring
        _ = r ^ 2 * (Fintype.card (Q → Fin r) * Fintype.card (W → Fin r)) := by
            rw [mul_card_filter_eval_eq t₁ c₀, mul_card_filter_eval_eq (w t₁) c₀]
        _ = r ^ 2 * M := by rw [← Fintype.card_prod]
    rw [heq]
    simp only [↓reduceIte]
    omega
  · by_cases hw : w t₂ = w t₁
    · have hw' :
          #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀) =
            #(univ.filter fun g : W → Fin r => g (w t₁) = c₀) := by
        congr 1; ext g; simp [hw]
      rw [hw']
      have heq :
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀)) = r * M := by
        calc
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))
            = r * ((r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀)) *
                (r * #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))) := by ring
          _ = r * (Fintype.card (Q → Fin r) * Fintype.card (W → Fin r)) := by
              rw [sq_mul_card_filter_eval_pair_eq ht c₀, mul_card_filter_eval_eq (w t₁) c₀]
          _ = r * M := by rw [← Fintype.card_prod]
      rw [heq]
      simp only [ht, hw, ↓reduceIte, zero_add]
      omega
    · have hwne : w t₁ ≠ w t₂ := Ne.symm hw
      have heq :
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀)) = M := by
        calc
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀))
            = (r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀)) *
              (r ^ 2 * #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀)) := by
                ring
          _ = Fintype.card (Q → Fin r) * Fintype.card (W → Fin r) := by
              rw [sq_mul_card_filter_eval_pair_eq ht c₀,
                sq_mul_card_filter_eval_pair_eq hwne c₀]
          _ = M := (Fintype.card_prod _ _).symm
      rw [heq]
      simp only [ht, hw, ↓reduceIte, zero_add, le_refl]

/-- Single-bit Paley–Zygmund lower bound on the number of samples seeing a kept edge. -/
private lemma single_bit_hit_bound {r : ℕ} (hr : 1 ≤ r) (S : Finset Q) (w : Q → W)
    (hdeg : ∀ z : W, #(S.filter fun t => w t = z) ≤ r) :
    let c₀ : Fin r := ⟨0, hr⟩
    let U : Sample Q W r → ℕ := fun ω => #(S.filter fun t => ω.1 t = c₀ ∧ ω.2 (w t) = c₀)
    #S * Fintype.card (Sample Q W r) ≤
      (2 * r ^ 2 + Fintype.card Q) * #(univ.filter fun ω : Sample Q W r => 0 < U ω) := by
  intro c₀ U
  set M := Fintype.card (Sample Q W r)
  set A := univ.filter fun ω : Sample Q W r => 0 < U ω
  by_cases hS0 : #S = 0
  · simp [hS0]
  have hSpos : 0 < #S := Nat.pos_of_ne_zero hS0
  have hMpos : 0 < M := card_sample_pos (Q := Q) (W := W) hr
  -- First moment: r² * ∑ U = #S * M
  have hfirst : r ^ 2 * ∑ ω : Sample Q W r, U ω = #S * M := by
    have hsum : ∑ ω : Sample Q W r, U ω =
        ∑ t ∈ S, #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 (w t) = c₀) := by
      simp_rw [U, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsum, Finset.mul_sum]
    calc
      ∑ t ∈ S, r ^ 2 * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 (w t) = c₀)
        = ∑ _t ∈ S, M := Finset.sum_congr rfl fun t _ => sq_mul_card_sample_edge c₀ t (w t)
      _ = #S * M := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Second moment: r⁴ * ∑ U² ≤ #S * (2r² + |Q|) * M
  have hsecond : r ^ 4 * ∑ ω : Sample Q W r, (U ω) ^ 2 ≤ #S * (2 * r ^ 2 + Fintype.card Q) * M := by
    have hsq_exp : ∀ ω : Sample Q W r,
        (U ω) ^ 2 = ∑ t₁ ∈ S, ∑ t₂ ∈ S,
          if ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀ then 1 else 0 := by
      intro ω
      dsimp only [U]
      rw [sq, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      by_cases h1 : ω.1 t₁ = c₀ <;> by_cases h2 : ω.1 t₂ = c₀ <;>
        by_cases h3 : ω.2 (w t₁) = c₀ <;> by_cases h4 : ω.2 (w t₂) = c₀ <;>
        simp [h1, h2, h3, h4]
    have hswap : ∑ ω : Sample Q W r, (U ω) ^ 2 =
        ∑ t₁ ∈ S, ∑ t₂ ∈ S,
          #(univ.filter fun ω : Sample Q W r =>
            ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀) := by
      simp_rw [hsq_exp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc
      ∑ t₁ ∈ S, ∑ t₂ ∈ S,
          r ^ 4 * #(univ.filter fun ω : Sample Q W r =>
            ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀)
        ≤ ∑ t₁ ∈ S, ∑ t₂ ∈ S,
            ((if t₁ = t₂ then r ^ 2 * M else 0) +
             (if w t₂ = w t₁ then r * M else 0) + M) := by
          refine Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => ?_
          exact pow4_mul_card_sample_pair_le c₀ w t₁ t₂
      _ = (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ = t₂ then r ^ 2 * M else 0) +
          (∑ t₁ ∈ S, ∑ t₂ ∈ S, if w t₂ = w t₁ then r * M else 0) +
          (∑ t₁ ∈ S, ∑ t₂ ∈ S, M) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ #S * (r ^ 2 * M) + #S * (r ^ 2 * M) + #S * (Fintype.card Q * M) := by
          have h1 : (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ = t₂ then r ^ 2 * M else 0) = #S * (r ^ 2 * M) := by
            have inner : ∀ t₁ ∈ S, (∑ t₂ ∈ S, if t₁ = t₂ then r ^ 2 * M else 0) = r ^ 2 * M := by
              intro t₁ ht₁
              rw [Finset.sum_ite_eq S t₁]
              simp [ht₁]
            rw [Finset.sum_congr rfl inner]
            simp [Finset.sum_const]
          have h2 : (∑ t₁ ∈ S, ∑ t₂ ∈ S, if w t₂ = w t₁ then r * M else 0) ≤ #S * (r ^ 2 * M) := by
            calc
              ∑ t₁ ∈ S, ∑ t₂ ∈ S, (if w t₂ = w t₁ then r * M else 0)
                = ∑ t₁ ∈ S, #(S.filter fun t₂ => w t₂ = w t₁) * (r * M) := by
                  refine Finset.sum_congr rfl fun t₁ _ => ?_
                  rw [← Finset.sum_filter]
                  simp [Finset.sum_const]
              _ ≤ ∑ _t₁ ∈ S, r * (r * M) := by
                  refine Finset.sum_le_sum fun t₁ _ => ?_
                  exact Nat.mul_le_mul_right _ (hdeg (w t₁))
              _ = #S * (r ^ 2 * M) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; ring
          have h3 : (∑ t₁ ∈ S, ∑ t₂ ∈ S, M) ≤ #S * (Fintype.card Q * M) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_univ S))
          omega
      _ = #S * (2 * r ^ 2 + Fintype.card Q) * M := by ring
  -- Cauchy–Schwarz on the support A = {ω | 0 < U ω}
  have hsum_supp : ∑ ω : Sample Q W r, U ω = ∑ ω ∈ A, U ω := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hω => ?_
    simp only [A, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hω
    exact hω
  have hcs : (∑ ω : Sample Q W r, U ω) ^ 2 ≤ #A * ∑ ω : Sample Q W r, (U ω) ^ 2 := by
    rw [hsum_supp]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) U
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (Nat.mul_le_mul_left #A
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
  -- Combine moments and cancel #S * M > 0
  have hkey : (#S * M) * (#S * M) ≤ ((2 * r ^ 2 + Fintype.card Q) * #A) * (#S * M) := by
    calc
      (#S * M) * (#S * M)
        = (r ^ 2 * ∑ ω : Sample Q W r, U ω) ^ 2 := by rw [hfirst, sq]
      _ = r ^ 4 * (∑ ω : Sample Q W r, U ω) ^ 2 := by ring
      _ ≤ r ^ 4 * (#A * ∑ ω : Sample Q W r, (U ω) ^ 2) := Nat.mul_le_mul_left _ hcs
      _ = #A * (r ^ 4 * ∑ ω : Sample Q W r, (U ω) ^ 2) := by ring
      _ ≤ #A * (#S * (2 * r ^ 2 + Fintype.card Q) * M) := Nat.mul_le_mul_left _ hsecond
      _ = ((2 * r ^ 2 + Fintype.card Q) * #A) * (#S * M) := by ring
  exact Nat.le_of_mul_le_mul_right hkey (Nat.mul_pos hSpos hMpos)

/-- Bound for preselected edges `(t, w i t)` (`t ∈ S i`) where each worker has kept degree `≤ r`. -/
theorem preselected_mul_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasCapacity E a) (S : I → Finset Q) (w : I → Q → W)
    (hE : ∀ i, ∀ t ∈ S i, E i t (w i t))
    (hdeg : ∀ i z, #((S i).filter fun t => w i t = z) ≤ r) :
    r * ∑ i : I, #(S i) ≤
      a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W) := by
  let c₀ : Fin r := ⟨0, hr⟩
  set M := Fintype.card (Sample Q W r)
  have hMpos : 0 < M := card_sample_pos (Q := Q) (W := W) hr
  let U : I → Sample Q W r → ℕ := fun i ω =>
    #((S i).filter fun t => ω.1 t = c₀ ∧ ω.2 (w i t) = c₀)
  let A : I → Finset (Sample Q W r) := fun i =>
    univ.filter fun ω : Sample Q W r => 0 < U i ω
  have hsum_bits :
      (∑ i : I, #(S i)) * M ≤ (2 * r ^ 2 + Fintype.card Q) * ∑ i : I, #(A i) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => single_bit_hit_bound hr (S i) (w i) (hdeg i)
  have hcap_sum :
      r * ∑ i : I, #(A i) ≤ a * (Fintype.card Q + Fintype.card W) * M := by
    have hswap :
        ∑ i : I, #(A i) =
          ∑ ω : Sample Q W r, #(univ.filter fun i : I => 0 < U i ω) := by
      simp_rw [A, Finset.card_filter]
      rw [Finset.sum_comm]
    have hpoint : ∀ ω : Sample Q W r,
        #(univ.filter fun i : I => 0 < U i ω) ≤
          a * (#(univ.filter fun t : Q => ω.1 t = c₀) +
               #(univ.filter fun z : W => ω.2 z = c₀)) := by
      intro ω
      let T : Finset Q := univ.filter fun t : Q => ω.1 t = c₀
      let Z : Finset W := univ.filter fun z : W => ω.2 z = c₀
      have hsub : (univ.filter fun i : I => 0 < U i ω) ⊆ markedIndices E T Z := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hi
        simp only [mem_filter] at ht
        simp only [markedIndices, mem_filter, mem_univ, true_and]
        exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht.2.1⟩,
          w i t, mem_filter.mpr ⟨mem_univ _, ht.2.2⟩, hE i t ht.1⟩
      exact (Finset.card_le_card hsub).trans (hcap T Z)
    have hQsum :
        r * ∑ ω : Sample Q W r, #(univ.filter fun t : Q => ω.1 t = c₀) =
          Fintype.card Q * M := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        ∑ t : Q, r * ∑ ω : Sample Q W r, (if ω.1 t = c₀ then 1 else 0)
          = ∑ t : Q, r * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀) := by
            simp_rw [Finset.card_filter]
        _ = ∑ _t : Q, M := Finset.sum_congr rfl fun t _ => mul_card_sample_fst c₀ t
        _ = Fintype.card Q * M := by simp [Finset.sum_const, nsmul_eq_mul]
    have hWsum :
        r * ∑ ω : Sample Q W r, #(univ.filter fun z : W => ω.2 z = c₀) =
          Fintype.card W * M := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        ∑ z : W, r * ∑ ω : Sample Q W r, (if ω.2 z = c₀ then 1 else 0)
          = ∑ z : W, r * #(univ.filter fun ω : Sample Q W r => ω.2 z = c₀) := by
            simp_rw [Finset.card_filter]
        _ = ∑ _z : W, M := Finset.sum_congr rfl fun z _ => mul_card_sample_snd c₀ z
        _ = Fintype.card W * M := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      r * ∑ i : I, #(A i)
        = r * ∑ ω : Sample Q W r, #(univ.filter fun i : I => 0 < U i ω) := by rw [hswap]
      _ ≤ r * ∑ ω : Sample Q W r,
            a * (#(univ.filter fun t : Q => ω.1 t = c₀) +
                 #(univ.filter fun z : W => ω.2 z = c₀)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun ω _ => hpoint ω)
      _ = a * (r * ∑ ω : Sample Q W r, #(univ.filter fun t : Q => ω.1 t = c₀) +
               r * ∑ ω : Sample Q W r, #(univ.filter fun z : W => ω.2 z = c₀)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ = a * (Fintype.card Q * M + Fintype.card W * M) := by rw [hQsum, hWsum]
      _ = a * (Fintype.card Q + Fintype.card W) * M := by ring
  have hmul :
      (r * ∑ i : I, #(S i)) * M ≤
        (a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W)) * M := by
    calc
      (r * ∑ i : I, #(S i)) * M
        = r * ((∑ i : I, #(S i)) * M) := by ring
      _ ≤ r * ((2 * r ^ 2 + Fintype.card Q) * ∑ i : I, #(A i)) :=
          Nat.mul_le_mul_left _ hsum_bits
      _ = (2 * r ^ 2 + Fintype.card Q) * (r * ∑ i : I, #(A i)) := by ring
      _ ≤ (2 * r ^ 2 + Fintype.card Q) * (a * (Fintype.card Q + Fintype.card W) * M) :=
          Nat.mul_le_mul_left _ hcap_sum
      _ = (a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W)) * M := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

/-- Exact `ℕ` infrequent-workers bound for arbitrary finite types `I, Q, W` and `r ≥ 1`. -/
theorem infrequent_pairs_mul_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasCapacity E a) :
    r * #(infrequentPairs E r) ≤
      a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W) := by
  have hcard : #(infrequentPairs E r) = ∑ i : I, #(infrequentQueries E r i) := by
    simp only [infrequentPairs, infrequentQueries, Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [hcard]
  by_cases hW : Nonempty W
  · let w₀ : W := Classical.arbitrary W
    let w : I → Q → W := fun i t =>
      if h : ∃ z : W, E i t z ∧ workerDeg E i z ≤ r then Classical.choose h else w₀
    have hE : ∀ i, ∀ t ∈ infrequentQueries E r i, E i t (w i t) := by
      intro i t ht
      have h : ∃ z : W, E i t z ∧ workerDeg E i z ≤ r := by
        simpa [infrequentQueries] using ht
      simp only [w, dif_pos h]
      exact (Classical.choose_spec h).1
    have hdeg : ∀ i z, #((infrequentQueries E r i).filter fun t => w i t = z) ≤ r := by
      intro i z
      set F := (infrequentQueries E r i).filter fun t => w i t = z
      by_cases hF : F.Nonempty
      · obtain ⟨t₀, ht₀⟩ := hF
        have ht₀_mem : t₀ ∈ infrequentQueries E r i := (mem_filter.mp ht₀).1
        have ht₀_eq : w i t₀ = z := (mem_filter.mp ht₀).2
        have h₀ : ∃ z' : W, E i t₀ z' ∧ workerDeg E i z' ≤ r := by
          simpa [infrequentQueries] using ht₀_mem
        have hzdeg : workerDeg E i z ≤ r := by
          rw [← ht₀_eq]
          simp only [w, dif_pos h₀]
          exact (Classical.choose_spec h₀).2
        have hsub : F ⊆ univ.filter fun t : Q => E i t z := by
          intro t ht
          have ht_mem := (mem_filter.mp ht).1
          have ht_eq := (mem_filter.mp ht).2
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [← ht_eq]
          exact hE i t ht_mem
        exact (Finset.card_le_card hsub).trans hzdeg
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
        exact Nat.zero_le r
    exact preselected_mul_le E hr hcap (infrequentQueries E r) w hE hdeg
  · have hzero : ∀ i : I, #(infrequentQueries E r i) = 0 := by
      intro i
      rw [Finset.card_eq_zero, infrequentQueries, Finset.filter_eq_empty_iff]
      intro t _ ⟨z, _⟩
      exact hW ⟨z⟩
    simp [hzero]

/-- Core deterministic infrequent-workers lemma (`Fintype` form, explicit constant `24`). -/
theorem infrequent_pairs_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hcap : HasCapacity E a) :
    #(infrequentPairs E r) ≤ 24 * a * r ^ 3 := by
  have hbase := infrequent_pairs_mul_le E hr hcap
  have h1 : 2 * r ^ 2 + Fintype.card Q ≤ 4 * r ^ 2 := by omega
  have h2 : Fintype.card Q + Fintype.card W ≤ 6 * r ^ 2 := by omega
  have hmul : r * #(infrequentPairs E r) ≤ r * (24 * a * r ^ 3) := by
    calc
      r * #(infrequentPairs E r)
        ≤ a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W) := hbase
      _ ≤ a * (4 * r ^ 2) * (6 * r ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = r * (24 * a * r ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hr

end Core

section FinsetVersion

variable {I Q W : Type*}

/-- Degree of worker `z` in graph `i` restricted to `queries`. -/
def finsetWorkerDeg (queries : Finset Q) (E : I → Q → W → Prop) (i : I) (z : W) : ℕ :=
  #(queries.filter fun t => E i t z)

/-- Bits in `bits` with an edge internal to `(T, Z)`. -/
def finsetMarkedIndices (bits : Finset I) (E : I → Q → W → Prop)
    (T : Finset Q) (Z : Finset W) : Finset I :=
  bits.filter fun i => ∃ t ∈ T, ∃ z ∈ Z, E i t z

/-- Capacity property on arbitrary finite sets `bits`, `queries`, `workers`. -/
def HasFinsetCapacity (bits : Finset I) (queries : Finset Q) (workers : Finset W)
    (E : I → Q → W → Prop) (a : ℕ) : Prop :=
  ∀ T ⊆ queries, ∀ Z ⊆ workers, #(finsetMarkedIndices bits E T Z) ≤ a * (#T + #Z)

/-- Pairs `(i, t) ∈ bits ×ˢ queries` incident to a worker in `workers` of degree `≤ r`. -/
def finsetInfrequentPairs (bits : Finset I) (queries : Finset Q) (workers : Finset W)
    (E : I → Q → W → Prop) (r : ℕ) : Finset (I × Q) :=
  (bits ×ˢ queries).filter fun p =>
    ∃ z ∈ workers, E p.1 p.2 z ∧ finsetWorkerDeg queries E p.1 z ≤ r

/-- Exact `ℕ` infrequent-workers bound on arbitrary `Finset`s. -/
theorem finset_infrequent_pairs_mul_le (bits : Finset I) (queries : Finset Q)
    (workers : Finset W) (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasFinsetCapacity bits queries workers E a) :
    r * #(finsetInfrequentPairs bits queries workers E r) ≤
      a * (2 * r ^ 2 + #queries) * (#queries + #workers) := by
  let E' : ↥bits → ↥queries → ↥workers → Prop := fun i t z => E i.1 t.1 z.1
  have hdeg_eq : ∀ (i : ↥bits) (z : ↥workers),
      workerDeg E' i z = finsetWorkerDeg queries E i.1 z.1 := by
    intro i z
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      exact mem_filter.mpr ⟨t.2, ht⟩
    · intro t₁ _ t₂ _ h
      exact Subtype.ext h
    · intro t ht
      obtain ⟨htq, hEt⟩ := mem_filter.mp ht
      exact ⟨⟨t, htq⟩, mem_filter.mpr ⟨mem_univ _, hEt⟩, rfl⟩
  have hcap' : HasCapacity E' a := by
    intro T' Z'
    let T : Finset Q := T'.map (Function.Embedding.subtype _)
    let Z : Finset W := Z'.map (Function.Embedding.subtype _)
    have hTsub : T ⊆ queries := by
      intro t ht
      rcases Finset.mem_map.mp ht with ⟨⟨t', ht'⟩, _, rfl⟩
      exact ht'
    have hZsub : Z ⊆ workers := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨⟨z', hz'⟩, _, rfl⟩
      exact hz'
    have hcard_mark :
        #(markedIndices E' T' Z') = #(finsetMarkedIndices bits E T Z) := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [markedIndices, mem_filter, mem_univ, true_and] at hi
        rcases hi with ⟨t, ht, z, hz, hEtz⟩
        refine mem_filter.mpr ⟨i.2, t.1, ?_, z.1, ?_, hEtz⟩
        · exact Finset.mem_map.mpr ⟨t, ht, rfl⟩
        · exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
      · intro i₁ _ i₂ _ h
        exact Subtype.ext h
      · intro i hi
        obtain ⟨hib, t, ht, z, hz, hEtz⟩ := mem_filter.mp hi
        rcases Finset.mem_map.mp ht with ⟨t', ht', rfl⟩
        rcases Finset.mem_map.mp hz with ⟨z', hz', rfl⟩
        exact ⟨⟨i, hib⟩, mem_filter.mpr ⟨mem_univ _, t', ht', z', hz', hEtz⟩, rfl⟩
    rw [hcard_mark]
    simpa [T, Z] using hcap T hTsub Z hZsub
  have hcard_pairs :
      #(infrequentPairs E' r) = #(finsetInfrequentPairs bits queries workers E r) := by
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [infrequentPairs, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨z, hE', hdz⟩
      rw [hdeg_eq] at hdz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩, z.1, z.2, hE', hdz⟩
    · intro p₁ _ p₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro p hp
      obtain ⟨hp_mem, z, hzw, hEp, hdz⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp_mem
      refine ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), ?_, rfl⟩
      simp only [infrequentPairs, mem_filter, mem_univ, true_and]
      refine ⟨⟨z, hzw⟩, hEp, ?_⟩
      rw [hdeg_eq]
      exact hdz
  have hmain := infrequent_pairs_mul_le E' hr hcap'
  simpa [hcard_pairs, Fintype.card_coe] using hmain

/-- Core deterministic infrequent-workers lemma (`Finset` form, explicit constant `24`). -/
theorem finset_infrequent_pairs_le (bits : Finset I) (queries : Finset Q)
    (workers : Finset W) (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : #queries ≤ 2 * r ^ 2) (hW : #workers ≤ 4 * r ^ 2)
    (hcap : HasFinsetCapacity bits queries workers E a) :
    #(finsetInfrequentPairs bits queries workers E r) ≤ 24 * a * r ^ 3 := by
  have hbase := finset_infrequent_pairs_mul_le bits queries workers E hr hcap
  have h1 : 2 * r ^ 2 + #queries ≤ 4 * r ^ 2 := by omega
  have h2 : #queries + #workers ≤ 6 * r ^ 2 := by omega
  have hmul : r * #(finsetInfrequentPairs bits queries workers E r) ≤ r * (24 * a * r ^ 3) := by
    calc
      r * #(finsetInfrequentPairs bits queries workers E r)
        ≤ a * (2 * r ^ 2 + #queries) * (#queries + #workers) := hbase
      _ ≤ a * (4 * r ^ 2) * (6 * r ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = r * (24 * a * r ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hr

end FinsetVersion

end MarkPacking
