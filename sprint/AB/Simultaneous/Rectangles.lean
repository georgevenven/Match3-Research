import RealAnchors
import Signs

/-!
Bound a signed rectangular sum on the unused endpoints. Apply the same
sign to matching inner indices on both sides and take an exact average.
-/

noncomputable section
namespace Simultaneous
open Finset
open scoped BigOperators

variable {X Y K : Type*} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]
  {A : X × Y → ℝ} {u : X → ℝ} {v : Y → ℝ} {c : ℝ}
  {x : K → X} {y : K → Y}

theorem anchor_diag (hx : Function.Injective x) (hy : Function.Injective y)
    (hs : Realizes x y A u v c) (L : Finset K) (hL : 2 < L.card) :
    0 < ∑ k ∈ L, A (x k,y k) := by
  have hbX : binary (fun _ : X => (0:ℝ)) := fun i => Or.inl rfl
  have hbY : binary (fun _ : Y => (0:ℝ)) := fun i => Or.inl rfl
  have hh : ¬Hit x y (fun _ => 0) (fun _ => 0) := by simp [Hit]
  have hp := anchor_bound A u v c _ _ hx hy hs L (card_pos.mp (by omega)) hbX hbY
    hh (fun _ _ => rfl) (fun _ _ => rfl)
  have hn := not_lt.mp (mt (hs _ _ hbX hbY).mp hh)
  have ht : 0 ≤ (L.card:ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hL.le)
  linarith only [hp,mul_nonpos_of_nonneg_of_nonpos ht hn]

def flag (U : Finset X) (s : X → Bool) (b : Bool) (i : X) : ℝ :=
  if i ∈ U ∧ s i = b then 1 else 0

def signing (U : Finset X) (s : X → Bool) (i : X) : ℝ := if i ∈ U then sg s i else 0

omit [Fintype X] in
lemma signing_sub (U : Finset X) (s : X → Bool) :
    signing U s = flag U s true - flag U s false := by
  funext i
  by_cases hi : i ∈ U <;> cases h : s i <;> simp [flag,signing,sg,hi,h]

lemma scaled_interval (hx : Function.Injective x) (hy : Function.Injective y)
    (hs : Realizes x y A u v c) (L : Finset K) (hL : 2 < L.card)
    (U : Finset X) (V : Finset Y) (s : X → Bool) (t : Y → Bool)
    (hx0 : ∀ k ∈ L, x k ∉ U) (hy0 : ∀ k ∈ L, y k ∉ V)
    (hn : ∀ k, x k ∈ U → y k ∉ V) (b d : Bool) :
    -(∑ k ∈ L, A (x k,y k)) ≤
      (L.card - (2:ℝ)) * score A u v c (flag U s b) (flag V t d) ∧
      (L.card - (2:ℝ)) * score A u v c (flag U s b) (flag V t d) ≤ 0 := by
  have hf : binary (flag U s b) := by intro i; unfold flag; split <;> simp
  have hg : binary (flag V t d) := by intro i; unfold flag; split <;> simp
  have h0 : ¬Hit x y (flag U s b) (flag V t d) := by
    rintro ⟨k,h1,h2⟩
    by_cases hk : x k ∈ U
    · simp [flag,hn k hk] at h2
    · simp [flag,hk] at h1
  have ht : 0 ≤ (L.card:ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hL.le)
  have h := anchor_bound A u v c _ _ hx hy hs L (card_pos.mp (by omega)) hf hg h0
    (fun k hk => by simp [flag,hx0 k hk]) (fun k hk => by simp [flag,hy0 k hk])
  exact ⟨by linarith, mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp (mt (hs _ _ hf hg).mp h0))⟩

theorem signed_rect (hx : Function.Injective x) (hy : Function.Injective y)
    (hs : Realizes x y A u v c) (L : Finset K) (hL : 2 < L.card)
    (U : Finset X) (V : Finset Y) (s : X → Bool) (t : Y → Bool)
    (hx0 : ∀ k ∈ L, x k ∉ U) (hy0 : ∀ k ∈ L, y k ∉ V)
    (hn : ∀ k, x k ∈ U → y k ∉ V) :
    |(L.card - (2:ℝ)) * mixed A (signing U s) (signing V t)| ≤
        2 * ∑ k ∈ L, A (x k,y k) := by
  have hi := scaled_interval hx hy hs L hL U V s t hx0 hy0 hn
  rw [signing_sub, signing_sub V, ← score_difference A u v c]
  have h1 := hi true true
  have h2 := hi false false
  have h3 := hi true false
  have h4 := hi false true
  rw [abs_le]
  constructor <;> linarith

variable [Fintype K] [DecidableEq K]

def combine (s : X → Bool) (r : K → Bool) (p : X × K) := s p.1 == r p.2

omit [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X] in
lemma sg_combine (s : X → Bool) (r : K → Bool) (i : X) (k : K) :
    sg (combine s r) (i,k) = sg s i * sg r k := by
  cases hi : s i <;> cases hk : r k <;> simp [sg,combine,hi,hk]

def rectPart (A : (X × K) × (Y × K) → ℝ) (U : Finset X) (V : Finset Y)
    (s : X → Bool) (t : Y → Bool) (k : K) :=
  ∑ i, ∑ j, A ((i,k),(j,k)) * (signing U s i * signing V t j)

def block (U : Finset X) (L : Finset K) : Finset (X × K) :=
  U ×ˢ (univ \ L)

omit [Fintype X] in
lemma signing_block (U : Finset X) (s : X → Bool) (L : Finset K) (r : K → Bool)
    (i : X) (k : K) :
    signing (block U L) (combine s r) (i,k) = signing U s i * signing (univ \ L) r k := by
  by_cases hi : i ∈ U <;> by_cases hk : k ∈ L <;> simp [signing,block,hi,hk,sg_combine]

lemma inner_average (A : (X × K) × (Y × K) → ℝ) (U : Finset X) (V : Finset Y)
    (s : X → Bool) (t : Y → Bool) (L : Finset K) :
    (𝔼 r, mixed A (signing (block U L) (combine s r)) (signing (block V L) (combine t r))) =
      ∑ k ∈ univ \ L, rectPart A U V s t k := by
  have hp (i : X) (k : K) (j : Y) (l : K) :
      (𝔼 r, signing (block U L) (combine s r) (i,k) *
        signing (block V L) (combine t r) (j,l) * A ((i,k),(j,l))) =
      if k ∉ L then (if k = l then A ((i,k),(j,k)) * (signing U s i * signing V t j) else 0)
        else 0 := by
    by_cases hk : k ∈ L
    · simp [block,signing,hk]
    by_cases hl : l ∈ L
    · have hne : k ≠ l := fun h => hk (h ▸ hl)
      simp [block,signing,hl,hne]
    have he (r : K → Bool) :
        signing (block U L) (combine s r) (i,k) * signing (block V L) (combine t r) (j,l) *
          A ((i,k),(j,l)) = (A ((i,k),(j,l)) * (signing U s i * signing V t j)) *
            (sg r k * sg r l) := by
      rw [signing_block,signing_block]
      simp only [signing,mem_sdiff,mem_univ,true_and,if_pos hk,if_pos hl]
      ring
    simp_rw [he,← mul_expect,pair_sign]
    rcases eq_or_ne k l with rfl|heq
    · simp [hk]
    · simp [heq]
  simp only [mixed,Fintype.sum_prod_type,expect_sum_comm,hp]
  rw [sum_comm]
  have hu (k : K) : (∑ i, ∑ j, ∑ l : K, if k ∉ L then
      (if k = l then A ((i,k),(j,k)) * (signing U s i * signing V t j) else 0) else 0) =
      if k ∈ L then 0 else rectPart A U V s t k := by
    by_cases hk : k ∈ L <;> simp [hk,rectPart]
  simp_rw [hu]
  have hc : univ \ L = univ.filter (fun k => k ∉ L) := by ext; simp
  rw [hc,sum_filter]
  simp only [ite_not]

#print axioms anchor_diag
#print axioms signed_rect
#print axioms inner_average
end Simultaneous
