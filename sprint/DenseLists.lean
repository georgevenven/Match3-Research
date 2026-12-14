import Mathlib.Analysis.Fourier.ZMod

/-!
Probabilistic existence of small per-vertex witness lists hitting every dense
subset of `Fin K` on all but fewer than `K` vertices.
-/
noncomputable section
namespace DenseLists
open Finset
open scoped Classical

private lemma pow_255_le : 2 * 255 ^ 256 ≤ 256 ^ 256 := by decide

private lemma bad_factor {K y : ℕ} (hy : K ≤ 256 * y) :
    2 * (K - y) ^ 256 ≤ K ^ 256 := by
  have h1 : 256 * (K - y) ≤ 255 * K := by omega
  have h2 : 256 ^ 256 * (K - y) ^ 256 ≤ 255 ^ 256 * K ^ 256 := by
    simpa [mul_pow] using Nat.pow_le_pow_left h1 256
  have h3 : 256 ^ 256 * (2 * (K - y) ^ 256) ≤ 256 ^ 256 * K ^ 256 := by
    calc 256 ^ 256 * (2 * (K - y) ^ 256)
        = 2 * (256 ^ 256 * (K - y) ^ 256) := by ring
      _ ≤ 2 * (255 ^ 256 * K ^ 256) := Nat.mul_le_mul_left 2 h2
      _ = (2 * 255 ^ 256) * K ^ 256 := by ring
      _ ≤ 256 ^ 256 * K ^ 256 := Nat.mul_le_mul_right _ pow_255_le
  exact Nat.le_of_mul_le_mul_left h3 (pow_pos (by decide) 256)

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc n.choose k
      ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

theorem build {V : Type} [Fintype V] {K L : ℕ} (hk : 0 < K) (hl : 0 < L)
    (hd : Fintype.card V ≤ 2^L) :
    ∃ P : V → Finset (Fin K),
      (∀ v, #(P v) ≤ 1024*L) ∧
      ∀ Y : Finset (Fin K), K ≤ 256*#Y →
        #(univ.filter fun v => Disjoint (P v) Y) < K := by
  let t : ℕ := 1024 * L
  let Ω := V × Fin t → Fin K
  let Bad (Y : Finset (Fin K)) (S : Finset V) : Finset Ω :=
    Fintype.piFinset fun x : V × Fin t =>
      if x ∈ S ×ˢ (univ : Finset (Fin t)) then Yᶜ else (univ : Finset (Fin K))
  let Ys : Finset (Finset (Fin K)) := univ.filter fun Y => K ≤ 256 * #Y
  let Ss : Finset (Finset V) := (univ : Finset V).powersetCard K
  let Pairs := Ys ×ˢ Ss
  let AllBad : Finset Ω := Pairs.biUnion fun p => Bad p.1 p.2
  have hΩ_card : Fintype.card Ω = K ^ (Fintype.card V * t) := by
    simp [Ω, Fintype.card_prod, Fintype.card_fin]
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [hΩ_card]
    exact pow_pos hk _
  have hBad_card : ∀ (Y : Finset (Fin K)) (S : Finset V), #S = K →
      #(Bad Y S) = (K - #Y) ^ (K * t) * K ^ (Fintype.card V * t - K * t) := by
    intro Y S hS
    let D : Finset (V × Fin t) := S ×ˢ (univ : Finset (Fin t))
    have hD_card : #D = K * t := by
      simp [D, card_product, hS]
    have hDc_card : #(Dᶜ) = Fintype.card V * t - K * t := by
      rw [card_compl, Fintype.card_prod, Fintype.card_fin, hD_card]
    have hYc_card : #(Yᶜ) = K - #Y := by
      rw [card_compl, Fintype.card_fin]
    change #(Fintype.piFinset fun x : V × Fin t =>
      if x ∈ D then Yᶜ else (univ : Finset (Fin K))) = _
    rw [Fintype.card_piFinset]
    have hite :
        (∏ x : V × Fin t, #(if x ∈ D then Yᶜ else (univ : Finset (Fin K)))) =
        ∏ x : V × Fin t, (if x ∈ D then #(Yᶜ) else #(univ : Finset (Fin K))) := by
      refine prod_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    rw [hite, prod_ite, prod_const, prod_const]
    have hf1 : (univ.filter fun x : V × Fin t => x ∈ D) = D := by
      ext x; simp
    have hf2 : (univ.filter fun x : V × Fin t => x ∉ D) = Dᶜ := by
      ext x; simp
    rw [hf1, hf2, hD_card, hDc_card, hYc_card, card_univ, Fintype.card_fin]
  have hper : ∀ p ∈ Pairs, 2 ^ (4 * L * K) * #(Bad p.1 p.2) ≤ Fintype.card Ω := by
    intro p hp
    rcases mem_product.mp hp with ⟨hYmem, hSmem⟩
    have hY : K ≤ 256 * #p.1 := (mem_filter.mp hYmem).2
    have hS : #p.2 = K := (mem_powersetCard.mp hSmem).2
    have hKV : K ≤ Fintype.card V := by
      rw [← hS, ← card_univ]
      exact card_le_card (subset_univ p.2)
    have hKt_le : K * t ≤ Fintype.card V * t := Nat.mul_le_mul_right t hKV
    have hpow : 2 ^ (4 * L * K) * (K - #p.1) ^ (K * t) ≤ K ^ (K * t) := by
      have hKt : K * t = 256 * (4 * L * K) := by
        dsimp [t]; ring
      rw [hKt, pow_mul (K - #p.1) 256, pow_mul K 256, ← mul_pow]
      exact Nat.pow_le_pow_left (bad_factor hY) (4 * L * K)
    rw [hBad_card p.1 p.2 hS, ← mul_assoc, hΩ_card]
    calc 2 ^ (4 * L * K) * (K - #p.1) ^ (K * t) * K ^ (Fintype.card V * t - K * t)
        ≤ K ^ (K * t) * K ^ (Fintype.card V * t - K * t) := Nat.mul_le_mul_right _ hpow
      _ = K ^ (K * t + (Fintype.card V * t - K * t)) := (pow_add K _ _).symm
      _ = K ^ (Fintype.card V * t) := by rw [Nat.add_sub_of_le hKt_le]
  have hYs_le : #Ys ≤ 2 ^ K := by
    calc #Ys ≤ #(univ : Finset (Finset (Fin K))) := card_filter_le _ _
      _ = 2 ^ K := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  have hSs_le : #Ss ≤ 2 ^ (L * K) := by
    calc #Ss = (Fintype.card V).choose K := by simp [Ss, card_powersetCard]
      _ ≤ (Fintype.card V) ^ K := choose_le_pow _ _
      _ ≤ (2 ^ L) ^ K := Nat.pow_le_pow_left hd K
      _ = 2 ^ (L * K) := (pow_mul 2 L K).symm
  have hPairs_le : #Pairs ≤ 2 ^ (2 * L * K) := by
    have hexp : K + L * K ≤ 2 * L * K := by
      have h1 : K ≤ L * K := by
        simpa using Nat.mul_le_mul_right K hl
      calc K + L * K ≤ L * K + L * K := Nat.add_le_add_right h1 _
        _ = 2 * L * K := by ring
    calc #Pairs = #Ys * #Ss := card_product _ _
      _ ≤ 2 ^ K * 2 ^ (L * K) := Nat.mul_le_mul hYs_le hSs_le
      _ = 2 ^ (K + L * K) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * L * K) := Nat.pow_le_pow_right (by decide) hexp
  have hpow_lt : 2 ^ (2 * L * K) < 2 ^ (4 * L * K) := by
    have hexp_lt : 2 * L * K < 4 * L * K :=
      Nat.mul_lt_mul_of_pos_right (by omega : 2 * L < 4 * L) hk
    exact Nat.pow_lt_pow_right (by decide) hexp_lt
  have hAll_lt : 2 ^ (4 * L * K) * #AllBad < 2 ^ (4 * L * K) * Fintype.card Ω := by
    calc 2 ^ (4 * L * K) * #AllBad
        ≤ 2 ^ (4 * L * K) * ∑ p ∈ Pairs, #(Bad p.1 p.2) :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Pairs, 2 ^ (4 * L * K) * #(Bad p.1 p.2) := mul_sum _ _ _
      _ ≤ ∑ _p ∈ Pairs, Fintype.card Ω := sum_le_sum hper
      _ = #Pairs * Fintype.card Ω := by simp
      _ ≤ 2 ^ (2 * L * K) * Fintype.card Ω := Nat.mul_le_mul_right _ hPairs_le
      _ < 2 ^ (4 * L * K) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hpow_lt hΩ_pos
  have hproper : #AllBad < #(univ : Finset Ω) := by
    rw [card_univ]
    exact Nat.lt_of_mul_lt_mul_left hAll_lt
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hproper
  refine ⟨fun v => univ.image fun i : Fin t => f (v, i), ?_, ?_⟩
  · intro v
    exact card_image_le.trans (by simp [t])
  · intro Y hY
    by_contra hge
    have hK_le : K ≤ #(univ.filter fun v => Disjoint (univ.image fun i : Fin t => f (v, i)) Y) :=
      Nat.le_of_not_lt hge
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hK_le
    have hpair : (Y, S) ∈ Pairs :=
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hY⟩,
        mem_powersetCard.mpr ⟨subset_univ _, hS_card⟩⟩
    have hfBad : f ∈ Bad Y S := by
      refine Fintype.mem_piFinset.mpr fun x => ?_
      split_ifs with hx
      · have hv : x.1 ∈ S := (mem_product.mp hx).1
        have hdisj : Disjoint (univ.image fun i : Fin t => f (x.1, i)) Y :=
          (mem_filter.mp (hS_sub hv)).2
        have hmem : f x ∈ univ.image fun i : Fin t => f (x.1, i) :=
          mem_image.mpr ⟨x.2, mem_univ _, rfl⟩
        exact mem_compl.mpr (disjoint_left.mp hdisj hmem)
      · exact mem_univ _
    exact hf (mem_biUnion.mpr ⟨(Y, S), hpair, hfBad⟩)

end DenseLists
