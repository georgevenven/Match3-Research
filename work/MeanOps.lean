import MeanBound
import FixedMean
import MeanMatrix
import GenericHead
import SparseAlgorithm

/-!
Known class sizes turn conditional means into exact integer sums.
An unknown size suffices for copying class-constant data or deciding
whether any selected value is positive. All three operations are row maps
applied to the outputs of ordinary dot-product attention.
-/
noncomputable section
namespace MeanOps
open Finset ExactGather SparseRank FourierLayer
variable {N L : ℕ}

def read (mode : Mode) (L a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool)
    (v : Fin N → ℕ) : ℝ :=
  GenericHead.head mode ((2:ℝ)^L) (logits L a k active) (fun j => (v j:ℝ))

def matrix {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] (mode : Mode)
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool)
    (v : Fin N → H → O → ℕ) :=
  let f := fun i h o => (v i h o:ℝ)
  match mode with
  | .fixed => GatherMatrix.run L a k act f
  | .boundary => MeanMatrix.run L a k act f

theorem realize {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] (mode : Mode)
    (L : ℕ) (a k : Fin N → H → ℕ) (act : Fin N → H → Bool)
    (v : Fin N → H → O → ℕ) (i : Fin N) (h : H) (o : O) :
    matrix mode L a k act v i (h,o) =
    read mode L (a i h) (fun j => k j h) (fun j => act j h) (fun j => v j h o) := by
  cases mode
  · exact GatherMatrix.realize L a k act (fun j u t => (v j u t:ℝ)) i h o
  · exact MeanMatrix.realize L a k act (fun j u t => (v j u t:ℝ)) i h o

theorem error (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k : Fin N → ℕ)
    (active : Fin N → Bool) (ha : valid a k active) (v : Fin N → ℕ)
    (hv : ∀ j, v j ≤ 2^L) :
    let S := selected a k active
    |read mode L a k active v - ((∑ j ∈ S, v j : ℕ):ℝ) / (#S:ℝ)| < 1 / (4 * (2:ℝ)^L) := by
  dsimp only
  rw [Nat.cast_sum]
  cases mode
  · exact FixedMean.error hl hn a k active ha v hv
  · exact MeanBound.error hl hn a k active ha v hv

def nearest (y : ℝ) := ⌊y + (1:ℝ)/2⌋₊

theorem recover {z : ℝ} {x : ℕ} (h : |z - (x:ℝ)| < 1/2) : nearest z = x := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  unfold nearest
  rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) x])]
  constructor <;> linarith

theorem scaled (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k : Fin N → ℕ)
    (active : Fin N → Bool) (ha : valid a k active) (v : Fin N → ℕ)
    (hv : ∀ j, v j ≤ 2^L) :
    let S := selected a k active
    |(#S:ℝ) * read mode L a k active v - ((∑ j ∈ S, v j : ℕ):ℝ)| < 1/4 := by
  let S := selected a k active
  have hs : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hs' : (#S:ℝ) ≤ (2:ℝ)^L := by
    exact_mod_cast ((card_le_univ S).trans ((Fintype.card_fin _).le.trans hn))
  have hh := mul_lt_mul_of_pos_left (error mode hl hn a k active ha v hv) hs
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, mul_sub, mul_div_cancel₀ _ hs.ne'] at hh
  refine hh.trans_le ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

def sumAt (mode : Mode) (L a : ℕ) (k v : Fin N → ℕ) (c : ℕ) :=
  nearest ((c:ℝ) * read mode L a k (live N) v)

def population (a : ℕ) (k : Fin N → ℕ) := #(selected a k (live N))

theorem population_le (a : ℕ) (k : Fin N → ℕ) : population a k ≤ N :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem sum_eq (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (a : ℕ) (k v : Fin N → ℕ) (ha : ∃ i, k i = a) (hv : ∀ j, v j ≤ 2^L) :
    sumAt mode L a k v (population a k) = collect L a k v := by
  rw [collect_eq hl hn _ _ _ ha]
  obtain ⟨i,rfl⟩ := ha
  have he := scaled mode hl hn _ _ _ (SparseRank.active k i) v hv
  have ht : (∑ j ∈ selected (k i) k (live N), v j) =
      ∑ j, if k i = k j then v j else 0 := by simp [selected,live,sum_filter]
  dsimp only at he
  rw [ht] at he
  exact recover (he.trans (by norm_num))

def copy (mode : Mode) (L : ℕ) (k v : Fin N → ℕ) (i : Fin N) :=
  nearest (read mode L (k i) k (live N) v)

theorem copy_eq (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (k v : Fin N → ℕ) (i : Fin N)
    (hv : ∀ j, v j ≤ 2^L) (hc : ∀ j, k i = k j → v j = v i) :
    copy mode L k v i = v i := by
  have ha := SparseRank.active k i
  let S := selected (k i) k (live N)
  have hs : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hsum : (∑ j ∈ S, v j) = #S * v i := by
    rw [sum_congr (s₂:=S) rfl (g:=fun _ => v i) (fun j hj => hc j (by
      simpa [S,selected,live] using hj)),sum_const,smul_eq_mul]
  have he := error mode hl hn _ _ _ ha v hv
  dsimp only at he
  rw [hsum,Nat.cast_mul,mul_div_cancel_left₀ _ hs.ne'] at he
  refine recover (he.trans ?_)
  exact one_div_lt_one_div_of_lt (by norm_num) (by
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=L)])

def positive (mode : Mode) (L a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool)
    (v : Fin N → ℕ) :=
  1/2 < (N:ℝ) * read mode L a k active (fun j => if active j then v j else 0)

theorem positive_iff (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ)
    (k : Fin N → ℕ) (active : Fin N → Bool) (ha : valid a k active) (v : Fin N → ℕ)
    (hv : ∀ j, v j ≤ 2^L) :
    positive mode L a k active v ↔ 0 < gather L a k active v := by
  let f := fun j => if active j then v j else 0
  let y := read mode L a k active f
  let S := selected a k active
  let z := ∑ j ∈ S, f j
  have hS : #S ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hs : 0 < (#S:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hN : 0 < (N:ℝ) := hs.trans_le (by exact_mod_cast hS)
  have hR : (N:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hn
  have hf : ∀ j, f j ≤ 2^L := fun j => by unfold f; split <;> simp [hv]
  have he : |y - (z:ℝ) / (#S:ℝ)| < 1 / (4 * (2:ℝ)^L) := error mode hl hn _ _ _ ha f hf
  have hu : N * (1 / (4 * (2:ℝ)^L)) ≤ (1:ℝ)/4 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hg : gather L a k active v = z := by
    rw [gather_eq hl hn _ _ _ ha]
    unfold z S selected f
    rw [sum_filter]
    exact sum_congr rfl fun j _ => by cases h : active j <;> simp
  rw [hg]
  change 1/2 < (N:ℝ) * y ↔ 0 < z
  by_cases hz : z = 0
  · rw [hz] at he ⊢
    simp only [Nat.cast_zero,zero_div,sub_zero] at he
    have hh := mul_lt_mul_of_pos_left (abs_lt.mp he).2 hN
    exact iff_of_false (by linarith) (by simp)
  have he' : |(#S:ℝ)*y - z| < 1/4 := scaled mode hl hn _ _ _ ha f hf
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hy : 0 < y := pos_of_mul_pos_right (by linarith [(abs_lt.mp he').1] : 0 < (#S:ℝ)*y) hs.le
  have hh := mul_le_mul_of_nonneg_right (show (#S:ℝ) ≤ N by exact_mod_cast hS) hy.le
  exact iff_of_true (by linarith [(abs_lt.mp he').1]) (by omega)

end MeanOps
