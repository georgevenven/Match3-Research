import CubeModel

/-! Exact integer thresholds for the two ways of satisfying
CubeChain.Fits. Minimality below refers only to this predicate. -/
noncomputable section
namespace Diversity
open Finset
variable {D M N B : ℕ}

theorem exists_square (D : ℕ) : ∃ b : ℕ, D ≤ b^2 :=
  ⟨D,by nlinarith [Nat.mul_self_le_mul_self (Nat.zero_le D)]⟩

def square (D : ℕ) := Nat.find (exists_square D)

theorem square_le : square D ≤ B ↔ D ≤ B^2 := by
  constructor
  · intro h
    exact (Nat.find_spec (exists_square D)).trans (Nat.pow_le_pow_left h _)
  · exact Nat.find_min' (exists_square D)

def ratio (M D : ℕ) := (M+D-1)/D

theorem ratio_le (hd : 0 < D) : ratio M D ≤ B ↔ M ≤ B*D := by
  rw [ratio,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

def localSlots (M D : ℕ) := min (square D) (ratio M D)

theorem local_le (hd : 0 < D) :
    localSlots M D ≤ B ↔ D ≤ B^2 ∨ M ≤ B*D := by
  rw [localSlots,min_le_iff,square_le,ratio_le hd]

theorem exists_crossover (M : ℕ) : ∃ b : ℕ, M ≤ b*(b^2+1) :=
  ⟨M,Nat.le_mul_of_pos_right _ (by omega)⟩

def crossover (M : ℕ) := Nat.find (exists_crossover M)

theorem crossover_le : crossover M ≤ B ↔ M ≤ B*(B^2+1) := by
  constructor
  · intro h
    exact (Nat.find_spec (exists_crossover M)).trans
      (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.pow_le_pow_left h _) _))
  exact Nat.find_min' (exists_crossover M)

def uniform (N M : ℕ) := min (square N) (crossover M)

theorem uniform_le :
    uniform N M ≤ B ↔ N ≤ B^2 ∨ M ≤ B*(B^2+1) := by
  rw [uniform,min_le_iff,square_le,crossover_le]

theorem local_uniform (hd : 0 < D) (hn : D ≤ N) : localSlots M D ≤ uniform N M := by
  rw [local_le hd]
  rcases (uniform_le (M:=M) (N:=N)).mp le_rfl with h|h
  · exact Or.inl (hn.trans h)
  by_cases hx : D ≤ (uniform N M)^2
  · exact Or.inl hx
  · exact Or.inr (h.trans (Nat.mul_le_mul_left _ (by omega)))

theorem positive (hd : 0 < D) (hm : 0 < M) : 0 < localSlots M D := by
  by_contra! hh
  rw [local_le hd] at hh
  simp at hh
  omega

theorem cap (N M : ℕ) : uniform N M ≤ M :=
  (min_le_right ..).trans (Nat.find_min' (exists_crossover M) (Nat.le_mul_of_pos_right _ (by omega)))

def middle (N M : ℕ) := (uniform N M - 1)^2 + 1

theorem maximum (hn : 0 < N) (hm : 0 < M) :
    1 ≤ middle N M ∧ middle N M ≤ min N M ∧
    localSlots M (middle N M) = uniform N M := by
  let u := uniform N M - 1
  have hpos : 0 < uniform N M := (positive (by decide : 0 < 1) hm).trans_le (local_uniform (by decide) hn)
  have hnot : ¬ uniform N M ≤ u := by dsimp [u]; omega
  rw [uniform_le] at hnot
  push Not at hnot
  have hd : middle N M ≤ N := hnot.1
  have hd' : middle N M ≤ M := by
    by_cases he : u = 0
    · change u^2 + 1 ≤ M
      simpa [he] using hm
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)).trans hnot.2.le
  have hd0 : 0 < middle N M := Nat.succ_pos _
  refine ⟨hd0,le_min hd hd',le_antisymm (local_uniform hd0 hd) ?_⟩
  by_contra! h
  have hle : localSlots M (middle N M) ≤ u := by dsimp [u]; omega
  rcases (local_le hd0).mp hle with h0|h0
  · exact (Nat.not_succ_le_self _) h0
  · exact (not_le.mpr hnot.2) h0

theorem minimax (hn : 0 < N) (hm : 0 < M) :
    (∀ D : ℕ, 1 ≤ D → D ≤ min N M → D ≤ B^2 ∨ M ≤ B*D) ↔ uniform N M ≤ B := by
  obtain ⟨h1,h2,h3⟩ := maximum hn hm
  refine ⟨fun h => h3 ▸ (local_le h1).mpr (h _ h1 h2),?_⟩
  intro h D hD hd
  exact (local_le hD).mp ((local_uniform hD (le_min_iff.mp hd).1).trans h)

end Diversity
