import SumsetWires

/-! A common upper bound for the parallel trial layer and the optional
rank computation. The product m*p*H*D pays for parallel copies twice. -/
namespace SumsetBudget
open SumsetPool SumsetBatch
variable {N B L n : ℕ}

def count (n L : ℕ) := Fintype.card (Jobs n L)

def width (B L n : ℕ) := count n L * DigitBudget.width (colors B L) (84*L)
def heads (L n : ℕ) := count n L * DigitBudget.heads (84*L)
def cost (B L n : ℕ) := width B L n * (768 * (84*L)) * heads L n * 3

theorem bits (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (hb : B ≤ 2^L) :
    2 ≤ DigitTheorem.bits N (colors B L) (colors B L) ∧
    DigitTheorem.bits N (colors B L) (colors B L) ≤ 84*L := by
  have hh : N ≤ 2^(14*L) :=
    (show N ≤ 2^L by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : max N (max (colors B L) (colors B L)) ≤ 2^(14*L) :=
    max_le hh (max_le (colors_le hl hb) (colors_le hl hb))
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm
  unfold DigitTheorem.bits DigitTheorem.base
  omega

theorem dimensions (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (hb : B ≤ 2^L) (npos : 0 < n) :
    let K := colors B L
    let T := DigitTheorem.bits N K K
    max (51*L+51) (count n L * DigitBudget.width K T) ≤ width B L n ∧
    max (L+1) (count n L * DigitBudget.heads T) ≤ heads L n := by
  obtain ⟨h₁,h₂⟩ := bits hl hn hb
  have hp : 1 ≤ count n L := by
    rw [count,card]
    exact Nat.succ_le_iff.mpr (by positivity)
  have hu := DigitBudget.dimensions (colors B L) (84*L) (by omega)
  have hv := DigitBudget.dimensions (colors B L) _ h₁
  simp only [width,heads,hv.1,hu.1,hv.2,hu.2]
  constructor <;> apply max_le
  · exact le_trans (by nlinarith : 51*L+51 ≤ 9*(colors B L+1)*(864*(84*L)+21))
      (Nat.le_mul_of_pos_left _ hp)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  · exact le_trans (by omega : L+1 ≤ 9*(288*(84*L)+7)) (Nat.le_mul_of_pos_left _ hp)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem count_le (hl : 2 ≤ L) (n : ℕ) : count n L ≤ 297*n*L^2 := by
  rw [count,card,check]
  calc
    _ ≤ 9*n*(33*L^2) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

def C : ℕ := 297^2 * 50000000000 * 92161 * 84^3

theorem bound (hl : 2 ≤ L) (hb : 0 < B) (n : ℕ) :
    cost B L n ≤ C * B * n^2 * L^11 := by
  have hK : colors B L+1 ≤ 92161*B*L^4 := by
    unfold colors
    have hp : 0 < B*L^4 := by positivity
    nlinarith
  calc
    _ = (count n L)^2 * DigitBudget.cost (colors B L) (84*L) := by
      unfold cost width heads DigitBudget.cost
      ring
    _ ≤ (297*n*L^2)^2 * (50000000000 * (92161*B*L^4) * (84*L)^3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (count_le hl n) _)
        ((DigitBudget.bound _ _ (by omega)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)))
    _ = _ := by unfold C; ring

theorem cube (hl : 2 ≤ L) (hb : 0 < B) (hc : B^3 ≤ N) (c : ℕ) :
    cost B L (c*L)^3 ≤ (C*c^2)^3 * N * L^39 := by
  calc
    _ ≤ (C * B * (c*L)^2 * L^11)^3 := Nat.pow_le_pow_left (bound hl hb _) _
    _ = (C*c^2)^3 * B^3 * L^39 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)

end SumsetBudget
