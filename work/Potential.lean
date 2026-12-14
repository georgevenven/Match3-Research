import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The extremal inequality for a greater-than query. The key potential is
D^9 / (A B)^5. We clear denominators so empty rectangles are harmless.
-/
namespace Potential

def cap (n h a b d : ℕ) : Prop :=
  d^9 ≤ 16^n * (100^9)^h * (a*b)^5

variable {n h a b i j d e : ℕ}

theorem small (he : d ≤ a*b) (hs : a*b ≤ 2^n) : cap n h a b d := by
  have ht : (a*b)^4 ≤ 16^n := by
    refine (Nat.pow_le_pow_left hs 4).trans_eq ?_
    rw [← pow_mul, mul_comm n, pow_mul]
    rfl
  have hun : 1 ≤ (100^9)^h := Nat.one_le_pow h _ (by decide)
  calc
    d^9 ≤ (a*b)^9 := Nat.pow_le_pow_left he _
    _ = (a*b)^4 * (a*b)^5 := by ring
    _ ≤ 16^n * (100^9)^h * (a*b)^5 := Nat.mul_le_mul_right _ <|
      ht.trans (Nat.le_mul_of_pos_right _ hun)

theorem zero (n h a b : ℕ) : cap n h a b 0 := by
  unfold cap
  simp

/-- If a parent violates the cap, each of the two rectangles where a
comparison is settled has strictly less than a hundredth of its mass. -/
theorem cross (bad : ¬cap n (h+1) a b d) (child : cap n h i j e)
    (ia : i ≤ a) (jb : j ≤ b) : 100*e < d := by
  apply (Nat.pow_lt_pow_iff_left (n:=9) (by decide)).mp
  have hw : 16^n*(100^9)^h*(i*j)^5 ≤ 16^n*(100^9)^h*(a*b)^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul ia jb) 5)
  apply lt_of_le_of_lt _ (Nat.lt_of_not_ge bad)
  rw [mul_pow, pow_succ (100^9) h]
  refine (Nat.mul_le_mul_left (100^9) (child.trans hw)).trans_eq ?_
  ring

/-- The less balanced side split may be arbitrary. The other split has
relative part sizes at most 2/3. An arithmetic-geometric mean inequality
then loses a constant in the mass allowed on each same-side rectangle. -/
theorem same (bad : ¬cap n h a b d) (child : cap n h i j e)
    (ia : 3*i ≤ 2*a) (jb : j ≤ b) :
    100*e*(a*b) ≤ 49*d*(i*b+a*j) := by
  have hrel : e^9*(a*b)^5 ≤ d^9*(i*j)^5 := by
    refine (Nat.mul_le_mul_right _ child).trans ?_
    rw [mul_assoc, mul_comm ((i*j)^5), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.lt_of_not_ge bad).le
  have area : 3*(i*j) ≤ 2*(a*b) := by
    simpa only [mul_assoc] using Nat.mul_le_mul ia jb
  have amgm : 4*(i*j)*(a*b) ≤ (i*b+a*j)^2 := by
    nlinarith only [sq_nonneg ((i:ℤ)*b-(a:ℤ)*j)]
  have hconst : 100^18 * 2 ≤ 3 * 49^18 * 4^9 := by norm_num
  apply (Nat.pow_le_pow_iff_left (n:=18) (by decide)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  calc
    3 * (100*e*(a*b))^18 = 3*100^18*(a*b)^8*(e^9*(a*b)^5)^2 := by ring
    _ ≤ 3*100^18*(a*b)^8*(d^9*(i*j)^5)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrel _)
    _ = 100^18*d^18*(i*j)^9*(a*b)^8*(3*(i*j)) := by ring
    _ ≤ 100^18*d^18*(i*j)^9*(a*b)^8*(2*(a*b)) := Nat.mul_le_mul_left _ area
    _ = (100^18 * 2)*(d^18*(i*j)^9*(a*b)^9) := by ring
    _ ≤ (3*49^18*4^9)*(d^18*(i*j)^9*(a*b)^9) := Nat.mul_le_mul_right _ hconst
    _ = 3*49^18*d^18*(4*(i*j)*(a*b))^9 := by ring
    _ ≤ 3*49^18*d^18*((i*b+a*j)^2)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left amgm _)
    _ = 3*(49*d*(i*b+a*j))^18 := by ring

theorem combine {a₀ a₁ b₀ b₁ u v w z : ℕ} (ha : a₀+a₁ = a) (hb : b₀+b₁ = b)
    (hpos : 0 < a*b) (h0 : 3*a₀ ≤ 2*a) (h1 : 3*a₁ ≤ 2*a)
    (hd : u+v+w+z = d)
    (hu : cap n (h+1) a₀ b₀ u) (hv : cap n h a₀ b₁ v)
    (hw : cap n h a₁ b₀ w) (hz : cap n (h+1) a₁ b₁ z) : cap n (h+1) a b d := by
  by_contra bad
  have hlow := same bad hu h0 (by omega)
  have hhigh := same bad hz h1 (by omega)
  have hv' := cross bad hv (by omega) (by omega)
  have hw' := cross bad hw (by omega) (by omega)
  have diag : 100*(u+z) ≤ 98*d := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = 100*u*(a*b)+100*z*(a*b) := by ring
      _ ≤ _ := Nat.add_le_add hlow hhigh
      _ = _ := by rw [← ha, ← hb]; ring
  omega

theorem root (hc : cap n h (2^n) (2^n) (3^n)) : n ≤ 256*h := by
  have hrel : 19683^n ≤ 16384^n * (100^9)^h := by
    unfold cap at hc
    rw [← pow_mul, mul_comm n, pow_mul] at hc
    conv_rhs at hc =>
      rw [mul_right_comm, ← mul_pow, ← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    exact hc
  have hbase : 16384^256 * 100^9 ≤ 19683^256 := by decide
  by_contra! hbad
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hbad
  rw [hm] at hrel
  have hg : 16384^(256*h) * (100^9)^h ≤ 19683^(256*h) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hbase _
  have gt := Nat.pow_lt_pow_left (show 16384 < 19683 by decide) (Nat.succ_ne_zero m)
  apply (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left gt
    (show 0 < 19683^(256*h) by positivity)))
  rw [← pow_add]
  rw [show 256*h+m+1 = 256*h+(m+1) by omega] at hrel
  refine hrel.trans ?_
  rw [pow_add, mul_right_comm]
  exact Nat.mul_le_mul_right _ hg

end Potential
