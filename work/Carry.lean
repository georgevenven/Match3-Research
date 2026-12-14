import DyadicShift
import Mathlib.Tactic.Linarith

/-!
Multiply by a common odd residue modulo M=B*K and drop the low digit
in radix K. Three translations of the truncated input account for all
possible carries. The real witness is preserved, including its indices.
-/
noncomputable section
namespace Carry
variable {M B K : ℕ} [NeZero M] [NeZero B]

def mult (u : ZMod M) := 2*u+1
def high (K : ℕ) (u x : ZMod M) := (mult u * x).val / K
def low (K : ℕ) (u x : ZMod M) := (mult u * x).val % K

def hashed (B K : ℕ) (u : ZMod M) (c : Fin 3) (x : ZMod M) : ZMod B :=
  (high K u x : ZMod B) + (c.val : ZMod B) * (3 : ZMod B)⁻¹

def test (B K : ℕ) (u x y z : ZMod M) :=
  ∃ c : Fin 3, hashed B K u c x + hashed B K u c y + hashed B K u c z = 0

def top (K : ℕ) (u x y z : ZMod M) := high K u x + high K u y + high K u z
def tailSum (K : ℕ) (u x y z : ZMod M) := low K u x + low K u y + low K u z

omit [NeZero M] in
theorem test_iff (hb : ∃ b : ℕ, B = 2^b) (K : ℕ) (u x y z : ZMod M) :
    test B K u x y z ↔ ∃ c : Fin 3, B ∣ top K u x y z + c.val := by
  unfold test
  apply exists_congr
  intro c
  have he := ZMod.mul_inv_of_unit 3 (DyadicShift.unitThree hb)
  have h : hashed B K u c x + hashed B K u c y + hashed B K u c z =
      ((top K u x y z + c.val : ℕ) : ZMod B) := by
    unfold hashed top
    push_cast
    linear_combination (c.val : ZMod B) * he
  rw [h, ZMod.natCast_eq_zero_iff]

theorem expand (K : ℕ) (u x y z : ZMod M) :
    mult u * (x+y+z) = ((K*top K u x y z + tailSum K u x y z : ℕ) : ZMod M) := by
  have hp (a : ZMod M) : mult u*a = ((K*high K u a + low K u a : ℕ) : ZMod M) := by
    unfold high low
    rw [Nat.div_add_mod,ZMod.natCast_zmod_val]
  rw [mul_add,mul_add,hp x,hp y,hp z]
  unfold top tailSum
  push_cast
  ring

omit [NeZero M] in
theorem tail_lt (hk : 0 < K) (u x y z : ZMod M) : tailSum K u x y z < 3*K := by
  have hl (a : ZMod M) : low K u a < K := Nat.mod_lt _ hk
  unfold tailSum
  have := hl x
  have := hl y
  have := hl z
  omega

/-- The slightly stronger premise covers the fixed-list obstruction. -/
theorem survives (hb : ∃ b : ℕ, B = 2^b) (hm : M = K*B)
    (u x y z : ZMod M) {s : ℕ} (hs : s < K) (he : mult u * (x+y+z) = (s : ZMod M)) :
    test B K u x y z := by
  let q := top K u x y z
  let v := tailSum K u x y z
  have hk : 0 < K := by omega
  rw [expand K] at he
  change ((K*q+v : ℕ) : ZMod M) = _ at he
  have hd : K ∣ M := ⟨B,hm⟩
  have hv : v % K = s := by
    have h := Nat.ModEq.of_dvd hd ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
    change (K*q+v) % K = s % K at h
    rwa [Nat.mul_add_mod,Nat.mod_eq_of_lt hs] at h
  let c := v/K
  have hc : c < 3 := (Nat.div_lt_iff_lt_mul hk).mpr (tail_lt hk u x y z)
  have hr : K*q+v = K*(q+c)+s := by
    rw [mul_add,add_assoc]
    have hz := Nat.div_add_mod v K
    rw [hv] at hz
    exact congrArg (K*q+·) hz.symm
  rw [hr,Nat.cast_add,add_eq_right] at he
  have hd' := (ZMod.natCast_eq_zero_iff _ _).mp he
  rw [hm,Nat.mul_dvd_mul_iff_left hk] at hd'
  exact (test_iff hb K u x y z).mpr ⟨⟨c,hc⟩,hd'⟩

theorem complete (hb : ∃ b : ℕ, B = 2^b) (hm : M = K*B) (hk : 0 < K)
    (u x y z : ZMod M) (he : x+y+z = 0) : test B K u x y z :=
  survives hb hm u x y z hk (by rw [he,mul_zero,Nat.cast_zero])

/-- The multiplied sum is in the cyclic interval [-2K,3K). -/
theorem window (hb : ∃ b : ℕ, B = 2^b) (hm : M = K*B) (hk : 0 < K)
    (u x y z : ZMod M) (ht : test B K u x y z) :
    ∃ v : ℕ, v < 5*K ∧ mult u*(x+y+z) + (↑(2*K:ℕ) : ZMod M) = v := by
  obtain ⟨c,hc⟩ := (test_iff hb K u x y z).mp ht
  have hzero : ((K*(top K u x y z+c.val) : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_of_eq hm) (Nat.mul_dvd_mul_left K hc))
  refine ⟨(2-c.val)*K + tailSum K u x y z, ?_, ?_⟩
  · have hl : (2-c.val)*K ≤ 2*K := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have := tail_lt hk u x y z
    omega
  · rw [expand K]
    have hc2 : c.val ≤ 2 := by omega
    rw [Nat.cast_add (R:=ZMod M) ((2-c.val)*K),Nat.cast_mul (2-c.val),Nat.cast_sub hc2]
    push_cast at hzero ⊢
    linear_combination hzero

end Carry
