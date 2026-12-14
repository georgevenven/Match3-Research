import HashCollision

/-!
Negating an element in `ZMod M` sums its truncated high digits in `ZMod B`
to either `0` or `-1`.
-/
noncomputable section
namespace Opposite
open Carry HashCollision

theorem pair {M B K : ℕ} [NeZero M] [NeZero B] (s : Size M B K) (u x : ZMod M) :
    (high K u x : ZMod B) + (high K u (-x) : ZMod B) = 0 ∨
    (high K u x : ZMod B) + (high K u (-x) : ZMod B) = -1 := by
  by_cases h0 : mult u * x = 0
  · left
    have hn : mult u * (-x) = 0 := by rw [mul_neg, h0, neg_zero]
    simp [high, h0, hn]
  · have hval : (mult u * x).val + (mult u * (-x)).val = K * B := by
      haveI : NeZero (mult u * x) := ⟨h0⟩
      rw [mul_neg, ZMod.val_neg_of_ne_zero (mult u * x), ← s.product]
      have hlt : (mult u * x).val < M := ZMod.val_lt _
      omega
    have hk : 0 < K := s.positive
    have hd1 : K * high K u x + low K u x = (mult u * x).val := Nat.div_add_mod _ _
    have hd2 : K * high K u (-x) + low K u (-x) = (mult u * (-x)).val := Nat.div_add_mod _ _
    have hr1 : low K u x < K := Nat.mod_lt _ hk
    have hr2 : low K u (-x) < K := Nat.mod_lt _ hk
    have hle : high K u x + high K u (-x) ≤ B := by nlinarith
    have hlt : B < high K u x + high K u (-x) + 2 := by nlinarith
    rcases (show high K u x + high K u (-x) = B ∨ high K u x + high K u (-x) + 1 = B by omega) with hB | hB
    · left
      rw [← Nat.cast_add, hB, ZMod.natCast_self]
    · right
      have hcast : ((high K u x : ZMod B) + (high K u (-x) : ZMod B)) + 1 = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_one, ← Nat.cast_add, hB, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hcast

end Opposite
