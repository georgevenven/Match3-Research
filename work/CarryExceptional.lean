import Carry
import DyadicSplit
import TagArithmetic

/-!
If K divides the triple sum, the discarded digits have sum 0, K or
2K. The first case holds for all odd multipliers or for none of them.
In either event all hits fit in a single cyclic interval of length 4K.
-/
noncomputable section
namespace CarryExceptional
open Carry
variable {M B K : ℕ} [NeZero M] [NeZero B]

omit [NeZero M] in
theorem multiple (hd : K ∣ M) (x y : ZMod M) (hy : K ∣ y.val) : K ∣ (x*y).val := by
  rw [ZMod.val_mul, Nat.dvd_mod_iff hd]
  exact dvd_mul_of_dvd_right hy _

theorem low_eq_zero (hm : ∃ a, M = 2^a) (hd : K ∣ M) (x u : ZMod M) :
    low K u x = 0 ↔ K ∣ x.val := by
  unfold low
  rw [← Nat.dvd_iff_mod_eq_zero]
  refine ⟨fun h => ?_,multiple hd _ _⟩
  have he := multiple hd (mult u)⁻¹ _ h
  rw [← mul_assoc,ZMod.inv_mul_of_unit (mult u) (DyadicShift.unit hm u),one_mul] at he
  exact he

theorem all_zero (hm : ∃ a, M = 2^a) (hd : K ∣ M)
    (x y z u : ZMod M) : tailSum K u x y z = 0 ↔ K ∣ x.val ∧ K ∣ y.val ∧ K ∣ z.val := by
  simp only [tailSum,Nat.add_eq_zero_iff,low_eq_zero hm hd,and_assoc]

theorem tail_multiple (hd : K ∣ M) (x y z u : ZMod M) (h : K ∣ (x+y+z).val) :
    K ∣ tailSum K u x y z := by
  have he := multiple hd (mult u) _ h
  rw [expand K,ZMod.val_natCast,Nat.dvd_mod_iff hd] at he
  exact (Nat.dvd_add_iff_right (dvd_mul_right K _)).mpr he

theorem short (hm : ∃ a, M = 2^a) (hb : ∃ b, B = 2^b) (h : M = K*B)
    (hk : 0 < K) (x y z : ZMod M) (hz : K ∣ (x+y+z).val) :
    ∃ o : ZMod M, ∀ u : ZMod M, test B K u x y z →
      ∃ v : ℕ, v < 4*K ∧ mult u*(x+y+z)+o = (v:ZMod M) := by
  have hd : K ∣ M := ⟨B,h⟩
  have hi (u : ZMod M) (ht : test B K u x y z) : ∃ c : Fin 3,
      mult u * (x+y+z) + (c.val:ZMod M)*K = (tailSum K u x y z : ZMod M) := by
    obtain ⟨c,hc⟩ := (test_iff hb K u x y z).mp ht
    have hzero : ((K*(top K u x y z+c.val) : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_of_eq h) (Nat.mul_dvd_mul_left K hc))
    refine ⟨c,?_⟩
    rw [expand K]
    push_cast at hzero ⊢
    linear_combination hzero
  by_cases h0 : K ∣ x.val ∧ K ∣ y.val ∧ K ∣ z.val
  · refine ⟨2*(K:ZMod M),?_⟩
    intro u ht
    obtain ⟨c,he⟩ := hi u ht
    rw [(all_zero hm hd x y z u).mpr h0,Nat.cast_zero] at he
    refine ⟨(2-c.val)*K,lt_of_le_of_lt (Nat.mul_le_mul_right K (Nat.sub_le 2 c.val))
      (by omega : 2*K < 4*K),?_⟩
    rw [Nat.cast_mul,Nat.cast_sub (show c.val ≤ 2 by omega)]
    push_cast
    linear_combination he
  · refine ⟨(K:ZMod M),?_⟩
    intro u ht
    obtain ⟨c,he⟩ := hi u ht
    have hl := tail_lt hk u x y z
    have hm' := tail_multiple hd x y z u hz
    have hpos : 0 < tailSum K u x y z := Nat.pos_of_ne_zero
      (fun hzero => h0 ((all_zero hm hd x y z u).mp hzero))
    have hle := Nat.le_of_dvd hpos hm'
    have hc : c.val*K ≤ 2*K := Nat.mul_le_mul_right _ (by omega)
    refine ⟨tailSum K u x y z + K - c.val*K,by omega,?_⟩
    rw [Nat.cast_sub (by omega : c.val*K ≤ tailSum K u x y z + K)]
    push_cast
    linear_combination he

theorem avoid (hm : ∃ a, M = 2^a) (hb : ∃ b, B = 2^b) (h : M = K*B)
    (hk : 0 < K) (h4 : 4 ∣ B) (x y z : ZMod M) (hx : x+y+z ≠ 0)
    (hd : 4*K ∣ (x+y+z).val) (u : ZMod M) : ¬ test B K u x y z := by
  intro ht
  obtain ⟨v,hv,he⟩ := window hb h hk u x y z ht
  let p := mult u*(x+y+z)
  have h4' : 4*K ∣ M :=
    dvd_trans (Nat.mul_dvd_mul_right h4 K) (dvd_of_eq (by rw [h,mul_comm]))
  have hd' : 4*K ∣ p.val := multiple h4' _ _ hd
  have he' : ((p.val + 2*K : ℕ) : ZMod M) = (v:ZMod M) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    exact he
  have hh := Nat.ModEq.of_dvd h4' ((ZMod.natCast_eq_natCast_iff _ _ _).mp he')
  have hz : p.val ≡ 0 [MOD 4*K] := Nat.modEq_zero_iff_dvd.mpr hd'
  have eq : 2*K = v := by
    apply TagArithmetic.lift_eq (M:=4*K) _ (by omega) (by omega)
    rw [ZMod.natCast_eq_natCast_iff]
    simpa only [zero_add] using (hz.add_right (2*K)).symm.trans hh
  rw [← eq, add_eq_right] at he
  apply hx
  exact (DyadicShift.unit hm u).mul_left_cancel (by rw [mul_zero]; exact he)

end CarryExceptional
