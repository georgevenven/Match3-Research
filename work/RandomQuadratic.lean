import DyadicTrials

/-! High-probability reduction to exactly N^2, for every positive original
modulus and length N ≥ 19. No rounding or OR across individual witnesses is
needed. The error set depends on the input, but not the index policy. -/
noncomputable section
namespace RandomQuadratic
open Finset CountOracle MinTrials HashedCounts DyadicTrials
open scoped Classical
variable {N M r : ℕ} [NeZero r]

def algorithm (b M : ℕ) (O : Oracle N) (U : Fin r → ZMod (total N M)) : Oracle N :=
  solveAt (base N) (radix M) M (ConstantBridge.reduce O (N^2) (base N) b 32768) U

def exceptions (M r : ℕ) (x : Fin N → ℕ) :=
  failAt (total N M) (base N) (radix M) M r x

omit [NeZero r] in
theorem probability (hn : 19 ≤ N) (M r : ℕ) (x : Fin N → ℕ) :
    (#(exceptions M r x) : ℝ) / (total N M : ℝ)^r ≤ (3*N:ℝ) / 2^r := by
  have hs : 360 ≤ N^2 := (by decide : 360 ≤ 19^2).trans (Nat.pow_le_pow_left hn _)
  obtain ⟨h,_,_,hb,_⟩ := parameters N M hs
  have hr : #(exceptions M r x) * 2^r ≤ 3*N*(total N M)^r :=
    few h hb r M x
  have ht : 0 < (total N M : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hr

theorem boolean (b M : ℕ) (O D : Oracle N) (h : SupportOracle.Agrees (N^2) O D)
    (U : Fin r → ZMod (total N M)) (x : Fin N → ℕ) (i : Fin N) :
    0 < algorithm b M O U x i ↔ 0 < algorithm b M D U x i := by
  have hn : 0 < N := Nat.zero_lt_of_lt i.isLt
  exact same (SupportOracle.transfer h (by positivity) _ _ _) U _ _ x i

omit [NeZero r] in
theorem transfer (hn : 19 ≤ N) :
    ∃ b : ℕ, ∀ M r : ℕ, ∀ [NeZero r], ∀ (x : Fin N → ℕ), (∀ j, x j < M) →
      (#(exceptions M r x) : ℝ) / (total N M : ℝ)^r ≤ (3*N:ℝ) / 2^r ∧
      ∀ (f : Rule N) (O D : Oracle N), implements f (N^2) O →
        SupportOracle.Agrees (N^2) D O →
        ∀ U : Fin r → ZMod (total N M),
          (∀ i, spec f M x i ≤ algorithm b M O U x i) ∧
          (∀ i, 0 < spec f M x i → 0 < algorithm b M D U x i) ∧
          (U ∉ exceptions M r x → algorithm b M O U x = spec f M x ∧
            ∀ i, 0 < algorithm b M D U x i ↔ 0 < spec f M x i) := by
  have hs : 360 ≤ N^2 := (by decide : 360 ≤ 19^2).trans (Nat.pow_le_pow_left hn _)
  obtain ⟨b,hb,hbC,cop,hbp⟩ := ConstantBridge.choose hs (parameters N 1 hs).2.2.2.2
  refine ⟨b,?_⟩
  intro M r _ x hx
  refine ⟨probability hn M r x,?_⟩
  intro f O D ho ha U
  have hl := ConstantBridge.transfer ho hb hbC (by decide) cop hbp
  obtain ⟨hsz,hm,hbase,_,_⟩ := parameters N M hs
  obtain ⟨low,eq⟩ := correct hl hsz hm hbase x hx U
  have he (i) := boolean b M D O ha U x i
  refine ⟨low,fun i hi => (he i).mpr (hi.trans_le (low i)),fun h => ⟨eq h,?_⟩⟩
  intro i
  have ee : algorithm b M O U x = spec f M x := eq h
  exact (he i).trans (by rw [ee])

end RandomQuadratic
