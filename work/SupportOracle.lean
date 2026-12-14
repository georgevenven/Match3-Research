import ConstantBridge

/-!
Support agreement transfers through the tagged count reduction and constant-factor
modulus bridge, because every oracle query is reduced modulo `C` and combined only
by nonnegative sums and conditional selectors.
-/
noncomputable section
namespace SupportOracle
open CountOracle Finset

variable {N C B b p : ℕ} {O D : Oracle N}

def Agrees (C : ℕ) (O D : Oracle N) :=
  ∀ (x : Fin N → ℕ), (∀ i, x i < C) → ∀ i, 0 < O x i ↔ 0 < D x i

private theorem sum_pos_iff {α : Type*} {s : Finset α} {f : α → ℕ} :
    0 < ∑ a ∈ s, f a ↔ ∃ a ∈ s, 0 < f a := by
  simp only [Nat.pos_iff_ne_zero, ne_eq, sum_eq_zero_iff, not_forall, exists_prop]

private theorem ask (h : Agrees C O D) (hc : 0 < C) (b t : ℕ)
    (x s : Fin N → ℕ) (u : ℕ) (i : Fin N) :
    0 < TaggedOracle.ask O C b t x s u i ↔ 0 < TaggedOracle.ask D C b t x s u i := by
  unfold TaggedOracle.ask
  simp only [sum_pos_iff]
  exact exists_congr fun c => and_congr_right fun _ =>
    h (fun j => CubicTags.encode C b t c.val u (x j) (s j))
      (fun j => Nat.mod_lt _ hc) i

private theorem entry (h : Agrees C O D) (hc : 0 < C) (b t p : ℕ)
    (x : Fin N → ℕ) (z : ℕ × ℕ) (i : Fin N) :
    0 < TaggedOracle.entry O C b t p x z i ↔ 0 < TaggedOracle.entry D C b t p x z i := by
  unfold TaggedOracle.entry
  split_ifs
  · exact ask h hc b t x _ _ i
  · exact Iff.rfl

theorem refine (h : Agrees C O D) (hc : 0 < C) (b t p : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    0 < TaggedOracle.refineCount O C b t p x i ↔ 0 < TaggedOracle.refineCount D C b t p x i := by
  unfold TaggedOracle.refineCount
  simp only [sum_pos_iff]
  exact exists_congr fun z => and_congr_right fun _ => entry h hc b t p x z i

theorem transfer (h : Agrees C O D) (hc : 0 < C) (B b p : ℕ) :
    Agrees B (ConstantBridge.reduce O C B b p) (ConstantBridge.reduce D C B b p) := by
  intro x _ i
  unfold ConstantBridge.reduce
  simp only [sum_pos_iff]
  exact exists_congr fun w => and_congr_right fun _ => refine h hc b (w.val * B) p x i

end SupportOracle
