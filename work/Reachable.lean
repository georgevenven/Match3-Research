import Transformer

/-!
Each of the two layers is evaluated on bounded ports. The second layer
gets its token and its position by reading a column of the first one.
-/
noncomputable section
namespace Reachable
open MatrixHeads WireCount Finset Grid Balanced Transformer

variable {N M L C : ℕ}

structure Valid (L : ℕ) (x : Fin N → Port N M C) : Prop where
  pos : ∀ i, (x i).pos = i
  tok : ∀ i, (x i).tok ≤ 2^L
  val : ∀ i c, ‖(x i).val c‖ ≤ 4*((2:ℝ)^L)^2

theorem first [NeZero M] (hm : M ≤ 2^L) (C : ℕ) (x : Fin N → ZMod M) :
    Valid L (fun i => Transformer.first C i (x i)) := by
  refine ⟨fun _ => rfl, fun i => (ZMod.val_lt (x i)).le.trans hm, ?_⟩
  intro i c
  have h : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  change ‖(1:ℂ)‖ ≤ _
  rw [norm_one]
  nlinarith

theorem mid_tok [NeZero N] (g : Groups N) (hL : 2 ≤ L) (C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) : (mid g L C x i).tok = (x i).val := by
  change ⌊run g L (fun j => Transformer.first C j (x j)) i (none,1)⌋₊ = _
  rw [copy_tok _ _ (fun _ => rfl), Network.keep_eq hL]
  rfl

theorem mid_val [NeZero N] (g : Groups N) (hL : 2 ≤ L) (x : Fin N → ZMod M)
    (i : Fin N) (c : Fin C) :
    (mid g L C x i).val c =
      if Packed.indexOf i c < M then
        FixedMatch.square g ((2:ℝ)^L) L x (Packed.indexOf i c : ZMod M)
      else 0 := by
  have hp : ∀ j, (Transformer.first C j (x j)).pos = j := fun _ => rfl
  simp only [mid, Transformer.second, copy_pos g _ hp, Network.keep_eq hL,
    decodeBank_run g L _ hp, Network.bank_eq g (FullHead.grid_one L)]
  rfl

theorem second [NeZero N] [NeZero M] (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (C : ℕ) (x : Fin N → ZMod M) :
    Valid L (mid g L C x) := by
  refine ⟨mid_pos g hL C x, ?_, ?_⟩
  · intro i
    rw [mid_tok g hL]
    exact (ZMod.val_lt (x i)).le.trans hm
  · intro i c
    rw [mid_val g hL]
    split
    · exact FixedMatch.square_size g hL rfl hn hm x _
    · rw [norm_zero]; positivity

end Reachable
