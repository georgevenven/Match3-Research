import BoundaryTransformer

/-!
A reusable one-layer transform with independently chosen query and
source addresses, and bounded complex values (pairs of real coordinates).
Both arithmetic conventions share the same Q, K and V projections.
-/
noncomputable section
namespace FourierLayer
open Finset MatrixHeads Balanced WireCount Transformer Grid

inductive Mode where
  | fixed
  | boundary

variable {N M L C : ℕ}

def attend (mode : Mode) (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) (i : Fin N) :
    Out C L → ℝ :=
  match mode with
  | .fixed => run g L x i
  | .boundary => BoundaryLayer.attend g L x i

def bank (mode : Mode) (g : Groups N) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  match mode with
  | .fixed => FixedRow.run g ((2:ℝ)^L) L a b v
  | .boundary => BoundaryBank.bank g ((2:ℝ)^L) L a b v

theorem decode (mode : Mode) (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) :
    decodeBank g (attend mode g L x i) c =
    bank mode g L ((x i).query c) (fun j => (x j).source c) (fun j => (x j).val c) := by
  cases mode with
  | fixed =>
    simp only [attend, bank, decodeBank_run g L x hp, Network.bank_eq g (FullHead.grid_one L)]
  | boundary => exact BoundaryLayer.read_bank g L x hp i c

theorem copy (mode : Mode) (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) (i : Fin N) :
    ⌊attend mode g L x i (none,0)⌋₊ = i.val ∧
    ⌊attend mode g L x i (none,1)⌋₊ = (x i).tok := by
  cases mode with
  | fixed =>
    rw [attend, copy_pos g x hx.pos, copy_tok g x hx.pos, Network.keep_eq hL, Network.keep_eq hL]
    exact ⟨rfl,rfl⟩
  | boundary =>
    exact ⟨BoundaryLayer.copy_position g x hx.pos i hL hn,
      BoundaryLayer.copy_token g x hx.pos i hL hn hx.tok⟩

theorem error [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2) :
    ‖bank mode g L a b v - Transforms.transform L a b v‖ ≤ 2/((2:ℝ)^L)^24 := by
  cases mode with
  | fixed => exact FixedRow.error g hL rfl hn hm a b v hv
  | boundary => exact BoundaryBank.error g hL rfl hn hm a b v hv

/-- Weighted character sum, with all arithmetic and kernel errors included. -/
theorem accurate [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ)
    (V : ℝ) (hV : V ≤ 4*((2:ℝ)^L)^2) (hv : ∀ j, ‖v j‖ ≤ V) :
    ‖bank mode g L a b v - Transforms.exact a b v‖ ≤
      2/((2:ℝ)^L)^24 + N * (1/((2:ℝ)^L)^10 * V) := by
  have ht := Transforms.transform_error (by omega : 0 < L) hm a b v V hv
  rw [Fintype.card_fin] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Transforms.transform L a b v) _).trans
    (add_le_add (error mode g hL hn hm a b v (fun j => (hv j).trans hV)) ht)

/-- Actual one-layer matrix computation. Each slot may carry different
addresses and different values. Inputs need not be equally spaced. -/
theorem matrix [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → Port N M C)
    (hp : ∀ j, (x j).pos = j) (i : Fin N) (c : Fin C)
    (V : ℝ) (hV : V ≤ 4*((2:ℝ)^L)^2) (hv : ∀ j, ‖(x j).val c‖ ≤ V) :
    ‖decodeBank g (attend mode g L x i) c -
      ∑ j, ZMod.stdAddChar ((x i).query c * (x j).source c) * (x j).val c‖ ≤
    2/((2:ℝ)^L)^24 + N * (1/((2:ℝ)^L)^10 * V) := by
  rw [decode mode g L x hp i c]
  exact accurate mode g hL hn hm _ _ _ V hV hv

theorem unit [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ‖bank mode g L a b v - Transforms.exact a b v‖ ≤ 1/((2:ℝ)^L)^8 := by
  have hr := HeadError.four_le_two_pow hL
  have he := accurate mode g hL hn hm a b v 1 (by nlinarith) hv
  rw [mul_one] at he
  exact he.trans (Margins.first hr (by exact_mod_cast hn))

end FourierLayer
