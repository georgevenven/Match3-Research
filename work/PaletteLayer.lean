import MeanOps
import PaletteMoments

/-!
A single two-head matrix layer simultaneously retains each row's input token
and broadcasts the modulo-`p` power-sum moments of a hashed sequence `h`.
-/
noncomputable section
namespace PaletteLayer
open FourierLayer MeanOps

variable {N K p L : ℕ}

abbrev Col (K : ℕ) := Option (Fin (2 * K))
abbrev Reply (K : ℕ) := Bool × Col K → ℝ

def run (mode : Mode) (L p K : ℕ) (x h : Fin N → ℕ) : Fin N → Reply K :=
  MeanOps.matrix (H := Bool) (O := Col K) mode L
    (fun i b => match b with | false => 0 | true => x i)
    (fun i b => match b with | false => 0 | true => x i)
    (fun _ _ => true)
    (fun j b o => match b, o with
      | false, some t => ((h j : ZMod p) ^ t.val).val
      | true, none => x j
      | _, _ => 0)

def token (y : Reply K) : ℕ :=
  nearest (y (true, none))

def sums (N p : ℕ) (y : Reply K) (t : Fin (2 * K)) : ZMod p :=
  (nearest ((N : ℝ) * y (false, some t)) : ZMod p)

theorem correct [NeZero p] (mode : Mode) (hL : 2 ≤ L) (hn : N ≤ 2 ^ L) (hp : p ≤ 2 ^ L)
    (K : ℕ) (x h : Fin N → ℕ) (hx : ∀ j, x j ≤ 2 ^ L) (i : Fin N) :
    token (run mode L p K x h i) = x i ∧
      sums N p (run mode L p K x h i) = PaletteMoments.samples p K h := by
  constructor
  · unfold token run
    rw [MeanOps.realize]
    exact MeanOps.copy_eq mode hL hn x x i hx (fun _ heq => heq.symm)
  · funext t
    unfold sums run PaletteMoments.samples
    rw [MeanOps.realize]
    dsimp only
    let v : Fin N → ℕ := fun j => ((h j : ZMod p) ^ t.val).val
    have hv : ∀ j, v j ≤ 2 ^ L := fun j =>
      le_of_lt (lt_of_lt_of_le (ZMod.val_lt _) hp)
    have hsel : ExactGather.selected 0 (fun _ : Fin N => 0) (fun _ : Fin N => true) =
        Finset.univ := by
      ext j
      simp [ExactGather.selected]
    have ha : ExactGather.valid 0 (fun _ : Fin N => 0) (fun _ : Fin N => true) :=
      ⟨i, by simp [hsel]⟩
    have hsc := MeanOps.scaled mode hL hn 0 (fun _ => 0) (fun _ => true) ha v hv
    dsimp only at hsc
    rw [hsel, Finset.card_univ, Fintype.card_fin] at hsc
    have hnear : nearest ((N : ℝ) * read mode L 0 (fun _ => 0) (fun _ => true) v) =
        ∑ j : Fin N, v j :=
      MeanOps.recover (hsc.trans (by norm_num))
    rw [hnear, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ZMod.natCast_zmod_val ((h j : ZMod p) ^ t.val)

end PaletteLayer
