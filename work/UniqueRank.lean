import FiveRank

/-!
Single-layer ranking on injective inputs, where every multiplicity is one.
The binary radix layer directly outputs the rank state, yielding a bijection
on positions.
-/
noncomputable section
namespace UniqueRank
open FiveWire SparseRank FourierLayer

variable {N L : ℕ}

def run (mode : Mode) (L : ℕ) (x : Fin N → ℕ) (i : Fin N) : State :=
  FiveRank.two N 2 (layer mode L (FiveRank.enc N 2 L 2) (fun j => ⟨x j,1⟩) i)

theorem correct (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (x : Fin N → ℕ)
    (hx : ∀ i, x i < 2^L) (hi : Function.Injective x) : run mode L x = ranked x := by
  have ha : 0 < 2 := by decide
  have hh : 0 < L := by omega
  have hN : N ≤ 2^L := by omega
  have hb : ∀ i, x i ≤ 2^L := fun i => (hx i).le
  have hsec : run mode L x = MeanRank.second mode L 2 L (fun j => ⟨x j,1⟩) := by
    funext i
    unfold run FiveRank.two MeanRank.second
    dsimp only
    rw [FiveRank.tok_eq]
    congr 1
    · exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun b hb =>
        FiveRank.hist_eq mode L ha le_rfl (fun j => ⟨x j,1⟩) i _ u b
          (Finset.mem_range.mp hu) ((Finset.mem_range.mp hb).trans (Nat.mod_lt _ ha))
    · exact Finset.sum_congr rfl fun b hb =>
        FiveRank.hist_eq mode L ha le_rfl (fun j => ⟨x j,1⟩) i _ (L-1) b
          (by omega) (Finset.mem_range.mp hb)
  have hc : (fun j => (⟨x j,1⟩ : Input)) = counted x := by
    funext j
    simp only [counted, Multiplicity.mult]
    have hf : Finset.univ.filter (fun k => x k = x j) = {j} := by
      ext k
      simp [hi.eq_iff]
    rw [hf, Finset.card_singleton]
  rw [hsec, hc, ← MeanRank.first_eq mode hl hN ha x hx hb]
  exact MeanRank.rows_eq mode hl hn ha hh x hx hb

def pos [NeZero N] (mode : Mode) (L : ℕ) (x : Fin N → ℕ) (i : Fin N) : Fin N :=
  Transformer.address (run mode L x i).r

theorem bijective [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N+1 ≤ 2^L) (x : Fin N → ℕ)
    (hx : ∀ i, x i < 2^L) (hi : Function.Injective x) : Function.Bijective (pos mode L x) := by
  refine Finite.injective_iff_bijective.mp fun i j hij => hi ?_
  have hrun := correct mode hl hn x hx hi
  have hcard : (Multiplicity.support x).card ≤ N := by
    simpa [Multiplicity.support] using (Finset.card_image_le (s := Finset.univ) (f := x))
  have hlt : ∀ k, BlockIndex.rank (Multiplicity.support x) (x k) < N := fun k =>
    (BlockIndex.rank_lt (BlockIndex.mem x k)).trans_le hcard
  have hval := congrArg Fin.val hij
  simp only [pos, Transformer.address, hrun, ranked, Nat.mod_eq_of_lt (hlt _)] at hval
  exact BlockIndex.inj (BlockIndex.mem x i) (BlockIndex.mem x j) hval

end UniqueRank
