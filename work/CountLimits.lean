import CountStage
import FiveLimits

/-!
All Q and K labels and all value channels on reachable rows of the counting
fourth and fifth layers fit in [0,2^L].
-/
noncomputable section
namespace CountLimits
open FiveLimits FiveAlphabet SparseCheck BlockIndex MeanOps
variable {N M L : ℕ} [NeZero N]

theorem fourth (hn : N ≤ 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L)
    (M W : ℕ) (i : Fin N) (h : CountFourth.Head) :
    FiveAlphabet.small L (CountFourth.enc M W (MeanCells.planned x i) h) := by
  have hg := group_bound hn x
  rcases h with h | (b | f)
  · exact FiveLimits.fourth hn x hx M W i h
  · cases b with
    | false =>
      refine keep hn x hx i (CountAux.supportData M (MeanCells.planned x i)) ?_
      intro l u
      cases u with
      | none =>
        simp only [CountAux.supportData, MeanCells.planned, FiniteSlots.cut]
        split
        · exact (population_le _ _).trans hn
        · exact Nat.zero_le _
      | some r =>
        rw [CountAux.supportData, MeanCells.request_eq]
        have hi := in_bounds M x i l
        split_ifs
        · exact hi.2.1.le.trans hg
        · exact hi.2.2.le.trans hg
        · exact Nat.zero_le _
    | true =>
      refine ⟨(in_group (BlockIndex.mem x i)).le.trans hg,
        (in_group (BlockIndex.mem x i)).le.trans hg,
        data_le _ _ _ (fun _ => Nat.zero_le _) ?_ (fun _ _ => Nat.zero_le _)⟩
      intro r t
      fin_cases r
      · change (if (MeanCells.planned x i).p.info.off = t then 1 else 0) ≤ 2^L
        split
        · exact Nat.one_le_two_pow
        · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  · dsimp only [CountFourth.enc, CountAux.enc, Sum.elim_inr]
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    dsimp only
    apply data_le
    · exact fun _ => Nat.zero_le _
    · intro w g
      split
      · exact Nat.one_le_two_pow
      · exact Nat.zero_le _
    · exact fun _ _ => Nat.zero_le _

theorem last (hl : 2 ≤ L) (hn : N ≤ 2^L) (hb : M ≤ 2^L)
    (hc : N^2 * JobTotal.scale N ≤ 2^L) (d : Bool) (x : Fin N → ℕ)
    (hx : ∀ j, x j < M) (W : ℕ) (i : Fin N) (h : CountLast.Head) :
    FiveAlphabet.small L (CountLast.enc W (CountFourth.packet d M L x i) h) := by
  have hx' (j) : x j ≤ 2^L := ((hx j).trans_le hb).le
  have hg := group_bound hn x
  cases h with
  | none =>
    exact keep hn x hx' i (fun l _ => (CountFourth.packet d M L x i).pop l)
      (fun _ _ => (population_le _ _).trans hn)
  | some l =>
    have hgroup : (SparseRank.ranked x i).group ≤ 2^L :=
      (in_group (BlockIndex.mem x i)).le.trans hg
    have hlabel : (assigned M x i l).a ≤ 2^L :=
      (in_bounds M x i l).1.le.trans hg
    refine ⟨?_, hlabel, data_le _ _ _ (fun _ => Nat.zero_le _) ?_ (fun _ _ => Nat.zero_le _)⟩
    · dsimp only [CountLast.enc, CountFourth.packet]
      split
      · exact hgroup
      · exact hlabel
    · intro r t
      fin_cases r
      · exact CountStage.payload hl hn hc d x hx i l t
      · exact Nat.zero_le _
      · exact Nat.zero_le _

end CountLimits
