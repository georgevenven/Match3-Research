import FiveMatrix
import FiveAlphabet

/-!
All Q and K labels and all value channels on reachable rows fit in
[0,2^L]. This also covers the auxiliary return labels and populations.
-/
noncomputable section
namespace FiveLimits
open FiveWire FiveAlphabet SparseRank SparseAlgorithm SparseCheck SparseRoute
open Finset BlockIndex BlockChain BlockShape Multiplicity
variable {N W L : ℕ}

theorem data_le (s : Fin 3 → ℕ) (f : Fin 3 → ℕ → ℕ)
    (g : Lane → Option (Fin 3) → ℕ)
    (hs : ∀ r, s r ≤ 2^L) (hf : ∀ r t, f r t ≤ 2^L) (hg : ∀ l u, g l u ≤ 2^L)
    (o : Col W) : data s f g o ≤ 2^L := by
  rcases o with r|⟨r,t⟩|⟨l,u⟩
  · exact hs r
  · exact hf r t
  · exact hg l u

theorem radix (hn : N+1 ≤ 2^L) (A H W : ℕ) (s : Input) (hx : s.tok ≤ 2^L)
    (h : FiveRank.Head H) : small L (FiveRank.enc N A H W s h) := by
  cases h with
  | none =>
    refine ⟨hx,hx,data_le _ _ _ (fun _ => hx) (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)⟩
  | some u =>
    have hp : RadixOrder.pref A s.tok (u.val+1) ≤ 2^L := (Nat.div_le_self _ _).trans hx
    refine ⟨hp,hp,?_⟩
    simp only [FiveRank.enc]
    apply data_le
    · exact fun _ => Nat.zero_le _
    case hg => exact fun _ _ => Nat.zero_le _
    intro r t
    have hz := Nat.div_le_self (N+1) s.copies
    split_ifs <;> omega

theorem keep (hn : N ≤ 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L)
    (i : Fin N) (g : Lane → Option (Fin 3) → ℕ) (hg : ∀ l u, g l u ≤ 2^L) :
    small L (FiveWire.keep (W:=W) (ranked x i) g) := by
  refine ⟨hx i,hx i,data_le _ _ _ ?_ (fun _ _ => Nat.zero_le _) hg⟩
  intro r
  have hd := (MeanCells.support_le x).trans hn
  have hr := (rank_lt (BlockIndex.mem x i)).le.trans hd
  fin_cases r
  · exact hx i
  · exact hr
  · exact hd

theorem third (hn : N ≤ 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L)
    (W : ℕ) (i : Fin N) (h : Bool) :
    small L (FiveThird.enc W (ranked x i) h) := by
  cases h
  · exact keep hn x hx i _ (fun _ _ => Nat.zero_le _)
  refine ⟨Nat.zero_le _,Nat.zero_le _,data_le _ _ _ (fun _ => Nat.zero_le _) ?_
    (fun _ _ => Nat.zero_le _)⟩
  intro r t
  have hu := hx i
  have ht : 1 ≤ 2^L := Nat.one_le_two_pow
  fin_cases r <;> simp [ranked] <;> split <;> omega

theorem group_bound (hn : N ≤ 2^L) (x : Fin N → ℕ) : groups #(support x) ≤ 2^L :=
  (Nat.sqrt_le_self _).trans ((MeanCells.support_le x).trans hn)

theorem fourth [NeZero N] (hn : N ≤ 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L)
    (M W : ℕ) (i : Fin N) (h : FiveFourth.Head) :
    small L (FiveFourth.enc M W (MeanCells.planned x i) h) := by
  have hg := group_bound hn x
  have hi (l : Lane) := in_bounds M x i l
  cases h with
  | none =>
    refine keep hn x hx i (FiveFourth.supportData M (MeanCells.planned x i)) ?_
    intro l u
    cases u with
    | none =>
      rw [FiveFourth.supportData,MeanCells.request_eq]
      exact (hi l).1.le.trans hg
    | some r =>
      rw [FiveFourth.supportData]
      have hp (g) : (MeanCells.planned x i).pop g ≤ 2^L := by
        simp only [MeanCells.planned,FiniteSlots.cut]
        split
        · exact (MeanOps.population_le _ _).trans hn
        · exact Nat.zero_le _
      exact hp _
  | some v =>
    obtain ⟨l,r⟩ := v
    rw [FiveFourth.enc,MeanCells.request_eq]
    refine ⟨?_,(in_group (BlockIndex.mem x i)).le.trans hg,?_⟩
    · fin_cases r
      · exact (hi l).1.le.trans hg
      · exact (hi l).2.1.le.trans hg
      · exact (hi l).2.2.le.trans hg
    · dsimp only
      apply data_le
      · exact fun _ => Nat.zero_le _
      case hg => exact fun _ _ => Nat.zero_le _
      intro a t
      have hu : (MeanCells.planned x i).p.info.tok ≤ 2^L := hx i
      have ht : 1 ≤ 2^L := Nat.one_le_two_pow
      split_ifs <;> omega

theorem last (hn : N ≤ 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L)
    (d : Bool) (M W : ℕ) (i : Fin N) (h : FiveLast.Head) :
    small L (FiveLast.enc W (MeanRoute.trim (flags d M L x) i) h) := by
  have hg := group_bound hn x
  cases h with
  | none => exact keep hn x hx i (fun _ _ => 0) (fun _ _ => Nat.zero_le _)
  | some v =>
    obtain ⟨l,b⟩ := v
    refine ⟨(in_group (BlockIndex.mem x i)).le.trans hg,(in_bounds M x i l).1.le.trans hg,
      data_le _ _ _ (fun _ => Nat.zero_le _) ?_ (fun _ _ => Nat.zero_le _)⟩
    intro r t
    have hu : (MeanRoute.trim (flags d M L x) i).flag l t ≤ 2^L := by
      simp only [MeanRoute.trim,flags,FiniteSlots.cut]
      split_ifs <;> first | exact Nat.zero_le _ | exact Nat.one_le_two_pow
    fin_cases r
    · dsimp only [Matrix.cons_val_zero]
      split
      · exact hu
      · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _

end FiveLimits
