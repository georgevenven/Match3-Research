import FiveWire

/-!
The final counting layer delivers per-lane slot sums on the finite wire format.
The copy head preserves the row state and the per-lane group populations, while
each lane head queries its own group when populated and falls back to its own
label when empty so every head stays live.
-/
noncomputable section
namespace CountLast
open FiveWire SparseRank SparseAlgorithm FourierLayer MeanOps BlockChain

structure Packet where
  info : State
  label : Lane → ℕ
  pop : Lane → ℕ
  send : Lane → ℕ → ℕ

abbrev Head := Option Lane

def enc (W : ℕ) (z : Packet) : Head → FiveWire.Port W
  | none => FiveWire.keep z.info (fun l _ => z.pop l)
  | some l =>
      ⟨if 0 < z.pop l then z.info.group else z.label l, z.label l, true,
        data (fun _ => 0) ![z.send l, fun _ => 0, fun _ => 0] (fun _ _ => 0)⟩

def decode {W : ℕ} (y : Reply Head W) : ℕ :=
  let t := (state y none).off
  if ht : t < W then
    ∑ l : Lane,
      let c := nearest (y (none, aux l none))
      if 0 < c then nearest ((c : ℝ) * y (some l, slot 0 ⟨t, ht⟩)) else 0
  else
    0

def run {N : ℕ} (mode : Mode) (L : ℕ) (w : Fin N → Packet) (i : Fin N) : ℕ :=
  decode (layer mode L (enc (limit N)) w i)

theorem run_eq {N L : ℕ} [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hb : ∀ i, x i ≤ 2^L) (w : Fin N → Packet)
    (hs : ∀ j, (w j).info = ranked x j)
    (hp : ∀ j l, (w j).pop l = population (ranked x j).group (fun u => (w u).label l))
    (hv : ∀ j l t, t < limit N → (w j).send l t ≤ 2^L) (i : Fin N) :
    run mode L w i =
      ∑ l, ∑ j, if (ranked x i).group = (w j).label l then (w j).send l (ranked x i).off else 0 := by
  have hst : state (layer mode L (enc (limit N)) w i) none = ranked x i := by
    rw [state_eq mode L (enc (limit N)) w i none Packet.info (fun z l _ => z.pop l) (fun _ => rfl)]
    have hfun : (fun j => (w j).info) = ranked x := funext hs
    rw [hfun, MeanCells.retain_eq mode hl hn x hb]
  have ht : (state (layer mode L (enc (limit N)) w i) none).off < limit N := by
    rw [hst]
    exact FiniteSlots.off_lt x i
  have ht' : (ranked x i).off < limit N := FiniteSlots.off_lt x i
  have hpop : ∀ l, nearest (layer mode L (enc (limit N)) w i (none, aux l none)) = (w i).pop l := by
    intro l
    rw [coord]
    change copy mode L (fun j => (w j).info.tok) (fun j => (w j).pop l) i = (w i).pop l
    refine copy_eq mode hl hn _ _ i (fun j => ?_) (fun j htok => ?_)
    · rw [hp]
      exact (population_le _ _).trans hn
    · have hxeq : x i = x j := by
        simpa [hs, ranked] using htok
      have hreq : ranked x j = ranked x i := by
        simp [ranked, hxeq]
      rw [hp j l, hp i l, hreq]
  unfold run decode
  dsimp only
  rw [dif_pos ht]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [hpop l]
  by_cases hc : 0 < (w i).pop l
  · rw [if_pos hc]
    have hc' : 0 < population (ranked x i).group (fun u => (w u).label l) := by
      rwa [← hp i l]
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hc'
    have ha : ∃ u, (w u).label l = (ranked x i).group :=
      ⟨j₀, (by simpa [ExactGather.selected, SparseRank.live] using hj₀ :
        (ranked x i).group = (w j₀).label l).symm⟩
    have hslot : (⟨(state (layer mode L (enc (limit N)) w i) none).off, ht⟩ : Fin (limit N)) =
        ⟨(ranked x i).off, ht'⟩ :=
      Fin.ext (congrArg State.off hst)
    rw [hslot, coord]
    simp only [enc, hc, ↓reduceIte, hs i, data, slot, Matrix.cons_val_zero]
    rw [hp i l]
    exact (sum_eq mode hl hn _ _ _ ha (fun j => hv j l _ ht')).trans
      (collect_eq hl hn _ _ _ ha)
  · rw [if_neg hc]
    symm
    refine Finset.sum_eq_zero fun j _ => if_neg fun hEq => hc ?_
    rw [hp i l]
    exact Finset.card_pos.mpr ⟨j, by simp [ExactGather.selected, SparseRank.live, hEq]⟩

theorem live {N : ℕ} (w : Fin N → Packet)
    (hp : ∀ j l, (w j).pop l = population (w j).info.group (fun u => (w u).label l))
    (i : Fin N) (h : Head) :
    ∃ j, (enc (limit N) (w j) h).key = (enc (limit N) (w i) h).query := by
  cases h with
  | none =>
    exact ⟨i, rfl⟩
  | some l =>
    dsimp only [enc]
    split_ifs with hc
    · rw [hp i l] at hc
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hc
      exact ⟨j, (by simpa [ExactGather.selected, SparseRank.live] using hj : (w i).info.group = (w j).label l).symm⟩
    · exact ⟨i, rfl⟩

end CountLast
