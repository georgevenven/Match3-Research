import FiveFourth

/-!
Five auxiliary heads on `Work` for the fourth pass:
a copy head carrying lane `b`/`c` labels and own group population,
an own-group marker head recovering own value multiplicity,
and three uniform heads histogramming lane `a` destinations over groups.
-/
noncomputable section
namespace CountAux
open FiveWire SparseRank SparseAlgorithm FourierLayer BlockChain MeanCells MeanOps SparseRoute SparseCheck Multiplicity
open scoped Classical
local instance : Inhabited SparseCells.Cell := ⟨⟨0, 0⟩⟩

abbrev Head := Bool ⊕ Fin 3

def supportData (M : ℕ) (s : Work) (l : Lane) : Option (Fin 3) → ℕ
  | none => s.pop s.p.info.group
  | some r => if r = 0 then (request M s.p l).b else if r = 1 then (request M s.p l).c else 0

def enc (M W : ℕ) (s : Work) : Head → FiveWire.Port W
  | .inl false => FiveWire.keep s.p.info (supportData M s)
  | .inl true =>
      ⟨s.p.info.group, s.p.info.group, true,
        data (fun _ => 0)
          ![fun t => if s.p.info.off = t then 1 else 0, fun _ => 0, fun _ => 0]
          (fun _ _ => 0)⟩
  | .inr f =>
      ⟨0, 0, true,
        data (fun _ => 0)
          (fun w g => if (request M s.p (f, w)).a = g then 1 else 0)
          (fun _ _ => 0)⟩

def labelB {W : ℕ} (y : Reply Head W) (l : Lane) : ℕ :=
  nearest (y (.inl false, aux l (some 0)))

def labelC {W : ℕ} (y : Reply Head W) (l : Lane) : ℕ :=
  nearest (y (.inl false, aux l (some 1)))

def copies {W : ℕ} (y : Reply Head W) : ℕ :=
  let c := nearest (y (.inl false, aux (0, 0) none))
  let t := (state y (.inl false)).off
  if ht : t < W then
    nearest ((c : ℝ) * y (.inl true, slot 0 ⟨t, ht⟩))
  else
    0

def pop (N : ℕ) {W : ℕ} (y : Reply Head W) (l : Lane) : ℕ :=
  let g := (state y (.inl false)).group
  if hg : g < W then
    nearest ((N : ℝ) * y (.inr l.1, slot l.2 ⟨g, hg⟩))
  else
    0

theorem correct {N L : ℕ} [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → ℕ) (hb : ∀ i, x i ≤ 2^L) (M : ℕ) (i : Fin N) :
    let y := layer mode L (enc M (limit N)) (planned x) i
    copies y = mult x (x i) ∧
      ∀ l, labelB y l = (assigned M x i l).b ∧
        labelC y l = (assigned M x i l).c ∧
        pop N y l = population (ranked x i).group (fun j => (assigned M x j l).a) := by
  intro y
  have hs : state y (.inl false) = ranked x i := by
    have h1 := state_eq mode L (enc M (limit N)) (planned x) i (.inl false)
      (fun s => s.p.info) (supportData M) (fun _ => rfl)
    change state y (.inl false) = MeanCells.retain mode L (ranked x) i at h1
    rw [h1, MeanCells.retain_eq mode hl hn x hb]
  have hG : BlockShape.groups (support x).card ≤ 2^L :=
    (Nat.sqrt_le_self _).trans ((support_le x).trans hn)
  refine ⟨?_, fun l => ⟨?_, ?_, ?_⟩⟩
  · let ask : Fin N → ℕ := fun j => (ranked x j).group
    have hask : ∀ j, ask j < BlockShape.groups (support x).card := fun j =>
      BlockIndex.in_group (BlockIndex.mem x j)
    have hconst : ∀ j, x i = x j → ask j = ask i := fun j hij => by
      simp [ask, ranked, hij]
    have hf := MeanRoute.fetch_eq mode hl hn x hb i ask hask hconst
    have ht : (ranked x i).off < limit N := FiniteSlots.off_lt x i
    have hmatch :
        copies y = (MeanRoute.fetch mode L (planned x) i ask (ranked x i).off).count := by
      unfold copies MeanRoute.fetch
      dsimp only
      rw [hs, dif_pos ht]
      simp only [y, coord, enc, FiveWire.keep, aux, slot, data, supportData,
        FiniteSlots.cut, ht, ↓reduceIte, MeanCells.cell, decide_eq_true_eq]
      rfl
    rw [hmatch, hf]
    simp only [FiniteSlots.cut, ht, ↓reduceIte]
    exact congrArg SparseCells.Cell.count (SparseCells.block_eq hl hn x i)
  · have hb' : ∀ j, MeanRoute.req M (planned x) l Triple.b j ≤ 2^L := fun j => by
      unfold MeanRoute.req
      rw [request_eq]
      exact (in_bounds M x j l).2.1.le.trans hG
    have hcopy : labelB y l = copy mode L x
        (MeanRoute.req M (planned x) l Triple.b) i := by
      unfold labelB
      simp only [y, coord, enc, FiveWire.keep, aux, data, supportData, ↓reduceIte]
      rfl
    rw [hcopy, copy_eq mode hl hn _ _ i hb' (MeanRoute.same M x l Triple.b i)]
    exact congrArg Triple.b (request_eq M x i l)
  · have hc' : ∀ j, MeanRoute.req M (planned x) l Triple.c j ≤ 2^L := fun j => by
      unfold MeanRoute.req
      rw [request_eq]
      exact (in_bounds M x j l).2.2.le.trans hG
    have hcopy : labelC y l = copy mode L x
        (MeanRoute.req M (planned x) l Triple.c) i := by
      unfold labelC
      simp only [y, coord, enc, FiveWire.keep, aux, data, supportData,
        show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      rfl
    rw [hcopy, copy_eq mode hl hn _ _ i hc' (MeanRoute.same M x l Triple.c i)]
    exact congrArg Triple.c (request_eq M x i l)
  · have hg : (ranked x i).group < limit N :=
      (BlockIndex.in_group (BlockIndex.mem x i)).trans_le (MeanCells.room x)
    have h1 : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
    have ha : ∃ _i : Fin N, (0 : ℕ) = 0 := ⟨0, rfl⟩
    have hsum := sum_eq mode hl hn 0 (fun _ => 0)
      (fun j => if (assigned M x j l).a = (ranked x i).group then 1 else 0)
      ha (by intro j; dsimp only; split <;> omega)
    rw [MeanCells.unif, collect_eq hl hn _ _ _ ha] at hsum
    have hpop : pop N y l = sumAt mode L 0 (fun _ => 0)
        (fun j => if (assigned M x j l).a = (ranked x i).group then 1 else 0) N := by
      unfold pop sumAt
      dsimp only
      rw [hs, dif_pos hg]
      simp only [y, coord, enc, slot, data, Prod.mk.eta, request_eq]
      rfl
    rw [hpop, hsum]
    simp [population, ExactGather.selected, live, eq_comm]

end CountAux
