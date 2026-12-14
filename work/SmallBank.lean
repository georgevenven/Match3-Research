import TrimWire

/-!
Only the number of different values limits the block indices.
The third and fourth outputs can be reduced to B+3 slots whenever
there are at most B^2 different input values. The final decoder reads
one slot at the receiving row's offset.
-/
noncomputable section
namespace SmallBank
open Finset BlockIndex BlockShape Multiplicity FiveWire SparseRank SparseAlgorithm
open SparseRoute SparseCheck SparseCells MeanCells FourierLayer TrimWire
variable {N B M L : ℕ} [NeZero N]

theorem sizes (x : Fin N → ℕ) (hs : #(support x) ≤ B^2) :
    groups #(support x) ≤ B ∧ width #(support x) ≤ B+2 := by
  have hd := BlockIndex.pos (BlockIndex.mem x 0)
  obtain ⟨_,hg,_,_,hw,_⟩ := bounds hd
  have : groups #(support x) ≤ B := by nlinarith
  exact ⟨this,by omega⟩

theorem top_eq {D t : ℕ} (hd : 0 < D) (ht : groups D ≤ t) : top D t = D-1 := by
  have he := (bounds hd).2.2.2.2.2.2
  unfold top
  rw [min_eq_left (he.trans (Nat.mul_le_mul_right _ (ht.trans (Nat.le_succ _))))]

theorem third (x : Fin N → ℕ) (hs : #(support x) ≤ B^2) (j : Fin N) (h : Bool) :
    Flat (B+2) (FiveThird.enc (limit N) (ranked x j) h) := by
  intro r t u ht hu
  have hd := BlockIndex.pos (BlockIndex.mem x j)
  have hg := (sizes x hs).1
  have hgroup : (ranked x j).group < B+2 :=
    (in_group (BlockIndex.mem x j)).trans_le (by omega)
  have ht' : t.val ≠ (ranked x j).group := by omega
  have hu' : u.val ≠ (ranked x j).group := by omega
  have he : top (ranked x j).D t = top (ranked x j).D u :=
    (top_eq hd (by omega : groups #(support x) ≤ t)).trans (top_eq hd (by omega)).symm
  cases h
  · rfl
  · fin_cases r <;> simp [FiveThird.enc, data, slot,he,ht',hu']

theorem fourth (M : ℕ) (x : Fin N → ℕ) (hs : #(support x) ≤ B^2) (j : Fin N)
    (h : CountFourth.Head) :
    Flat (B+2) (CountFourth.enc M (limit N) (planned x j) h) := by
  intro r t u ht hu
  have hg := (sizes x hs).1
  have ho : (planned x j).p.info.off < B+2 :=
    (in_slot (BlockIndex.mem x j)).trans_le (sizes x hs).2
  have ht' : (planned x j).p.info.off ≠ t := by omega
  have hu' : (planned x j).p.info.off ≠ u := by omega
  rcases h with (_|a)|(_|f)
  · rfl
  · rcases a with ⟨l,k⟩
    simp [CountFourth.enc,FiveFourth.enc,slot,data,ht',hu']
  · rename_i c
    cases c
    · rfl
    · fin_cases r <;> simp [CountFourth.enc, CountAux.enc,slot,data,ht',hu']
  · have he := (in_bounds M x j (f,r)).1
    have hl : (request M (planned x j).p (f,r)).a < B+2 := by
      rw [request_eq]
      exact he.trans_le (by omega)
    have ht'' : (request M (planned x j).p (f,r)).a ≠ t := by omega
    have hu'' : (request M (planned x j).p (f,r)).a ≠ u := by omega
    simp [CountFourth.enc,CountAux.enc,slot,data,ht'',hu'']

theorem final (mode : Mode) (L : ℕ) (x : Fin N → ℕ) (hs : #(support x) ≤ B^2)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hb : ∀ i, x i ≤ 2^L)
    (w : Fin N → CountLast.Packet) (hw : ∀ i, (w i).info = ranked x i) (i : Fin N) :
    CountLast.decode (output (B+3) mode L (CountLast.enc (limit N)) w i) =
      CountLast.run mode L w i := by
  let E := CountLast.enc (limit N)
  have hkeep : state (layer mode L E w i) none = ranked x i := by
    rw [state_eq mode L E w i none CountLast.Packet.info (fun z l _ => z.pop l) (fun _ => rfl),
      show (fun j => (w j).info) = ranked x from funext hw,retain_eq mode hl hn x hb]
  have he : state (output (B+3) mode L E w i) none = state (layer mode L E w i) none := by
    unfold state
    simp only [coord_eq]
    rfl
  change CountLast.decode _ = CountLast.decode (layer mode L E w i)
  unfold CountLast.decode
  dsimp only
  rw [he,hkeep,dif_pos (FiniteSlots.off_lt x i),dif_pos (FiniteSlots.off_lt x i)]
  apply sum_congr rfl
  intro l _
  have ht : (ranked x i).off < B+3 :=
    (in_slot (BlockIndex.mem x i)).trans_le ((sizes x hs).2.trans (Nat.le_succ _))
  have h1 : output (B+3) mode L E w i (none,aux l none) = layer mode L E w i (none,aux l none) := by
    rw [coord_eq]; rfl
  rw [h1,TrimWire.small mode L E w i _ _ _ ht]

end SmallBank
