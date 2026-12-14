import AnchorMatrix

/-! The third layer broadcasts the value at address zero. A second
head retains the integer state. Every tag is computed from the input. -/
noncomputable section
namespace RankCenter
open Finset FourierLayer RankInit Multiplicity MeanOps
variable {N L M : ℕ}

structure Row where
  info : Entry
  base : ℕ

def pack (s : Row) : Fin 5 → ℕ :=
  ![s.info.value,s.info.copies,s.info.address,s.info.size,s.base]

def unpack (v : Fin 5 → ℕ) : Row := ⟨⟨v 0,v 1,v 2,v 3⟩,v 4⟩

theorem inverse (s : Row) : unpack (pack s) = s := rfl

def center (x : Fin N → ℕ) := BlockIndex.atRank (support x) 0
def row (x : Fin N → ℕ) (i : Fin N) : Row := ⟨entry x (x i),center x⟩

def run (mode : Mode) (L : ℕ) (s : Fin N → Entry) (i : Fin N) : Row :=
  let v := matrix mode L (fun j (b : Bool) => if b then 0 else (s j).address)
    (fun j _ => (s j).address) (fun _ _ => true) (fun j _ => pack ⟨s j,0⟩) i
  unpack fun k => if k = 4 then nearest (v (true,0)) else nearest (v (false,k))

theorem same (x : Fin N → ℕ) (i j : Fin N)
    (he : (row x i).info.address = (row x j).info.address) : row x j = row x i := by
  have hv := BlockIndex.inj (BlockIndex.mem x i) (BlockIndex.mem x j) he
  simp only [row,hv]

theorem copies_le (x : Fin N → ℕ) (a : ℕ) : mult x a ≤ N :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem bounded (x : Fin N → ℕ) (hn : N ≤ 2^L) (hx : ∀ i, x i ≤ 2^L)
    (i : Fin N) (c : ℕ) (hc : c ≤ 2^L) (k : Fin 5) : pack ⟨entry x (x i),c⟩ k ≤ 2^L := by
  have hr := (BlockIndex.rank_lt (BlockIndex.mem x i)).le.trans ((size_le x).trans hn)
  have hd := (size_le x).trans hn
  have ht := (copies_le x (x i)).trans hn
  fin_cases k
  · exact hx i
  · exact ht
  · exact hr
  · exact hd
  · exact hc

variable [NeZero N]

theorem member (x : Fin N → ℕ) : center x ∈ support x ∧ BlockIndex.rank (support x) (center x) = 0 :=
  BlockIndex.point (BlockIndex.pos (BlockIndex.mem x 0))

theorem base_le (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) : center x ≤ 2^L := by
  obtain ⟨j,_,hj⟩ := mem_image.mp (member x).1
  exact hj ▸ hx j

theorem correct (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ)
    (hx : ∀ i, x i ≤ 2^L) : run mode L (fun i => entry x (x i)) = row x := by
  let s := fun j => entry x (x j)
  let r := fun j => (s j).address
  let w := fun j k => pack ⟨s j,0⟩ k
  let v := matrix mode L (fun j (b : Bool) => if b then 0 else r j)
    (fun j _ => r j) (fun _ _ => true) (fun j _ => w j)
  have hcopy (i j : Fin N) (b : Bool) (k : Fin 5) (he : (if b then 0 else r i) = r j) :
      nearest (v i (b,k)) = w j k := by
    unfold v
    rw [realize]
    rw [he]
    refine copy_eq mode hl hn r (fun t => w t k) j
      (fun t => bounded x hn hx t 0 (Nat.zero_le _) k) (fun t h => ?_)
    have ht := BlockIndex.inj (BlockIndex.mem x j) (BlockIndex.mem x t) h
    simp only [w,s,ht]
  obtain ⟨j,_,hj⟩ := mem_image.mp (member x).1
  have hr : r j = 0 := by
    change BlockIndex.rank (support x) (x j) = 0
    rw [hj,(member x).2]
  funext i
  refine Eq.trans ?_ (inverse (row x i))
  unfold run
  dsimp only
  apply congrArg unpack
  funext k
  change (if k = 4 then nearest (v i (true,0)) else nearest (v i (false,k))) = pack (row x i) k
  by_cases h : k = 4
  · rw [if_pos h,h,hcopy i j true 0 hr.symm]; exact hj
  · rw [if_neg h,hcopy i i false k rfl]
    fin_cases k <;> first | rfl | exact (h rfl).elim

def ref (s : Row) : ℝ :=
  if s.info.value = s.base then 1 / (s.info.copies:ℝ) else 0

theorem reference (x : Fin N → ℕ) (b : Fin N → ZMod M)
    (hb : ∀ i, x i = center x → b i = 0) : AnchorBank.Reference b (ref ∘ row x) := by
  constructor
  · change (∑ i, if x i = center x then 1 / (mult x (x i):ℝ) else 0) = 1
    rw [Multiplicity.filter x (fun u => u = center x)]
    have he : (support x).filter (fun u => u = center x) = {center x} := by
      ext u
      simp [and_iff_right_of_imp (show u = center x → u ∈ support x by
        rintro rfl; exact (member x).1)]
    simp [he]
  · intro j
    simp only [Function.comp_apply,ref,row,entry]
    split
    · have hm : (1:ℝ) ≤ mult x (x j) := by
        exact_mod_cast Multiplicity.positive x _ (BlockIndex.mem x j)
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (mult x (x j):ℝ))]
      exact div_le_self (by norm_num) hm
    · norm_num
  · intro j hj
    by_cases hc : x j = center x
    · exact hb j hc
    · exact (hj (if_neg hc)).elim

end RankCenter
