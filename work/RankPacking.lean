import RankCenter
import Packing

/-! Frequencies whose labels differ by the number of occupied ranks
can be evaluated through value channels sharing all attention scores.
The inverse pass divides by the number of physical copies of the rank. -/
noncomputable section
namespace RankPacking
open Finset Multiplicity BlockIndex RankCenter
variable {N B M : ℕ}

theorem cancel (x : Fin N → ℕ) (f : ℕ → ℂ) :
    (∑ j, f (rank (support x) (x j)) / (mult x (x j):ℂ)) =
      ∑ r : Fin #(support x), f r.val := by
  have hmaps : ∀ j ∈ (univ : Finset (Fin N)), x j ∈ support x := fun j _ => BlockIndex.mem x j
  rw [← sum_fiberwise_of_maps_to hmaps,Fin.sum_univ_eq_sum_range f,← all_ranks]
  rw [sum_image (show Set.InjOn (rank (support x)) ↑(support x) from
    fun _ ha _ hb he => inj ha hb he)]
  refine sum_congr rfl fun a ha => ?_
  have he : (∑ j ∈ univ.filter (fun j => x j = a),
      f (rank (support x) (x j)) / (mult x (x j):ℂ)) =
      ∑ _j ∈ univ.filter (fun j => x j = a), f (rank (support x) a) / (mult x a:ℂ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (positive x _ ha).ne')

def offset (c : Fin B) (s : Row) := c.val * s.info.size
def freq (c : Fin B) (s : Row) := s.info.address + offset c s

def alloc (G : ZMod M → ℂ) (c : Fin B) (s : Row) :=
  (if freq c s < M then G (freq c s : ZMod M) else 0) / (s.info.copies:ℂ)

theorem pack [NeZero M] (x : Fin N → ℕ) (hm : M ≤ B * #(support x)) (G : ZMod M → ℂ) :
    (∑ c : Fin B, ∑ j, alloc G c (row x j)) = ∑ r, G r := by
  rw [Packing.sum_zmod_packed hm G, sum_comm (s:=univ) (t:=univ)
    (f:=fun r : Fin #(support x) => fun c : Fin B =>
      if r.val + c.val * #(support x) < M then G ((r.val+c.val * #(support x):ℕ) : ZMod M) else 0)]
  apply sum_congr rfl
  intro c _
  exact cancel x (fun r =>
    if r + c.val * #(support x) < M then G ((r+c.val * #(support x):ℕ):ZMod M) else 0)

variable [NeZero M]

def wave (u : ZMod M) (r : ℕ) := ZMod.stdAddChar (u * (r : ZMod M))

theorem split (u : ZMod M) (a b : ℕ) :
    wave u (a+b) = wave u a * wave u b := by
  simp only [wave,Nat.cast_add,mul_add,AddChar.map_add_eq_mul]

theorem unit (u : ZMod M) (a : ℕ) : ‖wave u a‖ = 1 := Match3.character_norm _

theorem read (x : Fin N → ℕ) (hm : M ≤ B * #(support x)) (G : ZMod M → ℂ) (u : ZMod M) :
    (∑ c : Fin B, wave u (c.val * #(support x)) *
      Transforms.exact u (fun j => ((row x j).info.address : ZMod M))
        (fun j => alloc G c (row x j))) / (M:ℂ) = Match3.readout G u := by
  unfold Match3.readout
  rw [← pack x hm (fun r => ZMod.stdAddChar (u*r)*G r)]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [Transforms.exact,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let s := row x j
  change wave u (offset c s) * (wave u s.info.address * alloc G c s) =
    (if freq c s < M then wave u (freq c s) * G (freq c s) else 0) / (s.info.copies:ℂ)
  rw [alloc]
  split
  · rw [freq,split]
    ring
  · simp

theorem write (x : Fin N → ℕ) (z : Fin N → ZMod M) (c : Fin B) (i : Fin N) :
    Transforms.exact ((row x i).info.address : ZMod M) z
        (fun j => wave (z j) (offset c (row x j))) =
      Match3.spectrum z (freq c (row x i)) := by
  unfold Transforms.exact Match3.spectrum
  refine sum_congr rfl fun j _ => ?_
  have he : offset c (row x j) = offset c (row x i) := rfl
  dsimp only
  rw [he,mul_comm _ (z j)]
  exact (split (z j) _ _).symm

end RankPacking
