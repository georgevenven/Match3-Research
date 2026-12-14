import CharacterChart
import BinaryPhase

noncomputable section
namespace CyclicChart
open CharacterChart

def chart (M B : ℕ) [NeZero M] (hm : M ≤ 2^B) : Chart (ZMod M) (Fin B) M M B where
  sys := DistinctIdentity.cyclic M
  digit := fun x j => BinaryPhase.bit x.val j.val
  key := fun r j => (2^j.val * r.val) % M
  short := by
    rw [Fintype.card_fin]
    omega
  binary := fun x j => BinaryPhase.bit_le_one x.val j.val
  small := fun r j => Nat.mod_lt _ (NeZero.pos M)
  bound := fun r x => by
    rw [Fin.sum_univ_eq_sum_range (fun t => BinaryPhase.bit x.val t * ((2^t * r.val) % M))]
    exact BinaryPhase.binaryPhaseSum_le (NeZero.pos M)
  phase := fun r x => by
    rw [Fin.sum_univ_eq_sum_range (fun t => BinaryPhase.bit x.val t * ((2^t * r.val) % M))]
    change ZMod.stdAddChar (N := M) (BinaryPhase.binaryPhaseSum B M x.val r.val : ZMod M) =
      ZMod.stdAddChar (x * r)
    rw [BinaryPhase.stdAddChar_binaryPhaseSum (lt_of_lt_of_le (ZMod.val_lt x) hm)]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end CyclicChart
