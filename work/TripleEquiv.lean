import SparseCheck
import DistinctIdentity

/-!
Equivalence between the modular-integer triple predicates in `SparseCheck`
and the `ZMod M` ordered-tuple and distinct-subset predicates.
-/
namespace TripleEquiv
open Finset

variable {N M : ℕ} [NeZero M]

private theorem sum_mod_eq_zero_iff (a b c : ZMod M) :
    (a.val + b.val + c.val) % M = 0 ↔ a + b + c = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  simp

theorem ordered (x : Fin N → ZMod M) (i : Fin N) :
    SparseCheck.matchAt false M (fun j => (x j).val) i ↔
      ∃ j : Fin 2 → Fin N, x i + ∑ b, x (j b) = 0 := by
  constructor
  · rintro ⟨j, k, -, hs⟩
    refine ⟨![j, k], ?_⟩
    rw [Fin.sum_univ_two]
    simpa [add_assoc] using (sum_mod_eq_zero_iff (x i) (x j) (x k)).mp hs
  · rintro ⟨j, hs⟩
    refine ⟨j 0, j 1, by simp, (sum_mod_eq_zero_iff (x i) (x (j 0)) (x (j 1))).mpr ?_⟩
    rw [Fin.sum_univ_two] at hs
    simpa [add_assoc] using hs

theorem distinct (x : Fin N → ZMod M) (i : Fin N) :
    SparseCheck.matchAt true M (fun j => (x j).val) i ↔ DistinctIdentity.matchAt x 2 i := by
  constructor
  · rintro ⟨j, k, hd, hs⟩
    obtain ⟨hij, hik, hjk⟩ := hd rfl
    refine ⟨{j, k}, card_pair hjk, by simp [hij, hik], ?_⟩
    rw [sum_pair hjk]
    simpa [add_assoc] using (sum_mod_eq_zero_iff (x i) (x j) (x k)).mp hs
  · rintro ⟨u, hu, hi, hs⟩
    obtain ⟨j, k, hjk, rfl⟩ := card_eq_two.mp hu
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [sum_pair hjk] at hs
    refine ⟨j, k, fun _ => ⟨hi.1, hi.2, hjk⟩,
      (sum_mod_eq_zero_iff (x i) (x j) (x k)).mpr ?_⟩
    simpa [add_assoc] using hs

end TripleEquiv
