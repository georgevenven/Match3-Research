import CountOracle

/-!
Replicating each of `n` rows `r` times projects `Fin (n * r)` onto `Fin n` with
uniform fibers of size `r`. Reindexing along `finProdFinEquiv` scales finite
sums by `r` and scales ordered modulo-`M` triple counts under the unrestricted
policy `policy false` by `r ^ 2`.
-/
noncomputable section
namespace ReplicateCounts
open Finset CountOracle
variable {n r : ℕ}

def proj (n r : ℕ) (a : Fin (n*r)) : Fin n := (finProdFinEquiv.symm a).1

theorem onto (hr : 0 < r) : Function.Surjective (proj n r) := by
  intro i
  refine ⟨finProdFinEquiv (i, ⟨0, hr⟩), ?_⟩
  simp [proj]

theorem sum {A : Type} [CommSemiring A] (f : Fin n → A) :
    (∑ a : Fin (n*r), f (proj n r a)) = (r:A) * ∑ i, f i := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [proj, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

theorem ordered (M : ℕ) (x : Fin n → ℕ) (a : Fin (n*r)) :
    spec (policy false) M (x ∘ proj n r) a = r^2 * spec (policy false) M x (proj n r a) := by
  simp only [spec, qty, policy, add, Function.comp_apply, Bool.false_eq_true,
    IsEmpty.forall_iff, true_and]
  have hinner : ∀ b : Fin (n*r),
      (∑ c : Fin (n*r), if (x (proj n r a) + x (proj n r b) + x (proj n r c)) % M = 0 then 1 else (0:ℕ)) =
      r * ∑ k : Fin n, if (x (proj n r a) + x (proj n r b) + x k) % M = 0 then 1 else (0:ℕ) := by
    intro b
    simpa only [Nat.cast_id] using
      (sum (r := r) (A := ℕ) (fun k : Fin n =>
        if (x (proj n r a) + x (proj n r b) + x k) % M = 0 then 1 else (0:ℕ)))
  simp_rw [hinner]
  have houter :=
    sum (r := r) (A := ℕ) (fun j : Fin n =>
      r * ∑ k : Fin n, if (x (proj n r a) + x j + x k) % M = 0 then 1 else (0:ℕ))
  simp only [Nat.cast_id] at houter
  rw [houter, ← mul_sum, ← mul_assoc, ← sq]

end ReplicateCounts
