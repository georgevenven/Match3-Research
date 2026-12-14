import ReplicateCounts

/-!
Splitting the distinct-index count `spec (policy true)` from the unrestricted
count `spec (policy false)` isolates the diagonal triples where at least two
indices coincide. Under `r`-fold replication via `proj`, the diagonal sum
scales linearly by `r`.
-/
namespace ReplicateDiagonal
noncomputable section
open CountOracle ReplicateCounts Finset
variable {n r : ℕ}

def diag (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :=
  (∑ j, if (x i + x i + x j) % M = 0 then 1 else (0:ℕ)) * 2 +
    ∑ j, if (x i + x j + x j) % M = 0 then 1 else (0:ℕ)

def selfHit (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :=
  if (x i + x i + x i) % M = 0 then 1 else (0:ℕ)

theorem split (M : ℕ) (x : Fin n → ℕ) (i : Fin n) :
    spec (policy true) M x i + diag M x i =
      spec (policy false) M x i + 2 * selfHit M x i := by
  have hb1 : (∑ j : Fin n, ∑ k : Fin n,
      if i = j ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      ∑ k : Fin n, if (x i + x i + x k) % M = 0 then 1 else (0:ℕ) := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      exact sum_eq_zero fun k _ => if_neg fun h => hji h.1.symm
    · intro hi; exact absurd (mem_univ i) hi
  have hb2 : (∑ j : Fin n, ∑ k : Fin n,
      if i = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      ∑ j : Fin n, if (x i + x i + x j) % M = 0 then 1 else (0:ℕ) := by
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single i]
    · have hadd : x i + x j + x i = x i + x i + x j := by omega
      simp [hadd]
    · intro k _ hki
      exact if_neg fun h => hki h.1.symm
    · intro hi; exact absurd (mem_univ i) hi
  have hb3 : (∑ j : Fin n, ∑ k : Fin n,
      if j = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      ∑ j : Fin n, if (x i + x j + x j) % M = 0 then 1 else (0:ℕ) := by
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single j]
    · simp
    · intro k _ hkj
      exact if_neg fun h => hkj h.1.symm
    · intro hj; exact absurd (mem_univ j) hj
  have hd : (∑ j : Fin n, ∑ k : Fin n,
      if i = j ∧ i = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) =
      selfHit M x i := by
    rw [sum_eq_single i]
    · rw [sum_eq_single i]
      · simp [selfHit]
      · intro k _ hki
        exact if_neg fun h => hki h.2.1.symm
      · intro hi; exact absurd (mem_univ i) hi
    · intro j _ hji
      exact sum_eq_zero fun k _ => if_neg fun h => hji h.1.symm
    · intro hi; exact absurd (mem_univ i) hi
  have hdiag : diag M x i =
      (∑ j : Fin n, ∑ k : Fin n,
        if i = j ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) +
      (∑ j : Fin n, ∑ k : Fin n,
        if i = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) +
      (∑ j : Fin n, ∑ k : Fin n,
        if j = k ∧ (x i + x j + x k) % M = 0 then 1 else (0:ℕ)) := by
    rw [hb1, hb2, hb3, diag, mul_two]
  simp only [spec, qty, policy, add, true_implies, Bool.false_eq_true,
    IsEmpty.forall_iff, true_and]
  rw [hdiag, ← hd]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hp : (x i + x j + x k) % M = 0
  · by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp [hp]
      · simp [hp, hik]
    · by_cases hik : i = k
      · subst hik; simp [hp, hij, Ne.symm hij]
      · by_cases hjk : j = k
        · subst hjk; simp [hp, hij]
        · simp [hp, hij, hik, hjk]
  · simp [hp]

theorem copies (M : ℕ) (x : Fin n → ℕ) (a : Fin (n*r)) :
    diag M (x ∘ proj n r) a = r * diag M x (proj n r a) := by
  simp only [diag, Function.comp_apply]
  have h1 := ReplicateCounts.sum (r := r) (A := ℕ) (fun j : Fin n =>
    if (x (proj n r a) + x (proj n r a) + x j) % M = 0 then 1 else (0:ℕ))
  have h2 := ReplicateCounts.sum (r := r) (A := ℕ) (fun j : Fin n =>
    if (x (proj n r a) + x j + x j) % M = 0 then 1 else (0:ℕ))
  simp only [Nat.cast_id] at h1 h2
  rw [h1, h2]
  ring

end
end ReplicateDiagonal
