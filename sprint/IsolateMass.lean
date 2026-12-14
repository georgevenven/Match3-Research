import AffineLoss

/-!
Isolation mass bound for affine draws when the expected count `(#B * #T) / p`
lies in `[1/3, 2/3]`, together with dyadic level selection.
-/
noncomputable section
namespace IsolateMass
open Finset AffineMasks AffineLoss
variable {p : ℕ} [Fact p.Prime]

private lemma two_mul_le_sq_add_ind (x : ℕ) :
    2 * x ≤ x ^ 2 + if x = 1 then 1 else 0 := by
  rcases x with _ | _ | x
  · decide
  · decide
  · rw [if_neg (by omega)]
    nlinarith

theorem success (B T : Finset (ZMod p)) (hlo : p ≤ 3*(#B*#T)) (hhi : 3*(#B*#T) ≤ 2*p) :
    2*p^2 ≤ 9 * #(univ.filter fun u : Draw p => count B T u = 1) := by
  have hsum :
      2 * ∑ u : Draw p, count B T u ≤
        (∑ u : Draw p, count B T u ^ 2) +
          #(univ.filter fun u : Draw p => count B T u = 1) := by
    have h := sum_le_sum (s := (univ : Finset (Draw p)))
      (fun u _ => two_mul_le_sq_add_ind (count B T u))
    simpa only [← mul_sum, sum_add_distrib, ← card_filter] using h
  have hmean := mean B T
  have hsec := second B T
  set t := #B * #T
  set S := #(univ.filter fun u : Draw p => count B T u = 1)
  nlinarith

theorem bad (B T : Finset (ZMod p)) (hlo : p ≤ 3*(#B*#T)) (hhi : 3*(#B*#T) ≤ 2*p) :
    9 * #(univ.filter fun u : Draw p => count B T u ≠ 1) ≤ 7*p^2 := by
  have hsucc := success B T hlo hhi
  have hpart :
      #(univ.filter fun u : Draw p => count B T u = 1) +
        #(univ.filter fun u : Draw p => count B T u ≠ 1) = p ^ 2 := by
    have h := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Draw p)))
      (p := fun u : Draw p => count B T u = 1)
    simpa only [card_univ, size] using h
  omega

omit [Fact p.Prime] in
theorem level {s D : ℕ} (hs : 0 < s) (hp : 3*s ≤ p) (hD : p ≤ 2^D) :
    ∃ j : Fin (D+1), p ≤ 3*(2^j.val*s) ∧ 3*(2^j.val*s) ≤ 2*p := by
  have hex : ∃ k : ℕ, p ≤ 3 * (2 ^ k * s) :=
    ⟨D, by nlinarith⟩
  let m := Nat.find hex
  have hm_spec : p ≤ 3 * (2 ^ m * s) := Nat.find_spec hex
  have hm_le : m ≤ D := Nat.find_min' hex (by nlinarith)
  have hm_hi : 3 * (2 ^ m * s) ≤ 2 * p := by
    cases hm : m with
    | zero =>
      simpa using (by omega : 3 * s ≤ 2 * p)
    | succ k =>
      have hk : k < m := by omega
      have hlt : ¬ p ≤ 3 * (2 ^ k * s) := Nat.find_min hex hk
      have hpow : 3 * (2 ^ (k + 1) * s) = 2 * (3 * (2 ^ k * s)) := by ring
      omega
  exact ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, hm_spec, hm_hi⟩

end IsolateMass
