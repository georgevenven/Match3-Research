import Overlap

/-!
Two-round 4-message transcript lower bound for disjointness (`DISJ`) on `k`-bit strings.
-/

namespace Transcript

/-- Two Boolean vectors of length `k` intersect if they share a `true` coordinate. -/
def intersects {k : ℕ} (a b : Fin k → Bool) : Prop :=
  ∃ i, a i = true ∧ b i = true

/-- Two-round communication lower bound for `intersects` (DISJ):
any protocol with first-round messages in `D` and second-round messages in `V`
satisfies `2 ^ k ≤ |D| ^ 2 * |V| ^ 2`. -/
theorem bound {k : ℕ} {D V : Type} [Fintype D] [Fintype V]
    (left right : (Fin k → Bool) → D)
    (ls rs : (Fin k → Bool) → D → D → V)
    (ans : D → D → V → V → Prop)
    (h : ∀ a b,
      ans (left a) (right b) (ls a (left a) (right b)) (rs b (left a) (right b)) ↔
        intersects a b) :
    2 ^ k ≤ (Fintype.card D) ^ 2 * (Fintype.card V) ^ 2 := by
  let comp : (Fin k → Bool) → (Fin k → Bool) := fun a i => !(a i)
  let tr : (Fin k → Bool) → D × D × V × V := fun a =>
    (left a, right (comp a), ls a (left a) (right (comp a)), rs (comp a) (left a) (right (comp a)))
  have hcomp : ∀ a, ¬ intersects a (comp a) := by
    intro a ⟨i, ha, hna⟩
    simp [comp, ha] at hna
  have hcross : ∀ a b, tr a = tr b → ¬ intersects a (comp b) := by
    intro a b hab
    have hl : left a = left b := congrArg Prod.fst hab
    have hr : right (comp a) = right (comp b) := congrArg (fun x => x.2.1) hab
    have hrs : rs (comp a) (left a) (right (comp a)) = rs (comp b) (left b) (right (comp b)) :=
      congrArg (fun x => x.2.2.2) hab
    have hna : ¬ ans (left a) (right (comp a))
        (ls a (left a) (right (comp a)))
        (rs (comp a) (left a) (right (comp a))) := by
      rw [h a (comp a)]
      exact hcomp a
    have hmsg : rs (comp b) (left a) (right (comp b)) = rs (comp a) (left a) (right (comp a)) :=
      calc rs (comp b) (left a) (right (comp b))
          = rs (comp b) (left b) (right (comp b)) := by rw [hl]
        _ = rs (comp a) (left a) (right (comp a)) := hrs.symm
    rw [← h a (comp b), hmsg, ← hr]
    exact hna
  have hinj : Function.Injective tr := by
    intro a b hab
    have h1 := hcross a b hab
    have h2 := hcross b a hab.symm
    funext i
    cases ha : a i <;> cases hb : b i
    · rfl
    · exfalso
      exact h2 ⟨i, hb, by simp [comp, ha]⟩
    · exfalso
      exact h1 ⟨i, ha, by simp [comp, hb]⟩
    · rfl
  have hcard := Fintype.card_le_of_injective tr hinj
  simpa [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    pow_two, mul_assoc, mul_left_comm, mul_comm] using hcard

/-- Bit-complexity specialization of `bound` to `D = Fin (2 ^ d)` and `V = Fin (2 ^ v)`. -/
theorem bits {k d v : ℕ}
    (left right : (Fin k → Bool) → Fin (2 ^ d))
    (ls rs : (Fin k → Bool) → Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ v))
    (ans : Fin (2 ^ d) → Fin (2 ^ d) → Fin (2 ^ v) → Fin (2 ^ v) → Prop)
    (h : ∀ a b,
      ans (left a) (right b) (ls a (left a) (right b)) (rs b (left a) (right b)) ↔
        intersects a b) :
    k ≤ 2 * (d + v) := by
  have hb := bound left right ls rs ans h
  have hpow : 2 ^ k ≤ 2 ^ (2 * (d + v)) := by
    have heq : (Fintype.card (Fin (2 ^ d))) ^ 2 * (Fintype.card (Fin (2 ^ v))) ^ 2 =
        2 ^ (2 * (d + v)) := by
      rw [Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    exact heq ▸ hb
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

end Transcript
