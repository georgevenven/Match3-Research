import Buckets
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A short additive encoding for the orbit test

Separate all bucket histograms of mass `2*k+1` by a public integer table.
One differing coordinate bounds the number of tables colliding on each
pair. A union bound and stars and bars give a table with small entries.
Reducing its sums modulo `2^(12*(k+1))` preserves this separation.
-/

namespace Orbit.Buckets

open Finset

variable {B : Type*} [Fintype B] [DecidableEq B] {d Q : ℕ}

def counts (s : Sym B d) (b : B) : ℕ := s.val.count b

theorem represent (p : B → ℕ) (hp : ∑ b, p b = d) :
    ∃ s : Sym B d, counts s = p := by
  refine ⟨⟨∑ b, Multiset.replicate (p b) b, ?_⟩, ?_⟩
  · simpa [Multiset.card_sum] using hp
  · funext b
    simp [counts, Multiset.count_sum', Multiset.count_replicate]

def total (w : B → Fin Q) (p : B → ℕ) : ℕ := ∑ b, p b * (w b).val

def badTables (Q : ℕ) (p q : B → ℕ) : Finset (B → Fin Q) :=
  univ.filter fun w => p ≠ q ∧ total w p = total w q

omit [DecidableEq B] in
theorem vanishing {w : B → Fin Q} {p q : B → ℕ} (e : total w p = total w q) :
    ∑ b, ((p b : ℤ) - q b) * (w b).val = 0 := by
  simp only [sub_mul, sum_sub_distrib]
  have eq := congrArg (fun n : ℕ => (n : ℤ)) e
  simp only [total, Nat.cast_sum, Nat.cast_mul] at eq
  exact sub_eq_zero.mpr eq

/-- Fix every weight except one where the histograms differ. -/
theorem unique_choice {p q : B → ℕ} {b : B} (ne : p b ≠ q b)
    {w v : B → Fin Q} (hw : w ∈ badTables Q p q) (hv : v ∈ badTables Q p q)
    (rest : ∀ i, i ≠ b → w i = v i) : w = v := by
  have z := vanishing (mem_filter.mp hw).2.2
  have z' := vanishing (mem_filter.mp hv).2.2
  have same :
      (∑ i ∈ univ.erase b, ((p i : ℤ) - q i) * (w i).val) =
      ∑ i ∈ univ.erase b, ((p i : ℤ) - q i) * (v i).val := by
    apply sum_congr rfl
    intro i hi
    rw [rest i (mem_erase.mp hi).1]
  rw [← sum_erase_add _ _ (mem_univ b), same] at z
  rw [← sum_erase_add _ _ (mem_univ b)] at z'
  have nz : (p b : ℤ) - q b ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne ne)
  have e := mul_left_cancel₀ nz (add_left_cancel (z.trans z'.symm))
  funext i
  by_cases hi : i = b
  · subst i
    exact Fin.ext (Nat.cast_injective (R := ℤ) e)
  · exact rest i hi

theorem bad_count (Q : ℕ) (p q : B → ℕ) :
    (badTables Q p q).card * Q ≤ Fintype.card (B → Fin Q) := by
  classical
  by_cases eq : p = q
  · simp [badTables, eq]
  obtain ⟨b,ne⟩ := Function.ne_iff.mp eq
  let ins : ↥(badTables Q p q) × Fin Q → B → Fin Q :=
    fun x => Function.update x.1.val b x.2
  have inj : Function.Injective ins := by
    intro x y he
    change Function.update x.1.val b x.2 = Function.update y.1.val b y.2 at he
    apply Prod.ext
    · apply Subtype.ext
      apply unique_choice ne x.1.property y.1.property
      intro i hi
      simpa [hi] using congrFun he i
    · simpa using congrFun he b
  simpa using Fintype.card_le_of_injective _ inj

theorem short_table (Q d : ℕ) (bound : Fintype.card (Sym B d) ^ 2 < Q) :
    ∃ w : B → Fin Q, ∀ p q : B → ℕ, (∑ b, p b) = d → (∑ b, q b) = d →
        total w p = total w q → p = q := by
  classical
  let pairs := (univ : Finset (Sym B d × Sym B d))
  let bad := fun r : Sym B d × Sym B d => badTables Q (counts r.1) (counts r.2)
  let allBad := pairs.biUnion bad
  have ub : allBad.card * Q ≤ Fintype.card (Sym B d) ^ 2 * Fintype.card (B → Fin Q) := by
    calc
      _ ≤ (∑ r ∈ pairs, (bad r).card) * Q := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ r ∈ pairs, (bad r).card * Q := sum_mul ..
      _ ≤ ∑ _r ∈ pairs, Fintype.card (B → Fin Q) := sum_le_sum fun _ _ => bad_count Q _ _
      _ = _ := by simp [pairs, pow_two]
  have qpos : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) bound
  have hw : 0 < Fintype.card (B → Fin Q) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_pos qpos
  have hit : ∃ w : B → Fin Q, w ∉ allBad := by
    by_contra! H
    have eq : allBad = univ := eq_univ_of_forall H
    rw [eq, card_univ, Nat.mul_comm] at ub
    exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right bound hw)) ub
  obtain ⟨w,hw⟩ := hit
  refine ⟨w, ?_⟩
  intro p q hp hq e
  by_contra diff
  obtain ⟨s,hs⟩ := represent p hp
  obtain ⟨t,ht⟩ := represent q hq
  apply hw
  refine mem_biUnion.mpr ⟨(s,t), mem_univ _, ?_⟩
  change w ∈ badTables Q (counts s) (counts t)
  rw [hs, ht]
  exact mem_filter.mpr ⟨mem_univ _, diff, e⟩


omit [DecidableEq B] in
theorem total_le (w : B → Fin Q) (p : B → ℕ) :
    total w p ≤ (∑ b, p b) * Q := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (w i).isLt.le

omit [DecidableEq B] in
theorem reduce_total (w : B → Fin Q) (p : B → ℕ) (m : ℕ) :
    ((total w p : ℕ) : ZMod m) = encode (fun b => ((w b).val : ZMod m)) p := by
  simp [total, encode, Nat.cast_sum, nsmul_eq_mul]

omit [DecidableEq B] in
theorem reduced_separates (w : B → Fin Q) (d m : ℕ)
    (lt : d * Q < m)
    (sep : ∀ p q : B → ℕ, (∑ b, p b) = d → (∑ b, q b) = d →
        total w p = total w q → p = q) :
    Separates (fun b => ((w b).val : ZMod m)) d := by
  intro p q hp hq e
  have small : ∀ r : B → ℕ, (∑ b, r b) = d → total w r < m := by
    intro r hr
    apply lt_of_le_of_lt (total_le w r)
    rwa [hr]
  apply sep p q hp hq
  rw [← reduce_total, ← reduce_total] at e
  have hh := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt (small p hp), ZMod.val_natCast_of_lt (small q hq)] at hh

abbrev Alphabet (k : ℕ) := Fin (3*(k+1))
abbrev Message (k : ℕ) := ZMod (2^(12*(k+1)))

theorem table_budget (k : ℕ) :
    Fintype.card (Sym (Alphabet k) (2*k+1)) ^ 2 < 2^(10*(k+1)) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, pow_two]
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.choose_le_two_pow ..)
    (Nat.choose_le_two_pow ..)) ?_
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem modulus_budget (k : ℕ) : (2*k+1)*2^(10*(k+1)) < 2^(12*(k+1)) := by
  have h : 2*k+1 < 2^(2*(k+1)) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  conv_rhs => rw [show 12*(k+1) = 2*(k+1) + 10*(k+1) by omega, pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))

/-- A single table, chosen before seeing the input, works across all targets. -/
theorem exists_code (k : ℕ) :
    ∃ h : Alphabet k → Message k, Separates h (2*k+1) := by
  obtain ⟨w, hw⟩ := short_table _ _ (table_budget k)
  exact ⟨_, reduced_separates w _ _ (modulus_budget k) hw⟩

/-- A grouped finite statement for a public sum. The number of possible
Alice fingerprints is at most `2^(12*(k+1))`. A missing match is the only
possible error and occurs on at most one third of the public tapes. -/
theorem orbit_protocol (A I : Type*) [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype I] (k : ℕ) :
    ∃ h : Alphabet k → Message k, Fintype.card (Message k) = 2^(12*(k+1)) ∧
      ∀ (z : A) (x : I → A), Function.Injective x →
      (names z).card = Fintype.card I + k →
      ((¬ ∃ i j, i ≠ j ∧ x i + x j = z) →
        ∀ g, g ∈ accepts (fun i => idOf z (x i)) h k) ∧
      ((∃ i j, i ≠ j ∧ x i + x j = z) →
        3 * (accepts (fun i => idOf z (x i)) h k).card ≤
         Fintype.card (↥(names z) → Alphabet k)) := by
  obtain ⟨h,sep⟩ := exists_code k
  refine ⟨h, ZMod.card _, ?_⟩
  intro z x hx size
  exact ⟨fun hn => no_match z x hx k size hn h,
    fun hy => match_error z x hx k size hy h sep (by simp [Alphabet])⟩

end Orbit.Buckets

#print axioms Orbit.Buckets.represent
#print axioms Orbit.Buckets.vanishing
#print axioms Orbit.Buckets.unique_choice
#print axioms Orbit.Buckets.bad_count
#print axioms Orbit.Buckets.short_table
#print axioms Orbit.Buckets.total_le
#print axioms Orbit.Buckets.reduce_total
#print axioms Orbit.Buckets.reduced_separates
#print axioms Orbit.Buckets.table_budget
#print axioms Orbit.Buckets.modulus_budget
#print axioms Orbit.Buckets.exists_code
#print axioms Orbit.Buckets.orbit_protocol
