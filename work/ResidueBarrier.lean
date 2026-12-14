import GridInput
import InjectionCount
import PrimeTrial

/-!
The obstruction is specific to retaining candidates by congruences.
It makes no assertion about arbitrary neural networks, count readouts,
or methods using the joint structure of several tests.
-/
noncomputable section
namespace ResidueBarrier
open GridInput CountOracle Finset
variable {N m M b p t L : ℕ} {i : Fin N}

theorem miss (hm : 1 ≤ m) (hM : 4 * base m ≤ M) (hi : 2*m ≤ i.val) (d : Bool) :
    spec (policy d) M (data m M) i = 0 ∧
    exactAt (policy d) (data m M) M i = 0 := by
  constructor
  · apply InjectionCount.zero
    intro j k h
    obtain ⟨ha,hb,hc⟩ := gap hm hM hi j k
    obtain ⟨n,hn⟩ := Nat.dvd_of_mod_eq_zero h
    change CountOracle.add (data m M) i j k = M*n at hn
    rcases Nat.lt_or_ge n 2 with hn'|hn'
    · interval_cases n <;> simp at hn <;> omega
    · have := Nat.mul_le_mul_left M hn'
      omega
  · exact InjectionCount.zero fun j k => (gap hm hM hi j k).2.2

theorem contaminate (hm : 1 ≤ m) (hM : 4 * base m ≤ M) (hi : 2*m ≤ i.val)
    (d : Bool) (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : t * (b*p) ≤ m^2) :
    t ≤ both (policy d) (data m M) M b p i := by
  have hn : 2*m ≤ N := by omega
  obtain ⟨f,hf,hg⟩ := ResidueGrid.many hm (Nat.mul_pos hb hp) ht
  refine InjectionCount.lower _ ((pair_inj hn).comp hf) ?_
  intro a
  refine ⟨policy_ok hn hi d _ _,?_⟩
  change CountOracle.add (data m M) i (left hn (f a).1) (right hn (f a).2) % b = M % b ∧
    CountOracle.add (data m M) i (left hn (f a).1) (right hn (f a).2) % p = M % p
  rw [sides hn hM hi]
  have hz := Nat.dvd_of_mod_eq_zero (hg a)
  have h₁ := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right b p) hz)
  have h₂ := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_left p b) hz)
  constructor
  · rw [Nat.add_mod,h₁,add_zero,Nat.mod_mod]
  · rw [Nat.add_mod,h₂,add_zero,Nat.mod_mod]

theorem barrier (hm : 1 ≤ m) (hM : 4 * base m ≤ M) (hi : 2*m ≤ i.val)
    (d : Bool) :
    (∀ j : Fin N, data m M j < M) ∧ spec (policy d) M (data m M) i = 0 ∧
    ∀ b p : ℕ, 1 ≤ b → 1 ≤ p → m^2 / (b*p) ≤ both (policy d) (data m M) M b p i :=
  ⟨good hm hM,(miss hm hM hi d).1,fun _ _ hb hp =>
    contaminate hm hM hi d hb hp (Nat.div_mul_le_self _ _)⟩

theorem stuck {Q : Finset ℕ} {C : ℕ} {O : Oracle N}
    (hm : 1 ≤ m) (hM : 4 * base m ≤ M) (hi : 2*m ≤ i.val) (d : Bool)
    (ho : implements (policy d) C O) (hb : 1 ≤ b) (hr : 90*b ≤ C)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hQ : L < #Q) (hL : 3*M < 2^L)
    (hs : ∀ p ∈ Q, b*p ≤ m^2) :
    PrimeTrial.report Q O C b M (data m M) i = none := by
  have hx (u v w : Fin N) : CountOracle.add (data m M) u v w < 2^L := by
    have := good hm hM u; have := good hm hM v; have := good hm hM w
    unfold CountOracle.add; omega
  let y := fun p => TaggedOracle.refineCount O C b M p (data m M) i
  let p := CountGreedy.pick Q y
  have hp : p ∈ Q := (CountGreedy.best (card_pos.mp (by omega : 0 < #Q)) y).1
  have hpos : 1 ≤ p := (hq p hp).pos
  have he : y p = both (policy d) (data m M) M b p i :=
    congrFun (TaggedOracle.refine_eq ho hb hr M p hpos (data m M)) i
  have ht : 1 ≤ y p := he.symm ▸ contaminate hm hM hi d hb hpos (by simpa using hs p hp : 1*(b*p) ≤ m^2)
  rcases PrimeTrial.outcome ho hb hr hq hQ (data m M) hx (by omega : M < 2^L) i with h|h
  · rw [(miss hm hM hi d).2] at h
    change (if ∀ q ∈ Q, y (p*q) = y p then some (y p) else none) = some 0 at h
    split at h
    · have := Option.some.inj h
      omega
    · contradiction
  · exact h.1

end ResidueBarrier
