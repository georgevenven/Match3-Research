import SharedCertificate
import CyclicChart

/-!
Every finite abelian group, both counting rules and both rounding modes.
The same head count and width suffice for either rule. The given mode,
public schedule and rule are fixed before the input is provided.
-/
noncomputable section
namespace FiniteGroups
open Finset Balanced FourierLayer CharacterChart SharedRows SharedNetwork
open SharedCertificate OrderBudget
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {N M P C d : ℕ} [NeZero M] [NeZero P]

def Good [NeZero N] (F : Chart A J M P (base N M)) (C d : ℕ)
    (code : A ≃ ZMod M) : Prop :=
  let L := bits N M d
  SharedWidth.width J C L ≤ 300*C*L ∧ cost J C L ≤ 50000000*C^2*L^3 ∧
  ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧
    ∀ (mode : Mode) (g : Groups N) (x : Fin N → A),
      let dist := SharedCorrect.noRepeat L d
      let rep := SharedRepeat.rule L d
      safe mode g (base N M) P s (firstRows F L C code x) ∧
      safe mode g (base N M) P s (secondRows F mode g L C code dist x) ∧
      safe mode g (base N M) P s (secondRows F mode g L C code rep x) ∧
      ∀ i, let y := network F mode g L C code dist x i
           let z := network F mode g L C code rep x i
           (⌊y.re+1/2⌋₊ = DistinctIdentity.count x d i ∧
             (1/2 < y.re ↔ DistinctIdentity.matchAt x d i)) ∧
           (⌊z.re+1/2⌋₊ = SharedRepeat.tuples x d i ∧
             (1/2 < z.re ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0))

theorem two_layers [NeZero N] (F : Chart A J M P (base N M)) (code : A ≃ ZMod M)
    (hp : P ≤ max M (N+3)) (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) : Good F C d code := by
  let L := bits N M d
  have h := scheduled N M P d hp
  obtain ⟨hw,hb⟩ := budget F h hc
  obtain ⟨s,hs,ha⟩ := alphabet (J:=J) (C:=C) h.length h.rows
  refine ⟨hw,hb,s,hs,?_⟩
  intro mode g x
  have safe' := ha mode g (base N M) P
  refine ⟨safe' _ (first_small F h C code x),
    safe' _ (second_small F mode g h C code _ x
      (fun r t => (SharedCorrect.accuracy F mode g h x r t).1)),
    safe' _ (second_small F mode g h C code _ x
      (fun r t => (SharedRepeat.accuracy F mode g h x r t).1)),?_⟩
  intro i
  simp only [network_eq F mode g h]
  exact ⟨SharedCorrect.distinct F mode g h hc hc' code x i,
    SharedRepeat.repeat_count F mode g h hc hc' code x i⟩

theorem base_le (N M : ℕ) : M ≤ 2^base N M :=
  (le_max_left M (N+3)).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem cyclic [NeZero N] (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) :
    Good (N:=N) (CyclicChart.chart M _ (base_le N M)) C d (Equiv.refl _) :=
  two_layers _ _ (le_max_left _ _) hc hc' d

theorem xor [NeZero N] {b : ℕ} (hc : 2^b ≤ C*N) (hc' : C ≤ 2^b) (d : ℕ) :
    Good (N:=N) (xorChart b _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (base_le N (2^b)))) C d (walshEquiv b).symm :=
  two_layers _ _ (le_trans (by omega : 2 ≤ N+3) (le_max_right _ _)) hc hc' d

/-- One choice of character features, independent of order and of the input.
The same construction handles all orders, with the precision schedule in Good. -/
theorem abelian (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [NeZero N]
    (hc : Fintype.card G ≤ C*N) (hc' : C ≤ Fintype.card G) :
    ∃ (s : Finset G) (F : Chart G (↥s × Bool) (Fintype.card G) (Fintype.card G)
      (base N (Fintype.card G))) (code : G ≃ ZMod (Fintype.card G)), ∀ d : ℕ,
      Good (N:=N) F C d code := by
  obtain ⟨s,⟨F⟩⟩ := CharacterChart.abelian (A:=G) _ (base_le N (Fintype.card G))
  let code : G ≃ ZMod (Fintype.card G) := Fintype.equivOfCardEq (by rw [ZMod.card])
  exact ⟨s,F,code,fun d => two_layers F code (le_max_left _ _) hc hc' d⟩

end FiniteGroups
