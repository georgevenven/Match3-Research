import Memory
/-!
One distinguishing coordinate can be chosen for each right label. All
other labels give exactly the filler key score and projected value in
that coordinate. This separates the label vectors by linear functionals.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool} {H K V C : Type} [Fintype K] [Fintype V]

/-- For each right edge y, one left item and one physical target
test whether y occurs anywhere in the right list. -/
def tester (L : ℕ) (y : Edge n) : ListOf n L := repeated L (y.2,y.1) 1
def queryAt (y : Edge n) : Edge n := (y.2,y.2)

theorem singleton_test (y u : Edge n) :
    owns (tester L y) u (queryAt y) ↔ u = y := by
  constructor
  · rintro ⟨h,⟨i,hi⟩⟩
    unfold tester repeated at hi
    split at hi
    · exact Prod.ext (congrArg Prod.snd (Option.some.inj hi)).symm h
    · contradiction
  · rintro rfl
    exact ⟨rfl,0,by simp [tester,repeated,queryAt]⟩

namespace Memory
variable (M : Memory n L H K V C)

/-- Only a single exact separating coordinate is needed for each symbol. -/
theorem isolate (hn : 3 ≤ n) {X : ListOf n L} {z y : Edge n}
    (hd : Decoder.reads M.bank d strict X z) (ht : Decoder.limited M.bank X z)
    (target : ∀ t, owns X t z ↔ t = y) :
    ∃ c, ∀ t : Edge n, (M.logit c X z (some t) = M.logit c X z none ∧
      M.valAt c X z (some t) = M.valAt c X z none) ↔ t ≠ y := by
  have hx : owns X y z := (target y).mpr rfl
  obtain ⟨c,hc⟩ := hd.detect M.positive hn hx
  refine ⟨c,fun t => ?_⟩
  rw [← M.silent_iff]
  constructor
  · rintro ⟨hm,hp⟩ rfl
    apply hc
    rw [hp,hm,mul_zero,mul_zero,sub_self]
  · intro e
    exact ht.no_effect M.positive hd hn hx
      (mt (target t).mp e) hc

def feature (y : Edge n) : H × (K ⊕ V) → ℝ
  | (h,.inl j) => M.key h (some y) j - M.key h none j
  | (h,.inr j) => M.value h (some y) j - M.value h none j

def readKey (c : C) (X : ListOf n L) (z : Edge n) : (H × (K ⊕ V) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ j, M.query c X z j * f (M.head c,.inl j)
  map_add' := by intro a b; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro r a
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def readValue (c : C) (X : ListOf n L) (z : Edge n) : (H × (K ⊕ V) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ j, M.read c X z j * f (M.head c,.inr j)
  map_add' := by intro a b; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro r a
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem extract_test (hn : 3 ≤ n) {X : ListOf n L} {z y : Edge n}
    (hd : Decoder.reads M.bank d strict X z) (ht : Decoder.limited M.bank X z)
    (target : ∀ t, owns X t z ↔ t = y) :
    ∃ U : (H × (K ⊕ V) → ℝ) →ₗ[ℝ] ℝ,
      U (M.feature y) ≠ 0 ∧ ∀ t, t ≠ y → U (M.feature t) = 0 := by
  obtain ⟨c,hc⟩ := M.isolate hn hd ht target
  have he (t) : M.readKey c X z (M.feature t) = 0 ∧ M.readValue c X z (M.feature t) = 0 ↔ t ≠ y := by
    simpa [logit,valAt,readKey,readValue,feature,mul_sub,sum_sub_distrib,sub_eq_zero] using hc t
  by_cases h₀ : M.readKey c X z (M.feature y) = 0
  · exact ⟨M.readValue c X z,fun e => (he y).mp ⟨h₀,e⟩ rfl,
      fun t ht => ((he t).mpr ht).2⟩
  · exact ⟨M.readKey c X z,h₀,fun t ht => ((he t).mpr ht).1⟩

theorem independent (hn : 3 ≤ n) (h : M.Correct d strict) (hs : M.Small) :
    LinearIndependent ℝ M.feature := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha y
  have hd : Decoder.reads M.bank d strict (tester L y) (queryAt y) :=
    fun Y Y' => M.decoder h _ Y Y' _
  obtain ⟨U,hu,h₀⟩ := M.extract_test hn hd (M.small_bank hs _ _) (singleton_test y)
  have hh := congrArg U ha
  rw [map_zero,map_sum] at hh
  simp only [map_smul,smul_eq_mul] at hh
  rw [sum_eq_single y (fun t _ ht => by rw [h₀ t ht,mul_zero]) (by simp)] at hh
  exact (mul_eq_zero.mp hh).resolve_right hu

theorem memory_bound [Fintype H] (hn : 3 ≤ n)
    (h : M.Correct d strict) (hs : M.Small) :
    n^2 ≤ Fintype.card H * (Fintype.card K + Fintype.card V) := by
  have ht := (M.independent hn h hs).fintype_card_le_finrank
  simpa only [Edge,Module.finrank_pi,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,sq] using ht

end Memory
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Memory.isolate
#print axioms MultiTarget.Signed.Memory.independent
#print axioms MultiTarget.Signed.Memory.memory_bound
