import HashCollision
import RepeatBound
import WitnessPairs

/-!
An ordinary oracle call returns all target positions at once.
The family P i is fixed before hashing. Using the upper triangle
allows repeated indices, while strict i gives distinct witnesses.
The intersection over rounds is outside the existential over pairs.
-/
noncomputable section
namespace HashReduction
open Carry HashCollision Finset
open scoped Classical
variable {M B K N r : ℕ} [NeZero M] [NeZero B]

abbrev Policy (N : ℕ) := Fin N → Finset (Fin N × Fin N)
def reuse (N : ℕ) : Policy N := fun _ => WitnessPairs.pairs N
def strict (N : ℕ) : Policy N := WitnessPairs.strict

def oracle (P : Policy N) (x : Fin N → ZMod M) (i : Fin N) : Prop :=
  ∃ p ∈ P i, x i + x p.1 + x p.2 = 0

omit [NeZero M] in
theorem usual (x : Fin N → ZMod M) (i : Fin N) :
    oracle (reuse N) x i ↔ ∃ j k, x i+x j+x k = 0 := by
  constructor
  · rintro ⟨⟨j,k⟩,_,h⟩; exact ⟨j,k,h⟩
  · rintro ⟨j,k,h⟩
    rcases le_total j k with hj|hk
    · exact ⟨(j,k),by simp [reuse,WitnessPairs.pairs,hj],h⟩
    · exact ⟨(k,j),by simp [reuse,WitnessPairs.pairs,hk],by simpa only [add_right_comm] using h⟩

omit [NeZero M] in
theorem distinct (x : Fin N → ZMod M) (i : Fin N) :
    oracle (strict N) x i ↔ ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i+x j+x k = 0 := by
  constructor
  · rintro ⟨⟨j,k⟩,hp,h⟩
    simp only [strict,WitnessPairs.strict,mem_filter,mem_univ,true_and] at hp
    exact ⟨j,k,hp.1,hp.2.1,hp.2.2.ne,h⟩
  · rintro ⟨j,k,hj,hk,hne,h⟩
    rcases hne.lt_or_gt with jlt|klt
    · exact ⟨(j,k),by simp [strict,WitnessPairs.strict,hj,hk,jlt],h⟩
    · exact ⟨(k,j),by simp [strict,WitnessPairs.strict,hj,hk,klt],by
        change x i+x k+x j = 0
        rw [add_right_comm]
        exact h⟩

def trial (P : Policy N) (B K : ℕ) (x : Fin N → ZMod M) (u : ZMod M) (i : Fin N) :=
  ∃ c : Fin 3, oracle P (fun j => hashed B K u c (x j)) i

def result (P : Policy N) (B K : ℕ) (x : Fin N → ZMod M) (U : Fin r → ZMod M) (i : Fin N) :=
  ∀ j, trial P B K x (U j) i

def errors (P : Policy N) (B K r : ℕ) (x : Fin N → ZMod M) : Finset (Fin r → ZMod M) :=
  univ.filter (fun U => ∃ i, ¬ (result P B K x U i ↔ oracle P x i))

def bad (P : Policy N) (B K : ℕ) (x : Fin N → ZMod M) (i : Fin N) :=
  if oracle P x i then (∅ : Finset (ZMod M))
  else (P i).biUnion (fun p => hits B K (x i) (x p.1) (x p.2))

omit [NeZero M] [NeZero B] in
theorem trial_iff (P : Policy N) (x : Fin N → ZMod M) (u : ZMod M) (i : Fin N) :
    trial P B K x u i ↔ ∃ p ∈ P i, test B K u (x i) (x p.1) (x p.2) := by
  constructor
  · rintro ⟨c,p,hp,h⟩; exact ⟨p,hp,c,h⟩
  · rintro ⟨p,hp,c,h⟩; exact ⟨c,p,hp,h⟩

theorem no_false_negative (P : Policy N) (s : Size M B K) (x : Fin N → ZMod M)
    (U : Fin r → ZMod M) (i : Fin N) (h : oracle P x i) : result P B K x U i := by
  obtain ⟨p,hp,he⟩ := h
  intro j
  exact (trial_iff _ _ _ _).mpr ⟨p,hp,complete s.base s.product s.positive _ _ _ _ he⟩

theorem events (P : Policy N) (s : Size M B K) (r : ℕ) (x : Fin N → ZMod M) :
    errors P B K r x ⊆ RepeatBound.fail (bad P B K x) r := by
  intro U hU
  obtain ⟨i,hi⟩ := (mem_filter.mp hU).2
  have hn : ¬ oracle P x i := fun h => hi (iff_of_true (no_false_negative P s x U i h) h)
  have hy : result P B K x U i := by
    by_contra h
    exact hi (iff_of_false h hn)
  simp only [RepeatBound.fail,mem_filter,mem_univ,true_and]
  refine ⟨i,fun j => ?_⟩
  rw [bad,if_neg hn]
  obtain ⟨p,hp,h⟩ := (trial_iff _ _ _ _).mp (hy j)
  exact mem_biUnion.mpr ⟨p,hp,(HashCollision.mem _ _ _ _).mpr h⟩

theorem per_output (P : Policy N) (s : Size M B K) (x : Fin N → ZMod M) (i : Fin N) :
    #(bad P B K x i)*B ≤ 5 * #(P i) * M := by
  unfold bad
  split
  · simp
  · rename_i hn
    let f := fun p : Fin N × Fin N => hits B K (x i) (x p.1) (x p.2)
    calc
      _ ≤ (∑ p ∈ P i, #(f p))*B := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ P i, #(f p)*B := sum_mul _ _ _
      _ ≤ ∑ _ ∈ P i, 5*M := sum_le_sum fun p hp =>
        HashCollision.bound s _ _ _ (fun h => hn ⟨p,hp,h⟩)
      _ = 5 * #(P i) * M := by rw [sum_const,smul_eq_mul]; ring

theorem probability (P : Policy N) (s : Size M B K) (r : ℕ) (x : Fin N → ZMod M)
    {W : ℕ} (hw : ∀ i, #(P i) ≤ W) :
    (#(errors P B K r x):ℝ)/(M:ℝ)^r ≤ (N:ℝ)*((5:ℝ)*W/B)^r := by
  have hv (i : Fin N) : #(bad P B K x i)*B ≤ (5*W)*Fintype.card (ZMod M) := by
    rw [ZMod.card]
    exact (per_output P s x i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (hw i)))
  have hp := RepeatBound.probability _ r (NeZero.pos B) hv
  rw [ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at hp
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hp
  exact_mod_cast card_le_card (events P s r x)

omit [NeZero M] [NeZero B] in
theorem reuse_size (N : ℕ) (i : Fin N) : #(reuse N i) = N*(N+1)/2 := by
  have h := WitnessPairs.twice N
  unfold reuse
  omega

omit [NeZero M] [NeZero B] in
theorem strict_size (N : ℕ) (i : Fin N) : #(strict N i) = (N-1)*(N-2)/2 := by
  have h := WitnessPairs.twice_strict i
  unfold strict
  omega

theorem cubic [NeZero N] (hn : ∃ b, N = 2^b) (r : ℕ) (x : Fin N → ZMod (N^4)) :
    (#(errors (reuse N) (N^3) N r x):ℝ) / ((N^4:ℕ):ℝ)^r ≤
      (N:ℝ) * ((5:ℝ)*(N+1)/(2*(N:ℝ)^2))^r := by
  have hs : Size (N^4) (N^3) N := by
    refine ⟨?_,hn,by ring⟩
    obtain ⟨b,hb⟩ := hn
    exact ⟨b*3,by rw [hb,pow_mul]⟩
  have hp := probability (reuse N) hs r x (fun i => (reuse_size N i).le)
  have hreal : (2:ℝ)*((N*(N+1)/2:ℕ):ℝ) = N*((N:ℝ)+1) := by
    have he : 2*(N*(N+1)/2) = N*(N+1) := by
      rw [← WitnessPairs.twice N]
      omega
    exact_mod_cast he
  have heq : (5:ℝ)*((N*(N+1)/2:ℕ):ℝ)/((N^3:ℕ):ℝ) = (5:ℝ)*(N+1)/(2*(N:ℝ)^2) := by
    rw [Nat.cast_pow]
    have hn0 : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    linear_combination hreal
  rwa [heq] at hp

end HashReduction
