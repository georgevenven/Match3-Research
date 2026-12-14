import Energy

/-!
A direct three-party wire restriction and its finite simultaneous-error bound.
A term has three edge alphabets. Each vertex makes an arbitrary local linear
change of coordinates. Distinct terms may use different edge dimensions.
-/
noncomputable section

namespace Arithmetic.ModSlice
open Finset
variable {I K J : Type*} [Field K]

theorem Slices.sum (S : Finset J) (T : J → Cube I K) (r : J → ℕ)
    (h : ∀ a ∈ S, Slices (T a) (r a)) :
    Slices (fun i j k => ∑ a ∈ S, T a i j k) (∑ a ∈ S, r a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Slices.zero (I := I) (K := K))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).plus (ih (fun t ht => h t (mem_insert_of_mem ht)))

theorem Slice.one {T : Cube I K} (h : Slice T) : Slices T 1 := by
  simpa using (Slices.add h Slices.zero)

theorem Slices.double {P Q : Type*} [Fintype P] [Fintype Q]
    (T : P → Q → Cube I K) (h : ∀ u v, Slice (T u v)) :
    Slices (fun i j k => ∑ u, ∑ v, T u v i j k) (Fintype.card P * Fintype.card Q) := by
  have hi (u : P) : Slices (fun i j k => ∑ v, T u v i j k) (Fintype.card Q) := by
    simpa using Slices.sum univ (T u) (fun _ => 1) (fun v _ => (h u v).one)
  simpa using Slices.sum univ (fun u i j k => ∑ v, T u v i j k)
    (fun _ => Fintype.card Q) (fun u _ => hi u)

structure Triangle (I K : Type*) where
  a : ℕ
  b : ℕ
  c : ℕ
  X : I → Fin a → Fin b → K
  Y : I → Fin a → Fin c → K
  Z : I → Fin b → Fin c → K

namespace Triangle
variable (P : Triangle I K)

def eval : Cube I K :=
  fun i j k => ∑ u, ∑ v, ∑ w, P.X i u v * P.Y j u w * P.Z k v w

def cut : ℕ := min (P.a * P.b) (min (P.a * P.c) (P.b * P.c))

def volume : ℕ := P.a * P.b * P.c

theorem slices_X : Slices P.eval (P.a * P.b) := by
  have hh := Slices.double
    (fun u v i j k => ∑ w, P.X i u v * P.Y j u w * P.Z k v w)
    (fun u v => ⟨fun i => P.X i u v, fun j k => ∑ w, P.Y j u w * P.Z k v w,
      .inl (by funext i j k; simp only [mul_sum, mul_assoc])⟩)
  simpa [eval] using hh

theorem slices_Y : Slices P.eval (P.a * P.c) := by
  have hh := Slices.double
    (fun u w i j k => ∑ v, P.X i u v * P.Y j u w * P.Z k v w)
    (fun u w => ⟨fun j => P.Y j u w, fun k i => ∑ v, P.X i u v * P.Z k v w,
      .inr (.inl (by funext i j k; simp only [mul_sum]; apply sum_congr rfl
                     intro v _; ring))⟩)
  have he : P.eval = (fun i j k => ∑ u, ∑ w, ∑ v, P.X i u v * P.Y j u w * P.Z k v w) := by
    funext i j k
    apply sum_congr rfl
    intro u _
    exact sum_comm
  rw [he]
  simpa using hh

theorem slices_Z : Slices P.eval (P.b * P.c) := by
  have hh := Slices.double
    (fun v w i j k => ∑ u, P.X i u v * P.Y j u w * P.Z k v w)
    (fun v w => ⟨fun k => P.Z k v w, fun i j => ∑ u, P.X i u v * P.Y j u w,
      .inr (.inr (by funext i j k; simp only [mul_sum]; apply sum_congr rfl
                     intro u _; ring))⟩)
  have he : P.eval = (fun i j k => ∑ v, ∑ w, ∑ u, P.X i u v * P.Y j u w * P.Z k v w) := by
    funext i j k
    unfold eval
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    exact sum_comm
  rw [he]
  simpa using hh

theorem slices : Slices P.eval P.cut := by
  unfold cut
  rcases min_choice (P.a * P.b) (min (P.a * P.c) (P.b * P.c)) with h | h
  · rw [h]
    exact P.slices_X
  rw [h]
  rcases min_choice (P.a * P.c) (P.b * P.c) with h' | h'
  · rw [h']
    exact P.slices_Y
  rw [h']
  exact P.slices_Z

omit [Field K] in
theorem cut_bound : P.cut^3 ≤ P.volume^2 := by
  have hx : P.cut ≤ P.a * P.b := min_le_left _ _
  have hy : P.cut ≤ P.a * P.c := (min_le_right _ _).trans (min_le_left _ _)
  have hz : P.cut ≤ P.b * P.c := (min_le_right _ _).trans (min_le_right _ _)
  calc
    P.cut^3 = P.cut * P.cut * P.cut := by ring
    _ ≤ P.a * P.b * (P.a * P.c) * (P.b * P.c) := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    _ = P.volume^2 := by unfold volume; ring

end Triangle

def restrictSum (S : Finset J) (P : J → Triangle I K) : Cube I K :=
  fun i j k => ∑ t ∈ S, (P t).eval i j k

omit [Field K] in
theorem supply_bound {S : Finset J} {P : J → Triangle I K} {V : ℕ}
    (hv : ∀ t ∈ S, (P t).volume ≤ V) :
    (∑ t ∈ S, (P t).cut)^3 ≤ S.card^3 * V^2 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨i,hi,hm⟩ := exists_max_image S (fun t => (P t).cut) h
  have hu := (P i).cut_bound.trans (Nat.pow_le_pow_left (hv i hi) 2)
  calc
    _ ≤ (∑ _t ∈ S, (P i).cut)^3 := Nat.pow_le_pow_left (sum_le_sum hm) 3
    _ = S.card^3 * (P i).cut^3 := by simp [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ hu

/-- With each triangle having volume at most V, the wire cost per term
is at most log₂ V. The inequality avoids logarithms and cube roots. -/
theorem triangle_two_error [CharZero K] [DecidableEq I] {U : Finset I} {S : Finset J}
    {P : J → Triangle I K} {V b q : ℕ} (hq : 1 ≤ q)
    (A G : Cube I ℤ) (hv : ∀ t ∈ S, (P t).volume ≤ V)
    (hA : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U,
      (2 : K)^b * restrictSum S P i j k = (A i j k : K)) :
    ∃ v h : ℕ, v ≤ U.card ∧
      (4 : ℤ)^b * (↑U.card - ↑v) + ↑h ≤ energy U b q A G ∧
      v^6 ≤ S.card^3 * V^2 * (v + 2*h)^3 := by
  have ht := Slices.sum S (fun t => (P t).eval) (fun t => (P t).cut) (fun t _ => (P t).slices)
  obtain ⟨v,h,hd,he,hr⟩ := two_error hq A G ht hA
  refine ⟨v,h,hd,he,?_⟩
  calc
    v^6 = (v^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hr 3
    _ = _ := mul_pow _ _ 3
    _ ≤ _ := Nat.mul_le_mul_right _ (supply_bound hv)

#print axioms Arithmetic.ModSlice.Triangle.slices
#print axioms Arithmetic.ModSlice.Triangle.cut_bound
#print axioms Arithmetic.ModSlice.supply_bound
#print axioms Arithmetic.ModSlice.triangle_two_error
end Arithmetic.ModSlice
