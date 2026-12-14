import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
A three-way tensor which is diagonal modulo two on S has slice rank at least
the size of S. The entries of the individual slices may be arbitrary elements
of the ambient field. Pivoting keeps the ratios integral in a valuation ring.
-/
noncomputable section

namespace Arithmetic.ModSlice

variable {I K : Type*} [Field K]

abbrev Cube (I K : Type*) := I → I → I → K

/-- An arbitrary matrix times one vector, in any of the three orientations. -/
def Slice (T : Cube I K) : Prop :=
  ∃ (x : I → K) (y : I → I → K),
    T = (fun i j k => x i * y j k) ∨
    T = (fun i j k => x j * y k i) ∨
    T = (fun i j k => x k * y i j)

/-- A certificate of an upper bound on slice rank. Zero slices are allowed. -/
inductive Slices : Cube I K → ℕ → Prop
  | zero : Slices (fun _ _ _ => 0) 0
  | add {T U : Cube I K} {r : ℕ} (h : Slice T) (t : Slices U r) :
      Slices (fun i j k => T i j k + U i j k) (r + 1)

def rotate (T : Cube I K) : Cube I K := fun i j k => T k i j

def rows (p : I) (a b : I → K) (T : Cube I K) : Cube I K :=
  fun i j k => a i * T i j k + b i * T p j k

theorem Slice.rotate {T : Cube I K} (h : Slice T) : Slice (rotate T) := by
  obtain ⟨x,y,rfl|rfl|rfl⟩ := h
  · exact ⟨x,y,.inr (.inr rfl)⟩
  · exact ⟨x,y,.inl rfl⟩
  · exact ⟨x,y,.inr (.inl rfl)⟩

theorem Slices.rotate {T : Cube I K} {r : ℕ} (h : Slices T r) :
    Slices (rotate T) r := by
  induction h with
  | zero => exact .zero
  | add hs _ ih => exact .add hs.rotate ih

theorem Slice.rows {T : Cube I K} (h : Slice T) (p : I) (a b : I → K) :
    Slice (rows p a b T) := by
  obtain ⟨x,y,rfl|rfl|rfl⟩ := h
  · refine ⟨fun i => a i * x i + b i * x p, y, .inl ?_⟩
    funext i j k
    dsimp [Arithmetic.ModSlice.rows]
    ring
  · refine ⟨x,fun k i => a i * y k i + b i * y k p, .inr (.inl ?_)⟩
    funext i j k
    dsimp [Arithmetic.ModSlice.rows]
    ring
  · refine ⟨x,fun i j => a i * y i j + b i * y p j, .inr (.inr ?_)⟩
    funext i j k
    dsimp [Arithmetic.ModSlice.rows]
    ring

theorem Slices.rows {T : Cube I K} {r : ℕ} (h : Slices T r) (p : I) (a b : I → K) :
    Slices (rows p a b T) r := by
  induction h with
  | zero =>
    have he : Arithmetic.ModSlice.rows p a b (fun _ _ _ => (0 : K)) =
        (fun _ _ _ => (0 : K)) := by
      funext i j k
      simp [Arithmetic.ModSlice.rows]
    rw [he]
    exact .zero
  | @add T U r hs _ ih =>
    have he : Arithmetic.ModSlice.rows p a b (fun i j k => T i j k + U i j k) =
        fun i j k => Arithmetic.ModSlice.rows p a b T i j k +
          Arithmetic.ModSlice.rows p a b U i j k := by
      funext i j k
      dsimp [Arithmetic.ModSlice.rows]
      ring
    rw [he]
    exact .add (hs.rows p a b) ih

theorem Slices.plus {T U : Cube I K} {r s : ℕ} (h : Slices T r) (g : Slices U s) :
    Slices (fun i j k => T i j k + U i j k) (r + s) := by
  induction h with
  | zero => simpa using g
  | @add T V r hs _ ih =>
    rw [Nat.succ_add]
    simpa only [add_assoc] using Slices.add hs ih

variable [DecidableEq I]

def delta (i j k : I) : K := if i = j ∧ j = k then 1 else 0

/-- The ambient tensor may have unconstrained entries outside the chosen cube. -/
def Congruent (V : ValuationSubring K) (S : Finset I) (T : Cube I K) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∃ u : V, T i j k = delta i j k + 2 * (u : K)

theorem Congruent.rotate {T : Cube I K} {S : Finset I} {V : ValuationSubring K}
    (h : Congruent V S T) : Congruent V S (rotate T) := by
  intro i hi j hj k hk
  obtain ⟨u,hu⟩ := h k hk i hi j hj
  have he : (k = i ∧ i = j) ↔ (i = j ∧ j = k) := by
    constructor <;> rintro ⟨rfl,rfl⟩ <;> simp
  exact ⟨u, by simpa [Arithmetic.ModSlice.rotate, delta, he] using hu⟩

/-- A largest entry for the valuation supplies all pivot ratios at once.
This works for a zero vector too. -/
theorem pivot (V : ValuationSubring K) (S : Finset I) (hs : S.Nonempty) (x : I → K) :
    ∃ p ∈ S, ∃ a : I → V, ∀ i ∈ S, (a i : K) * x p = x i := by
  classical
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun i => V.valuation (x i)) hs
  have ha (i : I) : ∃ u : V, i ∈ S → (u : K) * x p = x i := by
    by_cases hi : i ∈ S
    · obtain ⟨u,hu⟩ := (V.valuation_le_iff (x i) (x p)).mp (hmax i hi)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose a ha' using ha
  exact ⟨p,hp,a,ha'⟩

theorem reduceFirst {T : Cube I K} {S : Finset I} {V : ValuationSubring K}
    {r : ℕ} (x : I → K) (y : I → I → K) (ht : Slices T r)
    (h : Congruent V S (fun i j k => x i * y j k + T i j k)) (hs : S.Nonempty) :
    ∃ p ∈ S, ∃ T' : Cube I K, Slices T' r ∧ Congruent V (S.erase p) T' := by
  obtain ⟨p,hp,a,ha⟩ := pivot V S hs x
  refine ⟨p,hp,_,ht.rows p (fun _ => 1) (fun i => -(a i : K)),?_⟩
  intro i hi j hj k hk
  obtain ⟨_,hi'⟩ := Finset.mem_erase.mp hi
  obtain ⟨hjp,hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨_,hk'⟩ := Finset.mem_erase.mp hk
  obtain ⟨u,hu⟩ := h i hi' j hj' k hk'
  obtain ⟨v,hv⟩ := h p hp j hj' k hk'
  have hd : (delta p j k : K) = 0 := if_neg (fun e => hjp e.1.symm)
  dsimp only at hu hv
  rw [hd,zero_add] at hv
  refine ⟨u - a i * v,?_⟩
  change 1 * T i j k + -(a i : K) * T p j k =
    delta i j k + 2 * ((u : K) - (a i : K) * (v : K))
  calc
    _ = (x i * y j k + T i j k) - (a i : K) * (x p * y j k + T p j k) := by
      rw [← ha i hi']
      ring
    _ = _ := by rw [hu,hv]; ring

theorem lower_of_valuation {V : ValuationSubring K} (hV : ¬ IsUnit (2 : V))
    {r : ℕ} {S : Finset I} {T : Cube I K} (hr : Slices T r) (h : Congruent V S T) :
    S.card ≤ r := by
  induction r generalizing S T with
  | zero =>
    cases hr
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨u,hu⟩ := h i hi i hi i hi
      simp only [delta, and_self, if_true] at hu
      have hi' : (2 : V) * (-u) = 1 := by
        apply Subtype.ext
        change (2 : K) * -(u : K) = 1
        rw [mul_neg,neg_eq_iff_eq_neg]
        exact (eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hu.symm))
      exact False.elim (hV (isUnit_iff_exists_inv.mpr ⟨-u,hi'⟩))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  | succ r ih =>
    by_cases hs : S.Nonempty
    · have step (x : I → K) (y : I → I → K) (U : Cube I K) (ht : Slices U r)
          (hd : Congruent V S (fun i j k => x i * y j k + U i j k)) :
          S.card ≤ r + 1 := by
        obtain ⟨p,hp,T',ht',hd'⟩ := reduceFirst x y ht hd hs
        rw [← Finset.card_erase_add_one hp]
        exact Nat.add_le_add_right (ih ht' hd') 1
      cases hr with
      | @add A U _ ha ht =>
        obtain ⟨x,y,rfl|rfl|rfl⟩ := ha
        · exact step x y U ht h
        · exact step x y (rotate U) ht.rotate h.rotate
        · exact step x y (rotate (rotate U)) ht.rotate.rotate h.rotate.rotate
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

#print axioms Arithmetic.ModSlice.pivot
#print axioms Arithmetic.ModSlice.reduceFirst
#print axioms Arithmetic.ModSlice.lower_of_valuation

end Arithmetic.ModSlice
