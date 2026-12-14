import HashCollision
import TargetShift
import RepeatBound

/-! One dyadic experiment for exact ordered pair counts. The three translates
are mutually exclusive per witness, so the sum has no true overcount. -/
noncomputable section
namespace HashedCounts
open Finset CountOracle Carry HashCollision
open scoped Classical
variable {N T B K : ℕ} [NeZero T] [NeZero B] {r : Rule N} {O : Oracle N}

def label (B K : ℕ) (u : ZMod T) (c : Fin 3) (y : ℕ) :=
  (hashed B K u c (y : ZMod T)).val

def trial (O : Oracle N) (B K : ℕ) (u : ZMod T) (y : Fin N → ℕ) (i : Fin N) :=
  ∑ c : Fin 3, O (label B K u c ∘ y) i

def event (B K : ℕ) (u : ZMod T) (y : Fin N → ℕ) : Rule N :=
  fun i j k => Carry.test B K u (y i) (y j) (y k)

omit [NeZero T] [NeZero B] in
theorem cast_zero {P : ℕ} (x y z : ℕ) :
    x+y+z ≡ 0 [MOD P] ↔ (x : ZMod P) + (y : ZMod P) + (z : ZMod P) = 0 := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, Nat.modEq_zero_iff_dvd]

omit [NeZero T] in
theorem translate (hB : ∃ b, B = 2^b) (h : 3 ≤ B) (u x y z : ZMod T)
    (c d : Fin 3)
    (hc : hashed B K u c x + hashed B K u c y + hashed B K u c z = 0)
    (hd : hashed B K u d x + hashed B K u d y + hashed B K u d z = 0) : c = d := by
  have he := ZMod.mul_inv_of_unit 3 (DyadicShift.unitThree hB)
  have eq : (c.val : ZMod B) = (d.val : ZMod B) := by
    unfold hashed at hc hd
    linear_combination hc - hd + ((d.val : ZMod B) - c.val) * he
  have he' := congrArg ZMod.val eq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le c.isLt h),
    Nat.mod_eq_of_lt (lt_of_lt_of_le d.isLt h)] at he'
  exact Fin.ext he'

omit [NeZero T] in
theorem query (ho : implements r B O) (s : Size T B K) (hB : 3 ≤ B)
    (u : ZMod T) (y : Fin N → ℕ) (i : Fin N) :
    trial O B K u y i = qty r (event B K u y) i := by
  let f := fun c : Fin 3 => fun i j k : Fin N =>
    hashed B K u c (y i) + hashed B K u c (y j) + hashed B K u c (y k) = 0
  have he (c : Fin 3) : O (label B K u c ∘ y) i = qty r (f c) i := by
    rw [ho (label B K u c ∘ y) (fun j => ZMod.val_lt _)]
    unfold spec
    congr 1
    funext a j k
    apply propext
    change (CountOracle.add (label B K u c ∘ y) a j k) % B = 0 ↔ _
    unfold CountOracle.add
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_zero_iff_dvd, cast_zero]
    simp only [Function.comp_apply, label, ZMod.natCast_zmod_val, f]
  unfold trial
  simp_rw [he]
  refine qty_union univ r f _ i ?_ ?_
  · intro j k
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c,⟨mem_univ _,hc⟩,fun d hd => translate s.base hB u _ _ _ d c hd.2 hc⟩
    · rintro ⟨c,⟨_,hc⟩,_⟩
      exact ⟨c,hc⟩
  · exact fun c _ j k h => ⟨c,h⟩

def collisions (T B K : ℕ) [NeZero T] (y : Fin N → ℕ) (i : Fin N) : Finset (ZMod T) :=
  (univ : Finset (Fin N × Fin N)).biUnion fun p =>
    if CountOracle.add y i p.1 p.2 % T = 0 then ∅
    else HashCollision.hits B K (y i : ZMod T) (y p.1) (y p.2)

omit [NeZero B] in
theorem real_iff (T : ℕ) (y : Fin N → ℕ) (i j k : Fin N) :
    CountOracle.add y i j k % T = 0 ↔ (y i : ZMod T) + (y j : ZMod T) + (y k : ZMod T) = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.modEq_zero_iff_dvd, CountOracle.add, cast_zero]

theorem dominates (ho : implements r B O) (s : Size T B K) (hB : 3 ≤ B)
    (u : ZMod T) (y : Fin N → ℕ) (i : Fin N) :
    spec r T y i ≤ trial O B K u y i := by
  rw [query ho s hB]
  exact mono (fun a j k h => Carry.complete s.base s.product s.positive u _ _ _
    ((real_iff T y a j k).mp h)) i

theorem clean (ho : implements r B O) (s : Size T B K) (hB : 3 ≤ B)
    (u : ZMod T) (y : Fin N → ℕ) (i : Fin N) (hu : u ∉ collisions T B K y i) :
    trial O B K u y i = spec r T y i := by
  refine le_antisymm ?_ (dominates ho s hB u y i)
  rw [query ho s hB]
  unfold qty spec CountOracle.qty
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro k _
  by_cases h : r i j k ∧ event B K u y i j k
  · have he : CountOracle.add y i j k % T = 0 := by
      by_contra hf
      apply hu
      apply mem_biUnion.mpr
      refine ⟨(j,k),mem_univ _,?_⟩
      dsimp
      rw [if_neg hf]
      exact (HashCollision.mem _ _ _ _).mpr h.2
    rw [if_pos h,if_pos ⟨h.1,he⟩]
  · rw [if_neg h]; exact Nat.zero_le _

theorem rate (s : Size T B K) (y : Fin N → ℕ) (i : Fin N) :
    #(collisions T B K y i) * B ≤ 5*N^2*T := by
  let f := fun p : Fin N × Fin N => if CountOracle.add y i p.1 p.2 % T = 0 then
      (∅ : Finset (ZMod T)) else HashCollision.hits B K (y i : ZMod T) (y p.1) (y p.2)
  calc
    _ ≤ (∑ p, #(f p))*B := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ p, #(f p)*B := sum_mul _ _ _
    _ ≤ ∑ _p : Fin N × Fin N, 5*T := by
      refine sum_le_sum fun p _ => ?_
      dsimp [f]
      split
      · simp
      · rename_i h
        exact HashCollision.bound s _ _ _ (mt (real_iff T y i p.1 p.2).mpr h)
    _ = 5*N^2*T := by simp [sq]; ring

end HashedCounts
