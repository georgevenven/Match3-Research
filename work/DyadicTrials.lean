import HashedCounts
import MinTrials
import SupportOracle

/-! All row counts at an arbitrary modulus from an oracle at a dyadic
modulus between 10 and 32 times the square of the length. One batch.
A Boolean oracle suffices for existence by positivity preservation. -/
noncomputable section
namespace DyadicTrials
open Finset CountOracle MinTrials HashCollision
open HashedCounts
open scoped Classical
variable {N M T B K r : ℕ} [NeZero B] [NeZero T] [NeZero r] {f : Rule N} {O D : Oracle N}

def lifted (T M : ℕ) (w : Fin 3) (x : Fin N → ℕ) :=
  fun j => TargetShift.shift T (w.val*M) (x j)

def score (T B K M : ℕ) (O : Oracle N) (x : Fin N → ℕ) : Scores (ZMod T) N :=
  fun w u => trial O B K u (lifted T M w x)

def solveAt (B K M : ℕ) (O : Oracle N) (U : Fin r → ZMod T) : Oracle N :=
  fun x => MinTrials.solve (score T B K M O x) U

def failAt (T B K M r : ℕ) [NeZero T] (x : Fin N → ℕ) :=
  failures (fun w => collisions T B K (lifted T M w x)) r

omit [NeZero r] in
theorem few (s : Size T B K) (hB : 10*N^2 ≤ B) (r M : ℕ) (x : Fin N → ℕ) :
    #(failAt T B K M r x) * 2^r ≤ 3*N*T^r := by
  have ht : Fintype.card (ZMod T) = T := ZMod.card T
  unfold failAt
  refine (MinTrials.few _ _ ?_).trans_eq (by rw [ht])
  intro w i
  rw [ht]
  have ha := HashedCounts.rate s (lifted T M w x) i
  have hp : 0 < B := NeZero.pos _
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = #(collisions T B K (lifted T M w x) i)*B*2 := by ring
    _ ≤ 5*N^2*T*2 := Nat.mul_le_mul_right 2 ha
    _ = T*(10*N^2) := by ring
    _ ≤ T*B := Nat.mul_le_mul_left _ hB

theorem correct (ho : implements f B O) (s : Size T B K) (hm : 9*M ≤ T)
    (hb : 3 ≤ B) (x : Fin N → ℕ) (hx : ∀ j, x j < M) (U : Fin r → ZMod T) :
    (∀ i, spec f M x i ≤ solveAt B K M O U x i) ∧
    (U ∉ failAt T B K M r x → solveAt B K M O U x = spec f M x) := by
  let Y := fun w => spec f T (lifted T M w x)
  let A := fun w => collisions T B K (lifted T M w x)
  have h (i) : (∑ w, Y w i) = spec f M x i := TargetShift.transfer hm f x hx i
  obtain ⟨hl,he⟩ := aggregate (score T B K M O x) A Y
    (fun w u i => dominates ho s hb u _ i) (fun w u i ha => clean ho s hb u _ i ha) U
  exact ⟨fun i => (h i).symm.trans_le (hl i),fun hu => funext fun i => (he hu i).trans (h i)⟩

omit [NeZero T] in
theorem same (ha : SupportOracle.Agrees B O D) (U : Fin r → ZMod T)
    (M K : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    0 < solveAt B K M O U x i ↔ 0 < solveAt B K M D U x i := by
  unfold solveAt
  rw [MinTrials.boolean,MinTrials.boolean]
  refine exists_congr fun w => forall_congr' fun j => ?_
  simp only [score,trial,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,true_and]
  exact exists_congr fun c => ha
    (label B K (U j) c ∘ lifted T M w x) (fun _ => ZMod.val_lt _) i

def dyad (v : ℕ) := 2^Nat.clog 2 v
instance dyad_pos (v : ℕ) : NeZero (dyad v) :=
  ⟨pow_ne_zero _ (by decide)⟩

theorem bounds {v : ℕ} (hv : 1 < v) : v ≤ dyad v ∧ dyad v < 2*v := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have hp : 0 < Nat.clog 2 v := Nat.clog_pos (by decide) hv
  unfold dyad
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hp, pow_succ', Nat.pred_eq_sub_one]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self (by decide) hv) (by decide)

abbrev base (N : ℕ) := dyad (10*N^2)
abbrev radix (M : ℕ) := dyad (9*M)
abbrev total (N M : ℕ) := radix M * base N

theorem parameters (N M : ℕ) (hn : 360 ≤ N^2) :
    Size (total N M) (base N) (radix M) ∧ 9*M ≤ total N M ∧
    3 ≤ base N ∧ 10*N^2 ≤ base N ∧ base N ≤ 32*N^2 := by
  obtain ⟨h,h'⟩ := bounds (v:=10*N^2) (by omega)
  have hM : 9*M ≤ radix M := Nat.le_pow_clog (by decide) _
  change 10*N^2 ≤ base N at h
  change base N < 2*(10*N^2) at h'
  exact ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩,rfl⟩,hM.trans (Nat.le_mul_of_pos_right _ (NeZero.pos _)),
    by omega,h,by omega⟩

end DyadicTrials
