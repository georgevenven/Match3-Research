import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional lower bounds for quartic Match3
Lean 4.24.0 and mathlib v4.24.0.
WorkerBits.quartic treats a worker that individually certifies or names
each matching triple. It covers arbitrary encodings. RandomReport.quartic
extends this to two-sided error with at least half of the finite uniform
coin choices succeeding jointly on each input. Recovering just one
witness is a different task.
DirectTags verifies the arithmetic embedding of independent instances
of non-disjointness. The direct product lower bound uses an external
communication theorem and a separate mathematical proof. GTCorruption
verifies the signed rectangle bound's transfer to comparison trees.
It takes the rectangle bound as an explicit hypothesis.
FirstState and GridRare concern first-layer collisions.
MarkPacking, MarkPopular and MarkPairs verify the deterministic graph
bounds for query and worker markings. For the probability estimates and
the exact-mean attention simulation see paired_cells.md.
CheckerEnergy verifies the charging inequality under partition
cancellation, the factorial deletion bound and the bias implication
in checkerboard.md. The Fourier and communication steps are mathematical proofs.
SignedColumns proves the subset-sum bound, signed relation and transfer
to all abelian groups in signed_profiles.md. The embedding and the
applications to particular decision rules are mathematical proofs.
PlaneMarks checks the planar leave-one-out and clipped energy bounds
in repeated.md. SignDirections checks the finite sign moments and
balanced projection probability bounds of repeated.md and balanced.md.
MobiusDivisors and NearMobius check the signed divisor count, determinant
perturbation and reduction from approximate lattice hits in curvature.md.
PositiveCycle checks the finite comparison-matrix estimate in scalar_depth.md
given total positivity of order two and diagonal bounds. ExpEliminate checks
the signed two-block deduction from the relative exponential inequality.
The integral analysis in that proof is external.
RankCover checks the finite determinant and integer-relation step for
vector_depth.md. CountForcing verifies the finite count and density
estimates given a separated linear system with a controlled left inverse.
ThinColumns verifies the finite determinant inequality used in curve_depth.md
and the lower bound from a scaled integer minor.
CrossGroups verifies the finite weight-doubling, simultaneous group selection
and pruning inequalities in opposite.md. The geometric partitions themselves
are supplied by the mathematical argument.
The attention, sampling and communication conclusions remain mathematical proofs.
These proofs do not assert a polynomial lower bound on general deep attention.
-/


-- ===== WorkerBits.lean =====
/-!
The capacity of a worker that certifies individual positive witnesses.
Any deterministic encoding of the entire input into b bits is allowed.
The worker and the stage may be chosen separately for each positive witness.
This is not a bound on solvers returning only a Boolean per input position.
-/
noncomputable section UnitWorkerBits
namespace WorkerBits
open Finset
open scoped Classical

variable {n b : ℕ}

-- A discrete supporting line for the square as a function of the number
-- of possible binary strings. The endpoint b = 2 matters here.
private theorem support_line (hb : 2 ≤ b) (u : ℕ) :
    (u^2 + (2*b+1))*2^b ≤ b^2*2^b + (2*b+1)*2^u := by
  by_cases hu : b ≤ u
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
    have step (j : ℕ) :
        (b+j)^2+(2*b+1) ≤ b^2+(2*b+1)*2^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ (2 : ℕ) j]
        nlinarith [Nat.mul_le_mul_right j hb]
    rw [pow_add]
    convert Nat.mul_le_mul_right (2^b) (step d) using 1
    ring
  · by_cases h : u+1 = b
    · subst b
      rw [pow_succ]
      have he : (u^2 + (2*(u+1)+1))*2 ≤ (u+1)^2*2 + (2*(u+1)+1) := by nlinarith
      convert Nat.mul_le_mul_right (2^u) he using 1 <;> ring
    · by_cases h2 : b = 2
      · have hu0 : u = 0 := by omega
        subst b u
        decide
      have hub : u+2 ≤ b := by omega
      have e : u^2 + (2*b+1) ≤ b^2 := by
        nlinarith [Nat.pow_le_pow_left hub 2, show 3 ≤ b by omega]
      exact (Nat.mul_le_mul_right _ e).trans (Nat.le_add_right _ _)

abbrev Input (n : ℕ) := Finset (Fin n)
abbrev Code (n b : ℕ) := Input n → Fin (2^b)

def forced (f : Code n b) (v : Fin (2^b)) : Input n :=
  univ.filter fun i => ∀ X, f X = v → i ∈ X

theorem capacity (hb : 2 ≤ b) (f : Code n b) :
    ∑ X, #(forced f (f X))^2 ≤ 2^n * b^2 := by
  let cell := fun v => univ.filter fun X => f X = v
  have freq (v : Fin (2^b)) : #(cell v) * 2^#(forced f v) ≤ 2^n := by
    let s := forced f v
    have sub : #(cell v) ≤ #(sᶜ.powerset) := by
      apply card_le_card_of_injOn (fun X => Xᶜ)
      · intro X hx
        change Xᶜ ∈ sᶜ.powerset
        rw [mem_powerset]
        change Xᶜ ≤ sᶜ
        apply compl_le_compl
        intro i hi
        exact (mem_filter.mp hi).2 X (mem_filter.mp hx).2
      · intro X _ Y _ h
        simpa using congrArg (fun U : Input n => Uᶜ) h
    rw [card_powerset,card_compl,Fintype.card_fin] at sub
    have sz : #s ≤ n := by simpa using (card_le_univ s)
    exact (Nat.mul_le_mul_right (2^#s) sub).trans (by rw [← pow_add, Nat.sub_add_cancel sz])
  have row (v : Fin (2^b)) :
      (#(cell v) * (#(forced f v)^2 + (2*b+1))) * 2^b ≤
       #(cell v) * (b^2*2^b) + (2*b+1)*2^n := by
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ (support_line hb _)).trans ?_
    rw [Nat.mul_add, Nat.mul_left_comm _ (2*b+1)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (freq v)) _
  have total : ∑ v, #(cell v) = 2^n := by
    simpa [cell,Fintype.card_finset,Input] using
      sum_card_fiberwise_eq_card_filter univ univ f
  have bound := sum_le_sum (s := univ) (fun v _ => row v)
  simp only [← sum_mul,Nat.mul_add,sum_add_distrib,total,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at bound
  have reindex : (∑ X, #(forced f (f X))^2) = ∑ v, #(cell v) * #(forced f v)^2 := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun v _ => ?_
    calc
      _ = ∑ _X ∈ cell v, #(forced f v)^2 :=
        sum_congr rfl fun X hX => by rw [(mem_filter.mp hX).2]
      _ = _ := by simp
  rw [reindex]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^b by positivity)
  nlinarith only [bound]

end WorkerBits

end UnitWorkerBits

-- ===== Reporting.lean =====
noncomputable section UnitReporting
namespace WorkerBits

open Finset
open scoped Classical
variable {n b T N : ℕ}

private theorem sum_bound (n : ℕ) :
    2^n * n^2 ≤ 4 * ∑ X : Input n, #X^2 := by
  let flip : Input n ≃ Input n :=
    ⟨fun s => sᶜ, fun s => sᶜ, fun s => compl_compl s, fun s => compl_compl s⟩
  have both : ∑ X : Input n, n^2 ≤ ∑ X : Input n, 2 * (#X^2 + #(flip X)^2) := by
    apply sum_le_sum
    intro X _
    have size : #X + #(flip X) = n := by
      change #X + #Xᶜ = n
      rw [card_compl,Fintype.card_fin]
      have sc : #X ≤ n := by simpa using card_le_univ X
      omega
    nlinarith [sq_nonneg ((#X : ℤ) - #(flip X)), congrArg (fun z : ℕ => z^2) size]
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp flip (fun X => #X^2)] at both
  simp only [sum_const, card_univ, Input,Fintype.card_finset,
    Fintype.card_fin,smul_eq_mul] at both
  simp only [Input]
  omega

theorem reporting {W : Type} [Fintype W] (hb : 2 ≤ b) (f : W → Code n b)
    (certifies : ∀ X : Input n, ∀ i ∈ X, ∀ j ∈ X, ∃ w, ∀ Y,
      f w Y = f w X → i ∈ Y ∧ j ∈ Y) :
    n^2 ≤ 4 * Fintype.card W * b^2 := by
  have hit (X : Input n) : #X^2 ≤ ∑ w, #(forced (f w) (f w X))^2 := by
    let S := fun w => forced (f w) (f w X)
    have sub : X ×ˢ X ⊆ univ.biUnion (fun w => S w ×ˢ S w) := by
      intro z h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      obtain ⟨w,hw⟩ := certifies X _ hi _ hj
      apply mem_biUnion.mpr
      refine ⟨w,mem_univ _,mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _, fun Y eq => (hw Y eq).1⟩
      · exact mem_filter.mpr ⟨mem_univ _, fun Y eq => (hw Y eq).2⟩
    simpa only [S,card_product, sq] using (card_le_card sub).trans card_biUnion_le
  have total := sum_le_sum (s := univ) fun X _ => hit X
  rw [sum_comm (s := univ) (t := univ)] at total
  have mass : ∑ X : Input n, #X^2 ≤ Fintype.card W * (2^n*b^2) := by
    refine total.trans ?_
    simpa using sum_le_sum (s := univ) (fun w _ => capacity hb (f w))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
  exact (sum_bound n).trans <| (Nat.mul_le_mul_left 4 mass).trans (le_of_eq (by ring))

/-- A cell here can be the whole private state of a worker in one round.
It may be an arbitrary function of all N tokens. -/
def Certifies (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ x : Fin N → ℕ, (∀ i, x i < N^4) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i+x j+x k) % (N^4) = 0 →
    ∃ w, ∀ y, (∀ a, y a < N^4) → E w y = E w x →
      (y i+y j+y k) % (N^4) = 0

/-- For position-free workers, knowing the matching values suffices.
Membership is enough, and we charge no bits for the choice of witness. -/
def Names (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ x : Fin N → ℕ, (∀ i, x i < N^4) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i+x j+x k) % (N^4) = 0 →
    ∃ w, ∀ y, (∀ a, y a < N^4) → E w y = E w x →
      (∃ u, y u = x i) ∧ (∃ v, y v = x j) ∧ (∃ r, y r = x k)

private def tag (N : ℕ) (X : Input n) (r : Fin N) : ℕ :=
  if r.val < n then n+r.val+(if ∃ i ∈ X, i.val = r.val then 0 else 16*n)
  else if r.val < 2*n then 5*n+(r.val-n)+(if ∃ i ∈ X, n+i.val = r.val then 0 else 16*n)
  else if r.val < 4*n then N^4-6*n-(r.val-2*n)
  else 10*n+(r.val-4*n)

private theorem large (h : 4 ≤ N) : 32*N < N^4 := by
  have hz : 32 < N^3 := lt_of_lt_of_le (by decide : 32 < 4^3) (Nat.pow_le_pow_left h 3)
  rw [show 4 = 3+1 by rfl, pow_succ]
  exact Nat.mul_lt_mul_of_pos_right hz (by omega)

private theorem tag_valid (h : 4 ≤ N) (hn : n=N/4) (X : Input n) (r : Fin N) :
    tag N X r < N^4 := by
  have := large h
  unfold tag
  split_ifs <;> omega

private theorem members (h : 4 ≤ N) (hn : n=N/4) (Y : Input n) (i : Fin n) :
    ((∃ u, tag N Y u = n+i.val) ∨ (∃ v, tag N Y v = 5*n+i.val)) → i ∈ Y := by
  have room := large h
  rintro (⟨u,eq⟩ | ⟨u,eq⟩)
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j,hj,_⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j,hj,_⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]

theorem quartic (h : 4 ≤ N) (hb : 2 ≤ b)
    (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) (he : Certifies E ∨ Names E) :
    (N/4)^2 ≤ 4 * (N*T) * b^2 := by
  let n := N/4
  have hn : n = N/4 := rfl
  let f : Fin N × Fin T → Code n b := fun w X => E w (tag N X)
  rw [show N*T = Fintype.card (Fin N × Fin T) by simp]
  apply reporting hb f
  intro X i hi j hj
  let a : Fin N := ⟨i.val,by omega⟩
  let c : Fin N := ⟨n+j.val,by omega⟩
  let d : Fin N := ⟨2*n+i.val+j.val,by omega⟩
  have iff_tag (Y : Input n) :
      (tag N Y a + tag N Y c + tag N Y d) % (N^4) = 0 ↔ i ∈ Y ∧ j ∈ Y := by
    have ia : (∃ k ∈ Y, k.val = i.val) ↔ i ∈ Y := by simp [Fin.ext_iff.symm]
    have jc : (∃ k ∈ Y, n+k.val = n+j.val) ↔ j ∈ Y := by simp [Fin.ext_iff.symm]
    have ha : tag N Y a = n+i.val+(if i ∈ Y then 0 else 16*n) := by
      simp only [tag,a,if_pos i.isLt,ia]
    have hc : tag N Y c = 5*n+(n+j.val-n)+(if j ∈ Y then 0 else 16*n) := by
      simp only [tag,c,if_neg (show ¬ n+j.val < n by omega),
        if_pos (show n+j.val < 2*n by omega),jc]
    have hd : tag N Y d = N^4-6*n-(2*n+i.val+j.val-2*n) := by
      simp only [tag,d,if_neg (show ¬ 2*n+i.val+j.val < n by omega),
        if_neg (show ¬ 2*n+i.val+j.val < 2*n by omega),
        if_pos (show 2*n+i.val+j.val < 4*n by omega)]
    rw [ha,hc,hd]
    have room := large h
    by_cases s : i ∈ Y <;> by_cases t : j ∈ Y <;> simp only [s,t,
      ↓reduceIte, and_true, and_false, iff_true, iff_false] <;>
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega
  have ac : a ≠ c := by simp [a,c, Fin.ext_iff]; omega
  have cd : c ≠ d := by simp [c,d, Fin.ext_iff]; omega
  have ad : a ≠ d := by simp [a,d, Fin.ext_iff]; omega
  have yes := (iff_tag X).mpr ⟨hi,hj⟩
  rcases he with he|he
  · obtain ⟨w,hw⟩ := he (tag N X) (tag_valid h hn X) a c d ac cd ad yes
    exact ⟨w,fun Y eq => (iff_tag Y).mp (hw (tag N Y) (tag_valid h hn Y) eq)⟩
  · obtain ⟨w,hw⟩ := he (tag N X) (tag_valid h hn X) a c d ac cd ad yes
    have ha : tag N X a = n+i.val := by
      simp [tag,a,Fin.ext_iff.symm,hi]
    have hc : tag N X c = 5*n+j.val := by
      simp [tag,c,show ¬ n+j.val < n by omega, show n+j.val < 2*n by omega,
        Fin.ext_iff.symm,hj]
    refine ⟨w,fun Y eq => ?_⟩
    obtain ⟨hu,hv,_⟩ := hw (tag N Y) (tag_valid h hn Y) eq
    rw [ha] at hu
    rw [hc] at hv
    exact ⟨members h hn Y i (.inl hu), members h hn Y j (.inr hv)⟩

end WorkerBits

end UnitReporting

-- ===== RandomReport.lean =====
/-!
Randomized reporting lower bound with two-sided error.
For a finite nonempty uniform coin space `Ω`, each valid input is required to
be good on at least half the coins. On every good instance `(ω, x)`, each
genuine distinct-index triple must be certified by some worker state
`E ω w x`, with validity required only across alternative inputs `y` that are
also good for the same coin `ω` and produce the same state. Bad instances may
exhibit arbitrary two-sided error, including false claims colliding with good
states.
-/
noncomputable section UnitRandomReport
namespace RandomReport

open Finset WorkerBits
open scoped Classical

variable {n b T N : ℕ}

private theorem sum_bound (n : ℕ) :
    2^n * n^2 ≤ 4 * ∑ X : Input n, #X^2 := by
  let flip : Input n ≃ Input n :=
    ⟨fun s => sᶜ, fun s => sᶜ, fun s => compl_compl s, fun s => compl_compl s⟩
  have both : ∑ X : Input n, n^2 ≤ ∑ X : Input n, 2 * (#X^2 + #(flip X)^2) := by
    apply sum_le_sum
    intro X _
    have size : #X + #(flip X) = n := by
      change #X + #Xᶜ = n
      rw [card_compl, Fintype.card_fin]
      have sc : #X ≤ n := by simpa using card_le_univ X
      omega
    nlinarith [sq_nonneg ((#X : ℤ) - #(flip X)), congrArg (fun z : ℕ => z^2) size]
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp flip (fun X => #X^2)] at both
  simp only [sum_const, card_univ, Input, Fintype.card_finset,
    Fintype.card_fin, smul_eq_mul] at both
  simp only [Input]
  omega

/-- Append a single success bit `good X` to a `b`-bit code, yielding a `(b + 1)`-bit code. -/
private def withSuccess (good : Input n → Prop) (f : Code n b) : Code n (b + 1) :=
  fun X => ⟨(f X).val + if good X then 2^b else 0, by
    have hlt := (f X).isLt
    rw [pow_succ']
    split_ifs <;> omega⟩

private theorem withSuccess_eq {good : Input n → Prop} {f : Code n b} {X Y : Input n}
    (hx : good X) (eq : withSuccess good f Y = withSuccess good f X) :
    good Y ∧ f Y = f X := by
  have hval : (f Y).val + (if good Y then 2^b else 0) = (f X).val + 2^b := by
    simpa [withSuccess, hx] using congrArg Fin.val eq
  have hy : good Y := by
    by_contra hny
    simp only [hny, ↓reduceIte, add_zero] at hval
    have := (f Y).isLt
    omega
  refine ⟨hy, Fin.ext ?_⟩
  simp only [hy, ↓reduceIte] at hval
  omega

/-- Abstract randomized subset-reporting lower bound with two-sided error on bad instances. -/
theorem reporting {Ω W : Type*} [Fintype Ω] [Nonempty Ω] [Fintype W]
    (hb : 1 ≤ b) (good : Ω → Input n → Prop)
    (hgood : ∀ X : Input n, Fintype.card Ω ≤ 2 * #(univ.filter fun ω => good ω X))
    (f : Ω → W → Code n b)
    (certifies : ∀ ω, ∀ X : Input n, good ω X → ∀ i ∈ X, ∀ j ∈ X,
      ∃ w, ∀ Y : Input n, good ω Y → f ω w Y = f ω w X → i ∈ Y ∧ j ∈ Y) :
    n^2 ≤ 8 * Fintype.card W * (b + 1)^2 := by
  have hb1 : 2 ≤ b + 1 := by omega
  let g : Ω → W → Code n (b + 1) := fun ω w => withSuccess (good ω) (f ω w)
  have hit (ω : Ω) (X : Input n) :
      (if good ω X then #X^2 else 0) ≤ ∑ w : W, #(forced (g ω w) (g ω w X))^2 := by
    by_cases hx : good ω X
    · simp only [hx, ↓reduceIte]
      let S := fun w => forced (g ω w) (g ω w X)
      have sub : X ×ˢ X ⊆ univ.biUnion (fun w => S w ×ˢ S w) := by
        intro z hz
        obtain ⟨hi, hj⟩ := mem_product.mp hz
        obtain ⟨w, hw⟩ := certifies ω X hx _ hi _ hj
        apply mem_biUnion.mpr
        refine ⟨w, mem_univ _, mem_product.mpr ⟨?_, ?_⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _, fun Y eq =>
            let ⟨hy, hfy⟩ := withSuccess_eq hx eq
            (hw Y hy hfy).1⟩
        · exact mem_filter.mpr ⟨mem_univ _, fun Y eq =>
            let ⟨hy, hfy⟩ := withSuccess_eq hx eq
            (hw Y hy hfy).2⟩
      simpa only [S, card_product, sq] using (card_le_card sub).trans card_biUnion_le
    · simp only [hx, ↓reduceIte]
      exact Nat.zero_le _
  have upper : ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0) ≤
      Fintype.card Ω * Fintype.card W * (2^n * (b + 1)^2) := by
    calc ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0)
      _ ≤ ∑ ω : Ω, ∑ X : Input n, ∑ w : W, #(forced (g ω w) (g ω w X))^2 :=
          sum_le_sum fun ω _ => sum_le_sum fun X _ => hit ω X
      _ = ∑ ω : Ω, ∑ w : W, ∑ X : Input n, #(forced (g ω w) (g ω w X))^2 :=
          sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _ω : Ω, ∑ _w : W, (2^n * (b + 1)^2) :=
          sum_le_sum fun ω _ => sum_le_sum fun w _ => capacity hb1 (g ω w)
      _ = Fintype.card Ω * Fintype.card W * (2^n * (b + 1)^2) := by
          simp [mul_assoc]
  have lower : Fintype.card Ω * ∑ X : Input n, #X^2 ≤
      2 * ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0) := by
    rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset (Input n))), mul_sum, mul_sum]
    refine sum_le_sum fun X _ => ?_
    have hfilt : ∑ ω : Ω, (if good ω X then #X^2 else 0) =
        #(univ.filter fun ω => good ω X) * #X^2 := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    rw [hfilt, ← mul_assoc]
    exact Nat.mul_le_mul_right (#X^2) (hgood X)
  have hpos : 0 < Fintype.card Ω * 2^n :=
    Nat.mul_pos Fintype.card_pos (by positivity)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc Fintype.card Ω * 2^n * n^2
    _ = Fintype.card Ω * (2^n * n^2) := by ring
    _ ≤ Fintype.card Ω * (4 * ∑ X : Input n, #X^2) :=
        Nat.mul_le_mul_left _ (sum_bound n)
    _ = 4 * (Fintype.card Ω * ∑ X : Input n, #X^2) := by ring
    _ ≤ 4 * (2 * ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0)) :=
        Nat.mul_le_mul_left 4 lower
    _ = 8 * ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0) := by ring
    _ ≤ 8 * (Fintype.card Ω * Fintype.card W * (2^n * (b + 1)^2)) :=
        Nat.mul_le_mul_left 8 upper
    _ = Fintype.card Ω * 2^n * (8 * Fintype.card W * (b + 1)^2) := by ring

/-- Every valid input `x : Fin N → ℕ` (with `x a < N^4`) is good on at least half of `Ω`. -/
def GoodHalf {Ω : Type*} [Fintype Ω] (good : Ω → (Fin N → ℕ) → Prop) : Prop :=
  ∀ x : Fin N → ℕ, (∀ a, x a < N^4) →
    Fintype.card Ω ≤ 2 * #(univ.filter fun ω => good ω x)

/-- Randomized triple certification with arbitrary two-sided error on bad instances.
On every good instance `(ω, x)`, each genuine distinct-index zero-sum triple is
certified by some worker state `E ω w x`, requiring validity only on alternative
inputs `y` that are also good for the same coin `ω` and share that state. -/
def Certifies {Ω : Type*} (good : Ω → (Fin N → ℕ) → Prop)
    (E : Ω → Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ ω, ∀ x : Fin N → ℕ, (∀ a, x a < N^4) → good ω x →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i + x j + x k) % (N^4) = 0 →
    ∃ w, ∀ y : Fin N → ℕ, (∀ a, y a < N^4) → good ω y → E ω w y = E ω w x →
      (y i + y j + y k) % (N^4) = 0

/-- Position-free randomized value-naming certification with two-sided error on bad instances. -/
def Names {Ω : Type*} (good : Ω → (Fin N → ℕ) → Prop)
    (E : Ω → Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ ω, ∀ x : Fin N → ℕ, (∀ a, x a < N^4) → good ω x →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i + x j + x k) % (N^4) = 0 →
    ∃ w, ∀ y : Fin N → ℕ, (∀ a, y a < N^4) → good ω y → E ω w y = E ω w x →
      (∃ u, y u = x i) ∧ (∃ v, y v = x j) ∧ (∃ r, y r = x k)

private def tag (N : ℕ) (X : Input n) (r : Fin N) : ℕ :=
  if r.val < n then n + r.val + (if ∃ i ∈ X, i.val = r.val then 0 else 16 * n)
  else if r.val < 2 * n then 5 * n + (r.val - n) + (if ∃ i ∈ X, n + i.val = r.val then 0 else 16 * n)
  else if r.val < 4 * n then N^4 - 6 * n - (r.val - 2 * n)
  else 10 * n + (r.val - 4 * n)

private theorem large (h : 4 ≤ N) : 32 * N < N^4 := by
  have hz : 32 < N^3 := lt_of_lt_of_le (by decide : 32 < 4^3) (Nat.pow_le_pow_left h 3)
  rw [show 4 = 3 + 1 by rfl, pow_succ]
  exact Nat.mul_lt_mul_of_pos_right hz (by omega)

private theorem tag_valid (h : 4 ≤ N) (hn : n = N / 4) (X : Input n) (r : Fin N) :
    tag N X r < N^4 := by
  have := large h
  unfold tag
  split_ifs <;> omega

private theorem members (h : 4 ≤ N) (hn : n = N / 4) (Y : Input n) (i : Fin n) :
    ((∃ u, tag N Y u = n + i.val) ∨ (∃ v, tag N Y v = 5 * n + i.val)) → i ∈ Y := by
  have room := large h
  rintro (⟨u, eq⟩ | ⟨u, eq⟩)
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j, hj, _⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j, hj, _⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]

/-- Quartic randomized reporting lower bound for both `Certifies` and `Names`. -/
theorem quartic {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : 4 ≤ N) (hb : 1 ≤ b)
    (good : Ω → (Fin N → ℕ) → Prop) (hgood : GoodHalf good)
    (E : Ω → Fin N × Fin T → (Fin N → ℕ) → Fin (2^b))
    (he : Certifies good E ∨ Names good E) :
    (N / 4)^2 ≤ 8 * (N * T) * (b + 1)^2 := by
  let n := N / 4
  have hn : n = N / 4 := rfl
  let goodX : Ω → Input n → Prop := fun ω X => good ω (tag N X)
  let f : Ω → Fin N × Fin T → Code n b := fun ω w X => E ω w (tag N X)
  have hgoodX : ∀ X : Input n, Fintype.card Ω ≤ 2 * #(univ.filter fun ω => goodX ω X) :=
    fun X => hgood (tag N X) (tag_valid h hn X)
  rw [show N * T = Fintype.card (Fin N × Fin T) by simp]
  apply reporting hb goodX hgoodX f
  intro ω X hx i hi j hj
  let a : Fin N := ⟨i.val, by omega⟩
  let c : Fin N := ⟨n + j.val, by omega⟩
  let d : Fin N := ⟨2 * n + i.val + j.val, by omega⟩
  have iff_tag (Y : Input n) :
      (tag N Y a + tag N Y c + tag N Y d) % (N^4) = 0 ↔ i ∈ Y ∧ j ∈ Y := by
    have ia : (∃ k ∈ Y, k.val = i.val) ↔ i ∈ Y := by simp [Fin.ext_iff.symm]
    have jc : (∃ k ∈ Y, n + k.val = n + j.val) ↔ j ∈ Y := by simp [Fin.ext_iff.symm]
    have ha : tag N Y a = n + i.val + (if i ∈ Y then 0 else 16 * n) := by
      simp only [tag, a, if_pos i.isLt, ia]
    have hc : tag N Y c = 5 * n + (n + j.val - n) + (if j ∈ Y then 0 else 16 * n) := by
      simp only [tag, c, if_neg (show ¬ n + j.val < n by omega),
        if_pos (show n + j.val < 2 * n by omega), jc]
    have hd : tag N Y d = N^4 - 6 * n - (2 * n + i.val + j.val - 2 * n) := by
      simp only [tag, d, if_neg (show ¬ 2 * n + i.val + j.val < n by omega),
        if_neg (show ¬ 2 * n + i.val + j.val < 2 * n by omega),
        if_pos (show 2 * n + i.val + j.val < 4 * n by omega)]
    rw [ha, hc, hd]
    have room := large h
    by_cases s : i ∈ Y <;> by_cases t : j ∈ Y <;> simp only [s, t,
      ↓reduceIte, and_true, and_false, iff_true, iff_false] <;>
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega
  have ac : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
  have cd : c ≠ d := by simp [c, d, Fin.ext_iff]; omega
  have ad : a ≠ d := by simp [a, d, Fin.ext_iff]; omega
  have yes := (iff_tag X).mpr ⟨hi, hj⟩
  rcases he with he | he
  · obtain ⟨w, hw⟩ := he ω (tag N X) (tag_valid h hn X) hx a c d ac cd ad yes
    exact ⟨w, fun Y hy eq => (iff_tag Y).mp (hw (tag N Y) (tag_valid h hn Y) hy eq)⟩
  · obtain ⟨w, hw⟩ := he ω (tag N X) (tag_valid h hn X) hx a c d ac cd ad yes
    have ha : tag N X a = n + i.val := by
      simp [tag, a, Fin.ext_iff.symm, hi]
    have hc : tag N X c = 5 * n + j.val := by
      simp [tag, c, show ¬ n + j.val < n by omega, show n + j.val < 2 * n by omega,
        Fin.ext_iff.symm, hj]
    refine ⟨w, fun Y hy eq => ?_⟩
    obtain ⟨hu, hv, _⟩ := hw (tag N Y) (tag_valid h hn Y) hy eq
    rw [ha] at hu
    rw [hc] at hv
    exact ⟨members h hn Y i (.inl hu), members h hn Y j (.inr hv)⟩

/-- Deterministic `WorkerBits.Certifies` / `WorkerBits.Names` embed directly into the
randomized interface over a singleton coin space. -/
theorem of_deterministic (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b))
    (he : WorkerBits.Certifies E ∨ WorkerBits.Names E) :
    GoodHalf (fun (_ : Unit) (_ : Fin N → ℕ) => True) ∧
      (Certifies (fun (_ : Unit) (_ : Fin N → ℕ) => True) (fun _ => E) ∨
        Names (fun (_ : Unit) (_ : Fin N → ℕ) => True) (fun _ => E)) := by
  refine ⟨fun _ _ => by simp, ?_⟩
  rcases he with h | h
  · left
    intro _ x hx _ i j k hij hjk hik hsum
    obtain ⟨w, hw⟩ := h x hx i j k hij hjk hik hsum
    exact ⟨w, fun y hy _ eq => hw y hy eq⟩
  · right
    intro _ x hx _ i j k hij hjk hik hsum
    obtain ⟨w, hw⟩ := h x hx i j k hij hjk hik hsum
    exact ⟨w, fun y hy _ eq => hw y hy eq⟩

/-- Non-vacuity witness: for `N = 4, T = 1, b = 1` over `Ω = Bool`, there exists a
two-sided-error protocol satisfying `GoodHalf` and `Certifies` in which a bad instance
collides with a good certifying state on every worker while making a false triple claim. -/
theorem nonvacuous_two_sided :
    ∃ (good : Bool → (Fin 4 → ℕ) → Prop)
      (E : Bool → Fin 4 × Fin 1 → (Fin 4 → ℕ) → Fin (2^1)),
      GoodHalf good ∧ Certifies good E ∧
      ∃ ω x y, (∀ a, x a < 4^4) ∧ (∀ a, y a < 4^4) ∧
        good ω x ∧ ¬ good ω y ∧ (∀ w, E ω w y = E ω w x) ∧
        (x 0 + x 1 + x 2) % (4^4) = 0 ∧ (y 0 + y 1 + y 2) % (4^4) ≠ 0 := by
  let good : Bool → (Fin 4 → ℕ) → Prop := fun ω x => ω = decide (x 0 % 2 = 0)
  let trip (r : Fin 4) (x : Fin 4 → ℕ) : Prop :=
    (∑ a ∈ univ.erase r, x a) % (4^4) = 0
  let E : Bool → Fin 4 × Fin 1 → (Fin 4 → ℕ) → Fin (2^1) :=
    fun ω w x => ⟨if good ω x → trip w.1 x then 1 else 0, by split_ifs <;> decide⟩
  refine ⟨good, E, ?_, ?_, ?_⟩
  · intro x _
    refine le_trans (by decide : Fintype.card Bool ≤ 2 * 1) (Nat.mul_le_mul_left 2 ?_)
    refine card_pos.mpr ⟨decide (x 0 % 2 = 0), ?_⟩
    simp [good]
    omega
  · intro ω x _ hx i j k hij hjk hik hsum
    let s : Finset (Fin 4) := {i, j, k}
    have hs : #s = 3 := by
      simp [s, hij, hjk, hik]
    have hne : (univ \ s).Nonempty := by
      rw [← card_pos, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hs]
      decide
    obtain ⟨r, hr⟩ := hne
    have hrs : r ∉ s := (mem_sdiff.mp hr).2
    have heq : univ.erase r = s := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro a ha
        exact mem_erase.mpr ⟨fun h => hrs (h ▸ ha), mem_univ a⟩
      · rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin, hs]
    have herase : ∀ z : Fin 4 → ℕ, ∑ a ∈ univ.erase r, z a = z i + z j + z k := by
      intro z
      rw [heq]
      simp [s, sum_insert, hij, hjk, hik, add_assoc]
    refine ⟨(r, 0), fun y _ hy eq => ?_⟩
    have hval := congrArg Fin.val eq
    have htx : trip r x := by
      dsimp only [trip]
      rw [herase x]
      exact hsum
    have hty : trip r y := by
      simp only [E, hx, hy, htx, true_implies] at hval
      by_contra hny
      simp [hny] at hval
    dsimp only [trip] at hty
    rwa [herase y] at hty
  · refine ⟨true, fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; norm_num
    · intro _; norm_num
    · simp [good]
    · simp [good]
    · intro w
      apply Fin.ext
      have htx : trip w.1 (fun _ => 0) := by simp [trip]
      simp [E, good, htx]
    · decide
    · decide

end RandomReport

end UnitRandomReport

-- ===== DirectTags.lean =====
section UnitDirectTags
/-!
Standalone formalization of the exact hard-input arithmetic embedding from
`sprint/direct-product.md` and `sprint/check_lower.py`.

For `16 ≤ N`, positive parameters `r, t` with `P = t * r` and `2 * P + t ≤ N`,
and any bit vectors `X, Y : Fin P → Bool`, `encode N t r X Y : Fin N → ℕ`
produces `N` pairwise distinct values in `[0, N^4)` (including padding), with
input-independent public rows `q_i` and padding rows, such that every public
row `q_i` has a zero-sum triple modulo `N^4` with arbitrary partners `j, k`
(including index reuse) iff `∃ z : Fin P, z.val / r = i.val ∧ X z = true ∧ Y z = true`,
and every such match comes from `(aIdx z, bIdx z)` in forward or reverse order.
-/

namespace DirectTags

abbrev P (t r : ℕ) : ℕ := t * r

def K (N : ℕ) : ℕ := 4 * N ^ 2

def M (N : ℕ) : ℕ := N ^ 4

def aVal (N : ℕ) (x : Bool) (z : ℕ) : ℕ :=
  (if x then 1 else 7) * K N + z

def bVal (N t r : ℕ) (y : Bool) (z : ℕ) : ℕ :=
  (if y then 3 else 10) * K N + P t r * (z / r) + P t r - 1 - z

def qVal (N t r : ℕ) (i : ℕ) : ℕ :=
  M N - 4 * K N - P t r * i - P t r + 1

def padVal (N : ℕ) (j : ℕ) : ℕ :=
  16 * K N + j

def aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) : Fin N :=
  ⟨z.val, by omega⟩

def bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) : Fin N :=
  ⟨P t r + z.val, by omega⟩

def qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (i : Fin t) : Fin N :=
  ⟨2 * P t r + i.val, by omega⟩

def padIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (j : Fin (N - 2 * P t r - t)) : Fin N :=
  ⟨2 * P t r + t + j.val, by omega⟩

def encode (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) : ℕ :=
  if h1 : u.val < P t r then
    aVal N (X ⟨u.val, h1⟩) u.val
  else if h2 : u.val < 2 * P t r then
    bVal N t r (Y ⟨u.val - P t r, by omega⟩) (u.val - P t r)
  else if u.val < 2 * P t r + t then
    qVal N t r (u.val - 2 * P t r)
  else
    padVal N (u.val - (2 * P t r + t))

theorem encode_aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    encode N t r X Y (aIdx h z) = aVal N (X z) z.val := by
  simp [encode, aIdx, z.isLt]

theorem encode_bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    encode N t r X Y (bIdx h z) = bVal N t r (Y z) z.val := by
  have h1 : ¬ P t r + z.val < P t r := by omega
  have h2 : P t r + z.val < 2 * P t r := by omega
  simp [encode, bIdx, h1, h2]

theorem encode_qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (i : Fin t) :
    encode N t r X Y (qIdx h i) = qVal N t r i.val := by
  have h1 : ¬ 2 * P t r + i.val < P t r := by omega
  have h2 : ¬ 2 * P t r + i.val < 2 * P t r := by omega
  have h3 : 2 * P t r + i.val < 2 * P t r + t := by omega
  simp [encode, qIdx, h1, h2, h3]

theorem encode_padIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (j : Fin (N - 2 * P t r - t)) :
    encode N t r X Y (padIdx h j) = padVal N j.val := by
  have h1 : ¬ 2 * P t r + t + j.val < P t r := by omega
  have h2 : ¬ 2 * P t r + t + j.val < 2 * P t r := by omega
  have h3 : ¬ 2 * P t r + t + j.val < 2 * P t r + t := by omega
  simp [encode, padIdx, h1, h2, h3]

/-! ### Signed representative decomposition -/

private def tag (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) : ℤ :=
  if h1 : u.val < P t r then
    if X ⟨u.val, h1⟩ then 1 else 7
  else if h2 : u.val < 2 * P t r then
    if Y ⟨u.val - P t r, by omega⟩ then 3 else 10
  else if u.val < 2 * P t r + t then
    -4
  else
    16

private def offset (N t r : ℕ) (u : Fin N) : ℤ :=
  if u.val < P t r then
    (u.val : ℤ)
  else if u.val < 2 * P t r then
    (P t r : ℤ) * (((u.val - P t r) / r : ℕ) : ℤ) + (P t r : ℤ) - 1 - ((u.val - P t r : ℕ) : ℤ)
  else if u.val < 2 * P t r + t then
    -((P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) + (P t r : ℤ) - 1)
  else
    ((u.val - (2 * P t r + t) : ℕ) : ℤ)

private def signed (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) : ℤ :=
  tag N t r X Y u * (K N : ℤ) + offset N t r u

private lemma P_pos {t r : ℕ} (ht : 0 < t) (hr : 0 < r) : 0 < P t r :=
  Nat.mul_pos ht hr

private lemma Pt_lt_sq {N t r : ℕ} (ht : 0 < t) (hr : 0 < r) (h : 2 * P t r + t ≤ N) :
    P t r * t < N ^ 2 := by
  have hP : 0 < P t r := P_pos ht hr
  have hPN : P t r < N := by omega
  have htN : t < N := by omega
  nlinarith

private lemma N_sq_ge {N : ℕ} (hN : 16 ≤ N) : 256 ≤ N ^ 2 := by
  nlinarith

private lemma M_ge_256_sq {N : ℕ} (hN : 16 ≤ N) : 256 * N ^ 2 ≤ M N := by
  have hsq : 256 ≤ N ^ 2 := N_sq_ge hN
  have hM : M N = N ^ 2 * N ^ 2 := by unfold M; ring
  nlinarith

private lemma tag_mem (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    tag N t r X Y u = 1 ∨ tag N t r X Y u = 7 ∨ tag N t r X Y u = 3 ∨
      tag N t r X Y u = 10 ∨ tag N t r X Y u = -4 ∨ tag N t r X Y u = 16 := by
  unfold tag
  split_ifs <;> simp

private lemma offset_bounds {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (u : Fin N) :
    -((N : ℤ) ^ 2) < offset N t r u ∧ offset N t r u < (N : ℤ) ^ 2 := by
  have hP : 0 < P t r := P_pos ht hr
  have hPt : P t r * t < N ^ 2 := Pt_lt_sq ht hr h
  unfold offset
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceIte]
    have hlt : u.val < N ^ 2 := by nlinarith
    have hltZ : (u.val : ℤ) < (N : ℤ) ^ 2 := by exact_mod_cast hlt
    omega
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceIte]
      have hz : u.val - P t r < P t r := by omega
      have hdiv : (u.val - P t r) / r < t := (Nat.div_lt_iff_lt_mul hr).mpr hz
      have hbound : P t r * ((u.val - P t r) / r) + P t r ≤ P t r * t := by
        have hstep : (u.val - P t r) / r + 1 ≤ t := hdiv
        nlinarith
      have hmul_nonneg : (0 : ℤ) ≤ (P t r : ℤ) * (((u.val - P t r) / r : ℕ) : ℤ) := by positivity
      have hboundZ : (P t r : ℤ) * (((u.val - P t r) / r : ℕ) : ℤ) + (P t r : ℤ) < (N : ℤ) ^ 2 := by
        exact_mod_cast (lt_of_le_of_lt hbound hPt)
      omega
    · by_cases h3 : u.val < 2 * P t r + t
      · simp only [h1, h2, h3, ↓reduceIte]
        have hi : u.val - 2 * P t r < t := by omega
        have hbound : P t r * (u.val - 2 * P t r) + P t r ≤ P t r * t := by
          have hstep : (u.val - 2 * P t r) + 1 ≤ t := hi
          nlinarith
        have hmul_nonneg : (0 : ℤ) ≤ (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) := by positivity
        have hboundZ : (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) + (P t r : ℤ) < (N : ℤ) ^ 2 := by
          exact_mod_cast (lt_of_le_of_lt hbound hPt)
        omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have hle : u.val - (2 * P t r + t) ≤ u.val := Nat.sub_le _ _
        have hlt : u.val - (2 * P t r + t) < N ^ 2 := by
          have := u.isLt
          nlinarith
        have hltZ : ((u.val - (2 * P t r + t) : ℕ) : ℤ) < (N : ℤ) ^ 2 := by exact_mod_cast hlt
        omega

private lemma encode_eq_signed_of_not_q {N t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (X Y : Fin (P t r) → Bool) (u : Fin N)
    (hq : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val) :
    (encode N t r X Y u : ℤ) = signed N t r X Y u := by
  have hP : 0 < P t r := P_pos ht hr
  unfold encode signed tag offset
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte, ↓reduceIte, aVal]
    cases X ⟨u.val, h1⟩ <;> simp
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, bVal]
      have hz : u.val - P t r < P t r := by omega
      cases Y ⟨u.val - P t r, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h10 : 1 ≤ 10 * K N + P t r * ((u.val - P t r) / r) + P t r := by omega
        have h10' : u.val - P t r ≤ 10 * K N + P t r * ((u.val - P t r) / r) + P t r - 1 := by omega
        rw [Nat.cast_sub h10', Nat.cast_sub h10]
        push_cast
        ring
      · simp only [↓reduceIte]
        have h3 : 1 ≤ 3 * K N + P t r * ((u.val - P t r) / r) + P t r := by omega
        have h3' : u.val - P t r ≤ 3 * K N + P t r * ((u.val - P t r) / r) + P t r - 1 := by omega
        rw [Nat.cast_sub h3', Nat.cast_sub h3]
        push_cast
        ring
    · have h3 : ¬ u.val < 2 * P t r + t := by omega
      simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, padVal]
      push_cast
      ring

private lemma encode_eq_M_add_signed_of_q {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N)
    (hq1 : ¬ u.val < 2 * P t r) (hq2 : u.val < 2 * P t r + t) :
    (encode N t r X Y u : ℤ) = (M N : ℤ) + signed N t r X Y u := by
  have hP : 0 < P t r := P_pos ht hr
  have hPt : P t r * t < N ^ 2 := Pt_lt_sq ht hr h
  have hM : 256 * N ^ 2 ≤ M N := M_ge_256_sq hN
  have h1 : ¬ u.val < P t r := by omega
  have hi : u.val - 2 * P t r < t := by omega
  have hPi : P t r * (u.val - 2 * P t r) + P t r ≤ P t r * t := by
    have : (u.val - 2 * P t r) + 1 ≤ t := hi
    nlinarith
  have hsub : 4 * K N + P t r * (u.val - 2 * P t r) + P t r ≤ M N := by
    unfold K; omega
  unfold encode signed tag offset
  simp only [h1, hq1, hq2, ↓reduceDIte, ↓reduceIte, qVal]
  have hsub1 : 4 * K N ≤ M N := by omega
  have hsub2 : P t r * (u.val - 2 * P t r) ≤ M N - 4 * K N := by omega
  have hsub3 : P t r ≤ M N - 4 * K N - P t r * (u.val - 2 * P t r) := by omega
  rw [Nat.cast_add, Nat.cast_sub hsub3, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
  push_cast
  ring

private lemma signed_bounds {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    -(65 * (N : ℤ) ^ 2) < signed N t r X Y u ∧ signed N t r X Y u < 65 * (N : ℤ) ^ 2 := by
  have ho := offset_bounds hN ht hr h u
  have htmem := tag_mem N t r X Y u
  have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  unfold signed
  rw [hK]
  rcases htmem with htag | htag | htag | htag | htag | htag <;> rw [htag] <;> constructor <;> linarith

theorem encode_lt {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    encode N t r X Y u < N ^ 4 := by
  have hM : 256 * N ^ 2 ≤ M N := M_ge_256_sq hN
  have hs := signed_bounds hN ht hr h X Y u
  by_cases hq : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val
  · have heq := encode_eq_signed_of_not_q ht hr X Y u hq
    have hMZ : 256 * (N : ℤ) ^ 2 ≤ (N : ℤ) ^ 4 := by exact_mod_cast hM
    have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
    have hltZ : (encode N t r X Y u : ℤ) < (N : ℤ) ^ 4 := by linarith
    exact_mod_cast hltZ
  · have hq1 : ¬ u.val < 2 * P t r := by omega
    have hq2 : u.val < 2 * P t r + t := by omega
    have heq := encode_eq_M_add_signed_of_q hN ht hr h X Y u hq1 hq2
    have h1 : ¬ u.val < P t r := by omega
    have htag : tag N t r X Y u = -4 := by
      unfold tag; simp only [h1, hq1, hq2, ↓reduceDIte, ↓reduceIte]
    have hoff : offset N t r u ≤ 0 := by
      unfold offset
      simp only [h1, hq1, hq2, ↓reduceIte]
      have hP : 0 < P t r := P_pos ht hr
      have hmul : (0 : ℤ) ≤ (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) := by positivity
      omega
    have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
    have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
    have hneg : signed N t r X Y u < 0 := by
      unfold signed; rw [htag, hK]; linarith
    have hltZ : (encode N t r X Y u : ℤ) < (N : ℤ) ^ 4 := by
      change (encode N t r X Y u : ℤ) < (M N : ℤ)
      linarith
    exact_mod_cast hltZ

/-! ### Injectivity across all `N` rows (including padding) -/

private lemma div_mod_unique {m a b q₁ q₂ : ℕ}
    (ha : a < m) (hb : b < m) (heq : m * q₁ + a = m * q₂ + b) :
    q₁ = q₂ ∧ a = b := by
  have hm : 0 < m := by omega
  have h1 : (m * q₁ + a) / m = (m * q₂ + b) / m := congrArg (· / m) heq
  have h2 : (m * q₁ + a) % m = (m * q₂ + b) % m := congrArg (· % m) heq
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at h1
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  omega

private lemma signed_eq_imp_tag_offset {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) {u v : Fin N}
    (heq : signed N t r X Y u = signed N t r X Y v) :
    tag N t r X Y u = tag N t r X Y v ∧ offset N t r u = offset N t r v := by
  have hou := offset_bounds hN ht hr h u
  have hov := offset_bounds hN ht hr h v
  have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  have hdiff : (tag N t r X Y u - tag N t r X Y v) * (4 * (N : ℤ) ^ 2) +
      (offset N t r u - offset N t r v) = 0 := by
    unfold signed at heq
    rw [hK] at heq
    linarith
  have htag : tag N t r X Y u = tag N t r X Y v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : tag N t r X Y u - tag N t r X Y v ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ tag N t r X Y u - tag N t r X Y v := by omega
      nlinarith
  refine ⟨htag, ?_⟩
  rw [htag] at hdiff
  linarith

theorem encode_injective {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) :
    Function.Injective (encode N t r X Y) := by
  intro u v heq
  have hP : 0 < P t r := P_pos ht hr
  have hM : 256 * N ^ 2 ≤ M N := M_ge_256_sq hN
  have hMZ : 256 * (N : ℤ) ^ 2 ≤ (M N : ℤ) := by exact_mod_cast hM
  have hsu := signed_bounds hN ht hr h X Y u
  have hsv := signed_bounds hN ht hr h X Y v
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  have heqZ : (encode N t r X Y u : ℤ) = (encode N t r X Y v : ℤ) := congrArg Nat.cast heq
  have hs_eq : signed N t r X Y u = signed N t r X Y v := by
    by_cases hqu : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val <;>
    by_cases hqv : v.val < 2 * P t r ∨ 2 * P t r + t ≤ v.val
    · rw [encode_eq_signed_of_not_q ht hr X Y u hqu,
          encode_eq_signed_of_not_q ht hr X Y v hqv] at heqZ
      exact heqZ
    · have hqv1 : ¬ v.val < 2 * P t r := by omega
      have hqv2 : v.val < 2 * P t r + t := by omega
      rw [encode_eq_signed_of_not_q ht hr X Y u hqu,
          encode_eq_M_add_signed_of_q hN ht hr h X Y v hqv1 hqv2] at heqZ
      linarith
    · have hqu1 : ¬ u.val < 2 * P t r := by omega
      have hqu2 : u.val < 2 * P t r + t := by omega
      rw [encode_eq_M_add_signed_of_q hN ht hr h X Y u hqu1 hqu2,
          encode_eq_signed_of_not_q ht hr X Y v hqv] at heqZ
      linarith
    · have hqu1 : ¬ u.val < 2 * P t r := by omega
      have hqu2 : u.val < 2 * P t r + t := by omega
      have hqv1 : ¬ v.val < 2 * P t r := by omega
      have hqv2 : v.val < 2 * P t r + t := by omega
      rw [encode_eq_M_add_signed_of_q hN ht hr h X Y u hqu1 hqu2,
          encode_eq_M_add_signed_of_q hN ht hr h X Y v hqv1 hqv2] at heqZ
      linarith
  obtain ⟨htag, hoff⟩ := signed_eq_imp_tag_offset hN ht hr h X Y hs_eq
  ext
  unfold tag at htag
  unfold offset at hoff
  by_cases hu1 : u.val < P t r <;> by_cases hv1 : v.val < P t r
  · simp only [hu1, hv1, ↓reduceIte] at hoff
    omega
  · by_cases hv2 : v.val < 2 * P t r
    · simp only [hu1, hv1, hv2, ↓reduceDIte] at htag
      split_ifs at htag <;> omega
    · by_cases hv3 : v.val < 2 * P t r + t
      · simp only [hu1, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
  · by_cases hu2 : u.val < 2 * P t r
    · simp only [hu1, hu2, hv1, ↓reduceDIte] at htag
      split_ifs at htag <;> omega
    · by_cases hu3 : u.val < 2 * P t r + t
      · simp only [hu1, hu2, hu3, hv1, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hu2, hu3, hv1, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
  · by_cases hu2 : u.val < 2 * P t r <;> by_cases hv2 : v.val < 2 * P t r
    · simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hoff
      have hzu : u.val - P t r < P t r := by omega
      have hzv : v.val - P t r < P t r := by omega
      have hnat : P t r * ((u.val - P t r) / r) + (P t r - 1 - (u.val - P t r)) =
                  P t r * ((v.val - P t r) / r) + (P t r - 1 - (v.val - P t r)) := by
        omega
      have ⟨_, hrem⟩ := div_mod_unique (by omega : P t r - 1 - (u.val - P t r) < P t r)
        (by omega : P t r - 1 - (v.val - P t r) < P t r) hnat
      omega
    · by_cases hv3 : v.val < 2 * P t r + t
      · simp only [hu1, hu2, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hu2, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
    · by_cases hu3 : u.val < 2 * P t r + t
      · simp only [hu1, hu2, hu3, hv1, hv2, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hu2, hu3, hv1, hv2, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
    · by_cases hu3 : u.val < 2 * P t r + t <;> by_cases hv3 : v.val < 2 * P t r + t
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceIte] at hoff
        have hmul : (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) =
            (P t r : ℤ) * ((v.val - 2 * P t r : ℕ) : ℤ) := by linarith
        have hPne : (P t r : ℤ) ≠ 0 := by omega
        have heq_sub : ((u.val - 2 * P t r : ℕ) : ℤ) = ((v.val - 2 * P t r : ℕ) : ℤ) :=
          mul_left_cancel₀ hPne hmul
        omega
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceIte] at hoff
        omega

theorem encode_zmod_injective {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) :
    Function.Injective (fun u : Fin N => (encode N t r X Y u : ZMod (N ^ 4))) := by
  intro u v heq
  apply encode_injective hN ht hr h X Y
  have hmod : encode N t r X Y u % N ^ 4 = encode N t r X Y v % N ^ 4 := by
    have := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast] using this
  rwa [Nat.mod_eq_of_lt (encode_lt hN ht hr h X Y u),
       Nat.mod_eq_of_lt (encode_lt hN ht hr h X Y v)] at hmod

/-! ### Exact triple-sum matching modulo `N^4` -/

private lemma M_dvd_encode_sub_signed {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    (M N : ℤ) ∣ (encode N t r X Y u : ℤ) - signed N t r X Y u := by
  by_cases hq : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val
  · rw [encode_eq_signed_of_not_q ht hr X Y u hq, sub_self]
    exact dvd_zero _
  · have hq1 : ¬ u.val < 2 * P t r := by omega
    have hq2 : u.val < 2 * P t r + t := by omega
    rw [encode_eq_M_add_signed_of_q hN ht hr h X Y u hq1 hq2, add_sub_cancel_right]

private lemma triple_mod_eq_zero_iff_signed_zero {N t r : ℕ} (hN : 16 ≤ N)
    (ht : 0 < t) (hr : 0 < r) (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (u v w : Fin N) :
    (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0 ↔
    signed N t r X Y u + signed N t r X Y v + signed N t r X Y w = 0 := by
  have hdvd_diff :
      (M N : ℤ) ∣ (((encode N t r X Y u + encode N t r X Y v + encode N t r X Y w : ℕ) : ℤ) -
        (signed N t r X Y u + signed N t r X Y v + signed N t r X Y w)) := by
    have hu := M_dvd_encode_sub_signed hN ht hr h X Y u
    have hv := M_dvd_encode_sub_signed hN ht hr h X Y v
    have hw := M_dvd_encode_sub_signed hN ht hr h X Y w
    have hsum := dvd_add (dvd_add hu hv) hw
    convert hsum using 1
    push_cast
    ring
  have hdvd_iff :
      (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0 ↔
      (M N : ℤ) ∣ (signed N t r X Y u + signed N t r X Y v + signed N t r X Y w) := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    change M N ∣ encode N t r X Y u + encode N t r X Y v + encode N t r X Y w ↔ _
    rw [← Int.natCast_dvd_natCast]
    constructor
    · intro h1
      have := dvd_sub h1 hdvd_diff
      simpa using this
    · intro h2
      have := dvd_add h2 hdvd_diff
      simpa using this
  rw [hdvd_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hsu := signed_bounds hN ht hr h X Y u
    have hsv := signed_bounds hN ht hr h X Y v
    have hsw := signed_bounds hN ht hr h X Y w
    have hM : 256 * (N : ℤ) ^ 2 ≤ (M N : ℤ) := by exact_mod_cast M_ge_256_sq hN
    have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
    have hc0 : c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : c ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ c := by omega
        nlinarith
    rw [hc, hc0, mul_zero]
  · intro h0
    rw [h0]
    exact dvd_zero _

private lemma signed_triple_zero_iff {N t r : ℕ} (hN : 16 ≤ N)
    (ht : 0 < t) (hr : 0 < r) (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (u v w : Fin N) :
    signed N t r X Y u + signed N t r X Y v + signed N t r X Y w = 0 ↔
    tag N t r X Y u + tag N t r X Y v + tag N t r X Y w = 0 ∧
      offset N t r u + offset N t r v + offset N t r w = 0 := by
  have hou := offset_bounds hN ht hr h u
  have hov := offset_bounds hN ht hr h v
  have how := offset_bounds hN ht hr h w
  have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  unfold signed
  rw [hK]
  constructor
  · intro hsum
    have htag : tag N t r X Y u + tag N t r X Y v + tag N t r X Y w = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : tag N t r X Y u + tag N t r X Y v + tag N t r X Y w ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ tag N t r X Y u + tag N t r X Y v + tag N t r X Y w := by omega
        nlinarith
    refine ⟨htag, ?_⟩
    have : (tag N t r X Y u + tag N t r X Y v + tag N t r X Y w) * (4 * (N : ℤ) ^ 2) +
        (offset N t r u + offset N t r v + offset N t r w) = 0 := by linarith
    rw [htag] at this
    linarith
  · rintro ⟨htag, hoff⟩
    calc
      tag N t r X Y u * (4 * (N : ℤ) ^ 2) + offset N t r u +
          (tag N t r X Y v * (4 * (N : ℤ) ^ 2) + offset N t r v) +
          (tag N t r X Y w * (4 * (N : ℤ) ^ 2) + offset N t r w)
        = (tag N t r X Y u + tag N t r X Y v + tag N t r X Y w) * (4 * (N : ℤ) ^ 2) +
            (offset N t r u + offset N t r v + offset N t r w) := by ring
      _ = 0 := by rw [htag, hoff]; ring

private lemma tag_pair_sum_four {x y : ℤ}
    (hx : x = 1 ∨ x = 7 ∨ x = 3 ∨ x = 10 ∨ x = -4 ∨ x = 16)
    (hy : y = 1 ∨ y = 7 ∨ y = 3 ∨ y = 10 ∨ y = -4 ∨ y = 16)
    (hsum : x + y = 4) :
    (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma tag_sum_zero {a b c : ℤ}
    (ha : a = 1 ∨ a = 7 ∨ a = 3 ∨ a = 10 ∨ a = -4 ∨ a = 16)
    (hb : b = 1 ∨ b = 7 ∨ b = 3 ∨ b = 10 ∨ b = -4 ∨ b = 16)
    (hc : c = 1 ∨ c = 7 ∨ c = 3 ∨ c = 10 ∨ c = -4 ∨ c = 16)
    (hsum : a + b + c = 0) :
    (a = -4 ∧ ((b = 1 ∧ c = 3) ∨ (b = 3 ∧ c = 1))) ∨
    (b = -4 ∧ ((a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1))) ∨
    (c = -4 ∧ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))) := by
  by_cases ha4 : a = -4
  · exact Or.inl ⟨ha4, tag_pair_sum_four hb hc (by omega)⟩
  · by_cases hb4 : b = -4
    · exact Or.inr (Or.inl ⟨hb4, tag_pair_sum_four ha hc (by omega)⟩)
    · by_cases hc4 : c = -4
      · exact Or.inr (Or.inr ⟨hc4, tag_pair_sum_four ha hb (by omega)⟩)
      · have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hb1 : 1 ≤ b := by rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hc1 : 1 ≤ c := by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        omega

private lemma tag_eq_one_imp {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) {u : Fin N} (htag : tag N t r X Y u = 1) :
    ∃ z : Fin (P t r), u = aIdx h z ∧ X z = true := by
  unfold tag at htag
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte] at htag
    refine ⟨⟨u.val, h1⟩, ?_, ?_⟩
    · ext; rfl
    · cases hx : X ⟨u.val, h1⟩
      · simp [hx] at htag
      · rfl
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte] at htag
      split_ifs at htag <;> omega
    · by_cases h3 : u.val < 2 * P t r + t
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega

private lemma tag_eq_three_imp {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) {u : Fin N} (htag : tag N t r X Y u = 3) :
    ∃ z : Fin (P t r), u = bIdx h z ∧ Y z = true := by
  unfold tag at htag
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte] at htag
    split_ifs at htag <;> omega
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte] at htag
      refine ⟨⟨u.val - P t r, by omega⟩, ?_, ?_⟩
      · ext; simp [bIdx]; omega
      · cases hy : Y ⟨u.val - P t r, by omega⟩
        · simp [hy] at htag
        · rfl
    · by_cases h3 : u.val < 2 * P t r + t
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega

private lemma tag_eq_neg_four_imp {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) {u : Fin N} (htag : tag N t r X Y u = -4) :
    ∃ i : Fin t, u = qIdx h i := by
  unfold tag at htag
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte] at htag
    split_ifs at htag
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte] at htag
      split_ifs at htag
    · by_cases h3 : u.val < 2 * P t r + t
      · refine ⟨⟨u.val - 2 * P t r, by omega⟩, ?_⟩
        ext; simp [qIdx]; omega
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega

private lemma offset_aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) :
    offset N t r (aIdx h z) = (z.val : ℤ) := by
  simp [offset, aIdx, z.isLt]

private lemma offset_bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) :
    offset N t r (bIdx h z) =
      (P t r : ℤ) * ((z.val / r : ℕ) : ℤ) + (P t r : ℤ) - 1 - (z.val : ℤ) := by
  have h1 : ¬ P t r + z.val < P t r := by omega
  have h2 : P t r + z.val < 2 * P t r := by omega
  simp [offset, bIdx, h1, h2]

private lemma offset_qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (i : Fin t) :
    offset N t r (qIdx h i) = -((P t r : ℤ) * (i.val : ℤ) + (P t r : ℤ) - 1) := by
  have h1 : ¬ 2 * P t r + i.val < P t r := by omega
  have h2 : ¬ 2 * P t r + i.val < 2 * P t r := by omega
  have h3 : 2 * P t r + i.val < 2 * P t r + t := by omega
  simp [offset, qIdx, h1, h2, h3]

private lemma tag_aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    tag N t r X Y (aIdx h z) = if X z then 1 else 7 := by
  simp [tag, aIdx, z.isLt]

private lemma tag_bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    tag N t r X Y (bIdx h z) = if Y z then 3 else 10 := by
  have h1 : ¬ P t r + z.val < P t r := by omega
  have h2 : P t r + z.val < 2 * P t r := by omega
  simp [tag, bIdx, h1, h2]

private lemma tag_qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (i : Fin t) :
    tag N t r X Y (qIdx h i) = -4 := by
  have h1 : ¬ 2 * P t r + i.val < P t r := by omega
  have h2 : ¬ 2 * P t r + i.val < 2 * P t r := by omega
  have h3 : 2 * P t r + i.val < 2 * P t r + t := by omega
  simp [tag, qIdx, h1, h2, h3]

private lemma offset_match_abq {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (i : Fin t) (z z' : Fin (P t r))
    (hoff : offset N t r (qIdx h i) + offset N t r (aIdx h z) + offset N t r (bIdx h z') = 0) :
    z = z' ∧ z.val / r = i.val := by
  rw [offset_qIdx, offset_aIdx, offset_bIdx] at hoff
  have hnat : P t r * (z'.val / r) + z.val = P t r * i.val + z'.val := by omega
  have ⟨hq, hr⟩ := div_mod_unique z.isLt z'.isLt hnat
  have hzz : z = z' := Fin.ext hr
  exact ⟨hzz, hzz ▸ hq⟩

theorem qIdx_match_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) (j k : Fin N) :
    (encode N t r X Y (qIdx h i) + encode N t r X Y j + encode N t r X Y k) % N ^ 4 = 0 ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true ∧
      ((j = aIdx h z ∧ k = bIdx h z) ∨ (j = bIdx h z ∧ k = aIdx h z)) := by
  rw [triple_mod_eq_zero_iff_signed_zero hN ht hr h, signed_triple_zero_iff hN ht hr h]
  constructor
  · rintro ⟨htag, hoff⟩
    rw [tag_qIdx] at htag
    have hcases : (tag N t r X Y j = 1 ∧ tag N t r X Y k = 3) ∨
        (tag N t r X Y j = 3 ∧ tag N t r X Y k = 1) :=
      tag_pair_sum_four (tag_mem N t r X Y j) (tag_mem N t r X Y k) (by omega)
    rcases hcases with ⟨hj1, hk3⟩ | ⟨hj3, hk1⟩
    · obtain ⟨z, rfl, hX⟩ := tag_eq_one_imp h X Y hj1
      obtain ⟨z', rfl, hY⟩ := tag_eq_three_imp h X Y hk3
      obtain ⟨rfl, hdiv⟩ := offset_match_abq h i z z' hoff
      exact ⟨z, hdiv, hX, hY, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨z', rfl, hY⟩ := tag_eq_three_imp h X Y hj3
      obtain ⟨z, rfl, hX⟩ := tag_eq_one_imp h X Y hk1
      have hoff' : offset N t r (qIdx h i) + offset N t r (aIdx h z) + offset N t r (bIdx h z') = 0 := by
        linarith
      obtain ⟨rfl, hdiv⟩ := offset_match_abq h i z z' hoff'
      exact ⟨z, hdiv, hX, hY, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨z, hdiv, hX, hY, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · refine ⟨?_, ?_⟩
      · rw [tag_qIdx, tag_aIdx, tag_bIdx, hX, hY]; simp
      · rw [offset_qIdx, offset_aIdx, offset_bIdx, hdiv]; ring
    · refine ⟨?_, ?_⟩
      · rw [tag_qIdx, tag_aIdx, tag_bIdx, hX, hY]; simp
      · rw [offset_qIdx, offset_aIdx, offset_bIdx, hdiv]; ring

theorem qIdx_has_match_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) :
    (∃ j k : Fin N,
      (encode N t r X Y (qIdx h i) + encode N t r X Y j + encode N t r X Y k) % N ^ 4 = 0) ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true := by
  constructor
  · rintro ⟨j, k, hm⟩
    obtain ⟨z, hdiv, hX, hY, _⟩ := (qIdx_match_iff hN ht hr h X Y i j k).mp hm
    exact ⟨z, hdiv, hX, hY⟩
  · rintro ⟨z, hdiv, hX, hY⟩
    refine ⟨aIdx h z, bIdx h z, ?_⟩
    exact (qIdx_match_iff hN ht hr h X Y i (aIdx h z) (bIdx h z)).mpr
      ⟨z, hdiv, hX, hY, Or.inl ⟨rfl, rfl⟩⟩

theorem zmod_triple_eq_zero_iff (M a b c : ℕ) :
    ((a : ZMod M) + (b : ZMod M) + (c : ZMod M) = 0) ↔ (a + b + c) % M = 0 := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem qIdx_match_zmod_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) (j k : Fin N) :
    ((encode N t r X Y (qIdx h i) : ZMod (N ^ 4)) +
      (encode N t r X Y j : ZMod (N ^ 4)) +
      (encode N t r X Y k : ZMod (N ^ 4)) = 0) ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true ∧
      ((j = aIdx h z ∧ k = bIdx h z) ∨ (j = bIdx h z ∧ k = aIdx h z)) := by
  rw [zmod_triple_eq_zero_iff]
  exact qIdx_match_iff hN ht hr h X Y i j k

theorem qIdx_has_match_zmod_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) :
    (∃ j k : Fin N,
      (encode N t r X Y (qIdx h i) : ZMod (N ^ 4)) +
      (encode N t r X Y j : ZMod (N ^ 4)) +
      (encode N t r X Y k : ZMod (N ^ 4)) = 0) ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true := by
  simp_rw [zmod_triple_eq_zero_iff]
  exact qIdx_has_match_iff hN ht hr h X Y i

theorem triple_zero_characterization {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u v w : Fin N) :
    (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0 ↔
    ∃ z : Fin (P t r), X z = true ∧ Y z = true ∧
      let q := qIdx h ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩
      ((u = q ∧ ((v = aIdx h z ∧ w = bIdx h z) ∨ (v = bIdx h z ∧ w = aIdx h z))) ∨
       (v = q ∧ ((u = aIdx h z ∧ w = bIdx h z) ∨ (u = bIdx h z ∧ w = aIdx h z))) ∨
       (w = q ∧ ((u = aIdx h z ∧ v = bIdx h z) ∨ (u = bIdx h z ∧ v = aIdx h z)))) := by
  constructor
  · intro hm
    have hs := (triple_mod_eq_zero_iff_signed_zero hN ht hr h X Y u v w).mp hm
    obtain ⟨htag, _⟩ := (signed_triple_zero_iff hN ht hr h X Y u v w).mp hs
    have hcases := tag_sum_zero (tag_mem N t r X Y u) (tag_mem N t r X Y v)
      (tag_mem N t r X Y w) htag
    rcases hcases with ⟨hu, _⟩ | ⟨hv, _⟩ | ⟨hw, _⟩
    · obtain ⟨i, rfl⟩ := tag_eq_neg_four_imp h X Y hu
      obtain ⟨z, hdiv, hX, hY, hpair⟩ := (qIdx_match_iff hN ht hr h X Y i v w).mp hm
      have hi : i = ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := Fin.ext hdiv.symm
      exact ⟨z, hX, hY, Or.inl ⟨by rw [hi], hpair⟩⟩
    · obtain ⟨i, rfl⟩ := tag_eq_neg_four_imp h X Y hv
      have hm' : (encode N t r X Y (qIdx h i) + encode N t r X Y u + encode N t r X Y w) % N ^ 4 = 0 := by
        simpa [add_comm, add_left_comm, add_assoc] using hm
      obtain ⟨z, hdiv, hX, hY, hpair⟩ := (qIdx_match_iff hN ht hr h X Y i u w).mp hm'
      have hi : i = ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := Fin.ext hdiv.symm
      exact ⟨z, hX, hY, Or.inr (Or.inl ⟨by rw [hi], hpair⟩)⟩
    · obtain ⟨i, rfl⟩ := tag_eq_neg_four_imp h X Y hw
      have hm' : (encode N t r X Y (qIdx h i) + encode N t r X Y u + encode N t r X Y v) % N ^ 4 = 0 := by
        simpa [add_comm, add_left_comm, add_assoc] using hm
      obtain ⟨z, hdiv, hX, hY, hpair⟩ := (qIdx_match_iff hN ht hr h X Y i u v).mp hm'
      have hi : i = ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := Fin.ext hdiv.symm
      exact ⟨z, hX, hY, Or.inr (Or.inr ⟨by rw [hi], hpair⟩)⟩
  · rintro ⟨z, hX, hY, hperm⟩
    set i : Fin t := ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩
    rcases hperm with ⟨rfl, hpair⟩ | ⟨rfl, hpair⟩ | ⟨rfl, hpair⟩
    · exact (qIdx_match_iff hN ht hr h X Y i v w).mpr ⟨z, rfl, hX, hY, hpair⟩
    · have hm := (qIdx_match_iff hN ht hr h X Y i u w).mpr ⟨z, rfl, hX, hY, hpair⟩
      simpa [add_comm, add_left_comm, add_assoc] using hm
    · have hm := (qIdx_match_iff hN ht hr h X Y i u v).mpr ⟨z, rfl, hX, hY, hpair⟩
      simpa [add_comm, add_left_comm, add_assoc] using hm

theorem triple_zero_distinct {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) {u v w : Fin N}
    (hm : (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0) :
    u ≠ v ∧ v ≠ w ∧ u ≠ w := by
  obtain ⟨z, _, _, hperm⟩ := (triple_zero_characterization hN ht hr h X Y u v w).mp hm
  have hab : aIdx h z ≠ bIdx h z := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [aIdx, bIdx] at hv
    linarith [P_pos ht hr]
  have haq : aIdx h z ≠ qIdx h ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [aIdx, qIdx] at hv
    linarith [z.isLt, Nat.zero_le (z.val / r)]
  have hbq : bIdx h z ≠ qIdx h ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [bIdx, qIdx] at hv
    linarith [z.isLt, Nat.zero_le (z.val / r)]
  rcases hperm with ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
    ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact ⟨haq.symm, hab, hbq.symm⟩
  · exact ⟨hbq.symm, hab.symm, haq.symm⟩
  · exact ⟨haq, hbq.symm, hab⟩
  · exact ⟨hbq, haq.symm, hab.symm⟩
  · exact ⟨hab, hbq, haq⟩
  · exact ⟨hab.symm, haq, hbq⟩

end DirectTags

end UnitDirectTags

-- ===== Potential.lean =====
section UnitPotential
/-!
The extremal inequality for a greater-than query. The key potential is
D^9 / (A B)^5. We clear denominators so empty rectangles are harmless.
-/
namespace Potential

def cap (n h a b d : ℕ) : Prop :=
  d^9 ≤ 16^n * (100^9)^h * (a*b)^5

variable {n h a b i j d e : ℕ}

theorem small (he : d ≤ a*b) (hs : a*b ≤ 2^n) : cap n h a b d := by
  have ht : (a*b)^4 ≤ 16^n := by
    refine (Nat.pow_le_pow_left hs 4).trans_eq ?_
    rw [← pow_mul, mul_comm n, pow_mul]
    rfl
  have hun : 1 ≤ (100^9)^h := Nat.one_le_pow h _ (by decide)
  calc
    d^9 ≤ (a*b)^9 := Nat.pow_le_pow_left he _
    _ = (a*b)^4 * (a*b)^5 := by ring
    _ ≤ 16^n * (100^9)^h * (a*b)^5 := Nat.mul_le_mul_right _ <|
      ht.trans (Nat.le_mul_of_pos_right _ hun)

theorem zero (n h a b : ℕ) : cap n h a b 0 := by
  unfold cap
  simp

/-- If a parent violates the cap, each of the two rectangles where a
comparison is settled has strictly less than a hundredth of its mass. -/
theorem cross (bad : ¬cap n (h+1) a b d) (child : cap n h i j e)
    (ia : i ≤ a) (jb : j ≤ b) : 100*e < d := by
  apply (Nat.pow_lt_pow_iff_left (n:=9) (by decide)).mp
  have hw : 16^n*(100^9)^h*(i*j)^5 ≤ 16^n*(100^9)^h*(a*b)^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul ia jb) 5)
  apply lt_of_le_of_lt _ (Nat.lt_of_not_ge bad)
  rw [mul_pow, pow_succ (100^9) h]
  refine (Nat.mul_le_mul_left (100^9) (child.trans hw)).trans_eq ?_
  ring

/-- The less balanced side split may be arbitrary. The other split has
relative part sizes at most 2/3. An arithmetic-geometric mean inequality
then loses a constant in the mass allowed on each same-side rectangle. -/
theorem same (bad : ¬cap n h a b d) (child : cap n h i j e)
    (ia : 3*i ≤ 2*a) (jb : j ≤ b) :
    100*e*(a*b) ≤ 49*d*(i*b+a*j) := by
  have hrel : e^9*(a*b)^5 ≤ d^9*(i*j)^5 := by
    refine (Nat.mul_le_mul_right _ child).trans ?_
    rw [mul_assoc, mul_comm ((i*j)^5), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.lt_of_not_ge bad).le
  have area : 3*(i*j) ≤ 2*(a*b) := by
    simpa only [mul_assoc] using Nat.mul_le_mul ia jb
  have amgm : 4*(i*j)*(a*b) ≤ (i*b+a*j)^2 := by
    nlinarith only [sq_nonneg ((i:ℤ)*b-(a:ℤ)*j)]
  have hconst : 100^18 * 2 ≤ 3 * 49^18 * 4^9 := by norm_num
  apply (Nat.pow_le_pow_iff_left (n:=18) (by decide)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  calc
    3 * (100*e*(a*b))^18 = 3*100^18*(a*b)^8*(e^9*(a*b)^5)^2 := by ring
    _ ≤ 3*100^18*(a*b)^8*(d^9*(i*j)^5)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrel _)
    _ = 100^18*d^18*(i*j)^9*(a*b)^8*(3*(i*j)) := by ring
    _ ≤ 100^18*d^18*(i*j)^9*(a*b)^8*(2*(a*b)) := Nat.mul_le_mul_left _ area
    _ = (100^18 * 2)*(d^18*(i*j)^9*(a*b)^9) := by ring
    _ ≤ (3*49^18*4^9)*(d^18*(i*j)^9*(a*b)^9) := Nat.mul_le_mul_right _ hconst
    _ = 3*49^18*d^18*(4*(i*j)*(a*b))^9 := by ring
    _ ≤ 3*49^18*d^18*((i*b+a*j)^2)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left amgm _)
    _ = 3*(49*d*(i*b+a*j))^18 := by ring

theorem combine {a₀ a₁ b₀ b₁ u v w z : ℕ} (ha : a₀+a₁ = a) (hb : b₀+b₁ = b)
    (hpos : 0 < a*b) (h0 : 3*a₀ ≤ 2*a) (h1 : 3*a₁ ≤ 2*a)
    (hd : u+v+w+z = d)
    (hu : cap n (h+1) a₀ b₀ u) (hv : cap n h a₀ b₁ v)
    (hw : cap n h a₁ b₀ w) (hz : cap n (h+1) a₁ b₁ z) : cap n (h+1) a b d := by
  by_contra bad
  have hlow := same bad hu h0 (by omega)
  have hhigh := same bad hz h1 (by omega)
  have hv' := cross bad hv (by omega) (by omega)
  have hw' := cross bad hw (by omega) (by omega)
  have diag : 100*(u+z) ≤ 98*d := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = 100*u*(a*b)+100*z*(a*b) := by ring
      _ ≤ _ := Nat.add_le_add hlow hhigh
      _ = _ := by rw [← ha, ← hb]; ring
  omega

theorem root (hc : cap n h (2^n) (2^n) (3^n)) : n ≤ 256*h := by
  have hrel : 19683^n ≤ 16384^n * (100^9)^h := by
    unfold cap at hc
    rw [← pow_mul, mul_comm n, pow_mul] at hc
    conv_rhs at hc =>
      rw [mul_right_comm, ← mul_pow, ← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    exact hc
  have hbase : 16384^256 * 100^9 ≤ 19683^256 := by decide
  by_contra! hbad
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hbad
  rw [hm] at hrel
  have hg : 16384^(256*h) * (100^9)^h ≤ 19683^(256*h) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hbase _
  have gt := Nat.pow_lt_pow_left (show 16384 < 19683 by decide) (Nat.succ_ne_zero m)
  apply (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left gt
    (show 0 < 19683^(256*h) by positivity)))
  rw [← pow_add]
  rw [show 256*h+m+1 = 256*h+(m+1) by omega] at hrel
  refine hrel.trans ?_
  rw [pow_add, mul_right_comm]
  exact Nat.mul_le_mul_right _ hg

end Potential

end UnitPotential

-- ===== QueryTree.lean =====
section UnitQueryTree
/-!
Deterministic real comparison protocols. Each internal node may use two
arbitrary real-valued functions of the separate private inputs. Both
functions can depend on the entire path from the root.
-/
namespace QueryTree
noncomputable section
open Finset

inductive Tree (X Y Z : Type) : ℕ → Type
  | leaf : Z → Tree X Y Z 0
  | ask {h : ℕ} (f : X → ℝ) (g : Y → ℝ) (yes no : Tree X Y Z h) : Tree X Y Z (h+1)

variable {X Y Z W : Type} {h k : ℕ}

def Tree.run (x : X) (y : Y) : {h : ℕ} → Tree X Y Z h → Z
  | _, .leaf z => z
  | _, .ask f g yes no => if g y ≤ f x then yes.run x y else no.run x y

def Tree.bind (next : Z → Tree X Y W k) :
    {h : ℕ} → Tree X Y Z h → Tree X Y W (k + h)
  | _, .leaf z => next z
  | _, .ask f g yes no => .ask f g (yes.bind next) (no.bind next)

@[simp] theorem Tree.run_bind (t : Tree X Y Z h) (next : Z → Tree X Y W k) (x : X) (y : Y) :
    (t.bind next).run x y = (next (t.run x y)).run x y := by
  induction t with
  | leaf z => rfl
  | ask f g yes no hy hn =>
    simp only [bind, run]
    split <;> assumption

/-- Recover a scalar code by successive comparisons on an interval of length 2^p. -/
theorem search (z : X → Y → ℕ)
    (ht : ∀ t : ℕ, ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x y, t ≤ z x y ↔ g y ≤ f x)
    (p l : ℕ) : ∃ tree : Tree X Y ℕ p, ∀ x y, l ≤ z x y → z x y < l + 2^p →
    tree.run x y = z x y := by
  induction p generalizing l with
  | zero =>
    refine ⟨.leaf l, fun x y hlo hhi => ?_⟩
    simp only [Tree.run, pow_zero] at *
    omega
  | succ p ih =>
    obtain ⟨f, g, hmid⟩ := ht (l + 2^p)
    obtain ⟨hi, hhi⟩ := ih (l + 2^p)
    obtain ⟨lo, hlo⟩ := ih l
    refine ⟨.ask f g hi lo, fun x y ha hb => ?_⟩
    rw [pow_succ] at hb
    simp only [Tree.run, ← hmid]
    split
    · apply hhi <;> omega
    · apply hlo <;> omega

/-- Concatenate a family of scalar protocols. The final answer can be any
function at all of the recovered coordinates. -/
theorem collect {I : Type} [DecidableEq I] (v : I → X → Y → ℕ) (p : ℕ)
    (hv : ∀ i x y, v i x y < 2^p)
    (ht : ∀ i (t : ℕ), ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x y, t ≤ v i x y ↔ g y ≤ f x)
    (s : Finset I) : ∃ tree : Tree X Y (I → ℕ) (#s * p),
      ∀ x y, ∀ i ∈ s, tree.run x y i = v i x y := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [card_empty, Nat.zero_mul]
    exact ⟨.leaf (fun _ : I => 0), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨tail, htail⟩ := ih
    obtain ⟨head, hhead⟩ := search (v i) (ht i) p 0
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    let next (z : ℕ) := tail.bind (fun r => Tree.leaf (Function.update r i z))
    have hz : ∀ z, ∃ u : Tree X Y (I → ℕ) (#s*p),
        ∀ x y, u.run x y = Function.update (tail.run x y) i z := by
      intro z
      have hnext : ∃ u : Tree X Y (I → ℕ) (0+#s*p),
          ∀ x y, u.run x y = Function.update (tail.run x y) i z :=
        ⟨next z, by simp [next, Tree.run]⟩
      rw [Nat.zero_add] at hnext; exact hnext
    choose u hu using hz
    refine ⟨head.bind u, fun x y j hj => ?_⟩
    rw [Tree.run_bind, hu]
    rcases mem_insert.mp hj with rfl | hj
    · rw [Function.update_self]
      exact hhead x y (Nat.zero_le _) (by simpa using hv j x y)
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact htail x y j hj

theorem simulate {I : Type} [Fintype I] (v : I → X → Y → ℕ) (p : ℕ)
    (hv : ∀ i x y, v i x y < 2^p)
    (ht : ∀ i (t : ℕ), ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x y, t ≤ v i x y ↔ g y ≤ f x)
    (out : (I → ℕ) → Prop) : ∃ tree : Tree X Y Prop (Fintype.card I * p),
      ∀ x y, tree.run x y ↔ out (fun i => v i x y) := by
  classical
  obtain ⟨t, h⟩ := collect v p hv ht univ
  have ht' : ∃ tree : Tree X Y Prop (0 + #(univ : Finset I) * p),
      ∀ x y, tree.run x y ↔ out (fun i => v i x y) := by
    refine ⟨t.bind (fun a => Tree.leaf (out a)), fun x y => ?_⟩
    rw [Tree.run_bind, Tree.run, show t.run x y = fun i => v i x y from
      funext fun i => h x y i (mem_univ _)]
  rw [Nat.zero_add, card_univ] at ht'; exact ht'

end
end QueryTree

end UnitQueryTree

-- ===== MedianSplit.lean =====
section UnitMedianSplit
namespace MedianSplit
open Finset

theorem split {α : Type} [DecidableEq α] (A : Finset α) (f : α → ℝ) (hA : 2 ≤ #A) :
    ∃ (A₀ A₁ : Finset α) (w : ℝ),
      Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = A ∧
      3 * #A₀ ≤ 2 * #A ∧ 3 * #A₁ ≤ 2 * #A ∧
      (∀ a ∈ A₀, f a ≤ w) ∧ (∀ a ∈ A₁, w ≤ f a) := by
  have hk : #A / 2 ≤ #A := Nat.div_le_self #A 2
  have hne : (A.powersetCard (#A / 2)).Nonempty :=
    powersetCard_nonempty.mpr hk
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ :=
    exists_min_image (A.powersetCard (#A / 2)) (fun s => ∑ x ∈ s, f x) hne
  rw [mem_powersetCard] at hA₀_mem
  obtain ⟨hA₀_sub, hA₀_card⟩ := hA₀_mem
  have hA₀_ne : A₀.Nonempty := card_pos.mp (by omega)
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := exists_max_image A₀ f hA₀_ne
  refine ⟨A₀, A \ A₀, f a₀, disjoint_sdiff, union_sdiff_of_subset hA₀_sub, ?_, ?_, ha₀_max, ?_⟩
  · omega
  · rw [card_sdiff_of_subset hA₀_sub]
    omega
  · intro b hb
    rw [mem_sdiff] at hb
    obtain ⟨hbA, hbA₀⟩ := hb
    have hb_erase : b ∉ A₀.erase a₀ := fun h => hbA₀ (mem_of_mem_erase h)
    have hs_mem : insert b (A₀.erase a₀) ∈ A.powersetCard (#A / 2) := by
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hbA
        · exact hA₀_sub (mem_of_mem_erase hx')
      · rw [card_insert_of_notMem hb_erase, card_erase_of_mem ha₀_mem]
        omega
    have hle := hA₀_min (insert b (A₀.erase a₀)) hs_mem
    rw [sum_insert hb_erase] at hle
    have hsum : ∑ x ∈ A₀.erase a₀, f x + f a₀ = ∑ x ∈ A₀, f x :=
      sum_erase_add A₀ f ha₀_mem
    linarith

end MedianSplit

end UnitMedianSplit

-- ===== DisjointCounts.lean =====
section UnitDisjointCounts
namespace DisjointCounts

open Finset

variable {n : ℕ}

abbrev Bits (n : ℕ) := Fin n → Bool

def meets (a b : Bits n) : Prop := ∃ i, a i = true ∧ b i = true

noncomputable def disjointPairs (A B : Finset (Bits n)) : Finset (Bits n × Bits n) := by
  classical
  exact (A ×ˢ B).filter (fun z => ¬ meets z.1 z.2)

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

theorem all_count (n : ℕ) : #(disjointPairs (univ : Finset (Bits n)) univ) = 3 ^ n := by
  have hcard : #(disjointPairs (univ : Finset (Bits n)) univ) = #(univ : Finset (Fin n → Fin 3)) := by
    refine Finset.card_nbij'
      (fun z i => if z.1 i then (1 : Fin 3) else if z.2 i then 2 else 0)
      (fun w => (fun i => decide (w i = 1), fun i => decide (w i = 2)))
      ?_ ?_ ?_ ?_
    · intro z _
      exact mem_univ _
    · intro w _
      classical
      simp only [disjointPairs, mem_coe, mem_filter, mem_product, mem_univ, true_and, meets,
        not_exists]
      intro i ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      rw [h1] at h2
      omega
    · intro z hz
      classical
      simp only [disjointPairs, mem_coe, mem_filter, mem_product, mem_univ, true_and, meets,
        not_exists] at hz
      rcases z with ⟨a, b⟩
      ext i
      · cases ha : a i <;> cases hb : b i <;> simp [ha, hb]
      · have hnot := hz i
        cases ha : a i <;> cases hb : b i <;> simp_all
    · intro w _
      funext i
      dsimp only
      generalize w i = x
      fin_cases x <;> rfl
  rw [hcard, Finset.card_univ]
  simp

theorem rectangle (A B : Finset (Bits n)) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ meets a b) :
    #A * #B ≤ 2 ^ n := by
  let f : Bits n × Bits n → Bits n := fun z i => z.1 i || z.2 i
  have hinj : Set.InjOn f (A ×ˢ B : Finset (Bits n × Bits n)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [mem_coe, mem_product] at hz₁ hz₂
    rcases z₁ with ⟨a₁, b₁⟩
    rcases z₂ with ⟨a₂, b₂⟩
    rcases hz₁ with ⟨ha₁, hb₁⟩
    rcases hz₂ with ⟨ha₂, hb₂⟩
    have h12 : ∀ i, ¬ (a₁ i = true ∧ b₂ i = true) := fun i hi => h a₁ ha₁ b₂ hb₂ ⟨i, hi⟩
    have h21 : ∀ i, ¬ (a₂ i = true ∧ b₁ i = true) := fun i hi => h a₂ ha₂ b₁ hb₁ ⟨i, hi⟩
    ext i
    · have hi := congrFun hEq i
      dsimp [f] at hi
      have h12i := h12 i
      have h21i := h21 i
      cases ha1 : a₁ i <;> cases ha2 : a₂ i <;> cases hb1 : b₁ i <;> cases hb2 : b₂ i <;>
        simp_all
    · have hi := congrFun hEq i
      dsimp [f] at hi
      have h12i := h12 i
      have h21i := h21 i
      cases ha1 : a₁ i <;> cases ha2 : a₂ i <;> cases hb1 : b₁ i <;> cases hb2 : b₂ i <;>
        simp_all
  have h1 : #A * #B = #((A ×ˢ B).image f) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product]
  rw [h1]
  calc
    #((A ×ˢ B).image f) ≤ #(univ : Finset (Bits n)) := Finset.card_le_univ _
    _ = Fintype.card (Bits n) := Finset.card_univ
    _ = 2 ^ n := card_bits n

end DisjointCounts

end UnitDisjointCounts

-- ===== SplitCount.lean =====
section UnitSplitCount
namespace SplitCount

open Finset DisjointCounts

private lemma disjointPairs_union_left {n : ℕ} {A₀ A₁ B : Finset (Bits n)}
    (da : Disjoint A₀ A₁) :
    #(disjointPairs A₀ B) + #(disjointPairs A₁ B) = #(disjointPairs (A₀ ∪ A₁) B) := by
  have hdisj : Disjoint (disjointPairs A₀ B) (disjointPairs A₁ B) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [disjointPairs, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp da hz0.1.1 hz1.1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [disjointPairs, mem_union, mem_filter, mem_product]
  tauto

private lemma disjointPairs_union_right {n : ℕ} {A B₀ B₁ : Finset (Bits n)}
    (db : Disjoint B₀ B₁) :
    #(disjointPairs A B₀) + #(disjointPairs A B₁) = #(disjointPairs A (B₀ ∪ B₁)) := by
  have hdisj : Disjoint (disjointPairs A B₀) (disjointPairs A B₁) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [disjointPairs, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp db hz0.1.2 hz1.1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [disjointPairs, mem_union, mem_filter, mem_product]
  tauto

theorem parts {n : ℕ} {A B A₀ A₁ B₀ B₁ : Finset (Bits n)}
    (da : Disjoint A₀ A₁) (ua : A₀ ∪ A₁ = A)
    (db : Disjoint B₀ B₁) (ub : B₀ ∪ B₁ = B) :
    #(disjointPairs A₀ B₀) + #(disjointPairs A₀ B₁) +
      #(disjointPairs A₁ B₀) + #(disjointPairs A₁ B₁) =
      #(disjointPairs A B) := by
  rw [← ua, ← ub, ← disjointPairs_union_left da,
    ← disjointPairs_union_right db, ← disjointPairs_union_right db]
  omega

end SplitCount

end UnitSplitCount

-- ===== GT.lean =====
section UnitGT
/-!
A self-contained deterministic real-comparison lower bound for set
intersection, including fully adaptive queries and ties.
-/
namespace GT
open Finset DisjointCounts QueryTree

variable {n h : ℕ}

def correctOn (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n)) :=
  ∀ a ∈ A, ∀ b ∈ B, tree.run a b ↔ meets a b

theorem count_le (A B : Finset (Bits n)) : #(disjointPairs A B) ≤ #A * #B := by
  classical
  rw [← card_product]
  exact card_filter_le _ _

theorem leaf (P : Prop) (A B : Finset (Bits n))
    (hc : correctOn (Tree.leaf P) A B) : Potential.cap n 0 #A #B #(disjointPairs A B) := by
  classical
  by_cases hp : P
  · have he : disjointPairs A B = ∅ := by
      ext z
      simp only [disjointPairs, mem_filter, mem_product, notMem_empty, iff_false]
      rintro ⟨⟨ha, hb⟩, h⟩
      exact h ((hc z.1 ha z.2 hb).mp hp)
    rw [he, card_empty]
    exact Potential.zero _ _ _ _
  · exact Potential.small (count_le A B) <| rectangle A B fun a ha b hb hh =>
      hp ((hc a ha b hb).mpr hh)

theorem cap (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n))
    (hc : correctOn tree A B) : Potential.cap n h #A #B #(disjointPairs A B) := by
  classical
  induction tree generalizing A B with
  | leaf P => exact leaf P A B hc
  | @ask h f g yes no hy hn =>
    generalize hsize : #A = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m ih =>
      subst m
      by_cases small : #A * #B ≤ 2^n
      · exact Potential.small (count_le A B) small
      have ha : 2 ≤ #A := by
        by_contra! hl
        apply small
        have hb : #B ≤ 2^n := (card_le_univ B).trans_eq (card_bits n)
        simpa using Nat.mul_le_mul (show #A ≤ 1 by omega) hb
      obtain ⟨A₀, A₁, w, da, ua, h0, h1, low, high⟩ := MedianSplit.split A f ha
      let B₀ := B.filter (fun b => g b ≤ w)
      let B₁ := B \ B₀
      have db : Disjoint B₀ B₁ := disjoint_sdiff
      have ub : B₀ ∪ B₁ = B := union_sdiff_of_subset (filter_subset _ _)
      have a0 : A₀ ⊆ A := ua ▸ subset_union_left
      have a1 : A₁ ⊆ A := ua ▸ subset_union_right
      have b0 : B₀ ⊆ B := filter_subset _ _
      have b1 : B₁ ⊆ B := sdiff_subset
      have ca : #A₀ + #A₁ = #A := (card_union_of_disjoint da).symm.trans (congrArg card ua)
      have cb : #B₀ + #B₁ = #B := (card_union_of_disjoint db).symm.trans (congrArg card ub)
      refine Potential.combine ca cb (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge small)) h0 h1 (SplitCount.parts da ua db ub)
        (ih #A₀ (by omega) A₀ B₀ (fun a haa b hbb => hc a (a0 haa) b (b0 hbb)) rfl)
        (hn A₀ B₁ ?_) (hy A₁ B₀ ?_)
        (ih #A₁ (by omega) A₁ B₁ (fun a haa b hbb => hc a (a1 haa) b (b1 hbb)) rfl)
      · intro a haa b hbb
        have ht : ¬ g b ≤ f a := fun hba => (mem_sdiff.mp hbb).2
          (mem_filter.mpr ⟨b1 hbb, hba.trans (low a haa)⟩)
        simpa only [Tree.run, if_neg ht] using hc a (a0 haa) b (b1 hbb)
      · intro a haa b hbb
        have ht : g b ≤ f a := (mem_filter.mp hbb).2.trans (high a haa)
        simpa only [Tree.run, if_pos ht] using hc a (a1 haa) b (b0 hbb)

theorem lower (tree : Tree (Bits n) (Bits n) Prop h)
    (hc : ∀ a b, tree.run a b ↔ meets a b) : n ≤ 256*h := by
  have hcap := cap tree univ univ (fun a _ b _ => hc a b)
  rw [all_count, card_univ, card_bits] at hcap
  exact Potential.root hcap

end GT

end UnitGT

-- ===== RankCode.lean =====
section UnitRankCode
namespace RankCode

open Finset

noncomputable section

theorem code {X : Type} [Fintype X] (y : X → ℝ) (q : ℝ → ℝ) (hq : Monotone q) (p : ℕ)
    (hp : #(univ.image (fun x => q (y x))) ≤ 2^p) :
    ∃ (v : X → ℕ) (r : ℕ → ℝ),
      (∀ x, v x < 2^p) ∧
      (∀ x, r (v x) = q (y x)) ∧
      (∀ t : ℕ, ∃ b : ℝ, ∀ x, t ≤ v x ↔ b ≤ y x) := by
  classical
  let S : Finset ℝ := univ.image (fun x => q (y x))
  let v : X → ℕ := fun x => #(S.filter (fun z => z < q (y x)))
  have hmem : ∀ x, q (y x) ∈ S := fun x => mem_image_of_mem _ (mem_univ x)
  have hstrict : ∀ x₁ x₂, q (y x₁) < q (y x₂) → v x₁ < v x₂ := by
    intro x₁ x₂ hlt
    apply card_lt_card
    rw [ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hlt⟩
    · intro heq
      have h1 : q (y x₁) ∈ S.filter (fun z => z < q (y x₂)) :=
        mem_filter.mpr ⟨hmem x₁, hlt⟩
      rw [← heq, mem_filter] at h1
      exact lt_irrefl _ h1.2
  have hmono : ∀ x₁ x₂, q (y x₁) ≤ q (y x₂) → v x₁ ≤ v x₂ := by
    intro x₁ x₂ hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Nat.le_of_lt (hstrict x₁ x₂ hlt)
    · simp only [v, heq, le_refl]
  have hinj : ∀ x₁ x₂, v x₁ = v x₂ → q (y x₁) = q (y x₂) := by
    intro x₁ x₂ heq
    rcases lt_trichotomy (q (y x₁)) (q (y x₂)) with hlt | h | hgt
    · exact absurd heq (Nat.ne_of_lt (hstrict x₁ x₂ hlt))
    · exact h
    · exact absurd heq.symm (Nat.ne_of_lt (hstrict x₂ x₁ hgt))
  let r : ℕ → ℝ := fun k =>
    if h : ∃ x : X, v x = k then q (y (Classical.choose h)) else 0
  refine ⟨v, r, ?_, ?_, ?_⟩
  · intro x
    have hltS : v x < #S := by
      apply card_lt_card
      rw [ssubset_iff_subset_ne]
      refine ⟨filter_subset _ S, ?_⟩
      intro heq
      have h1 : q (y x) ∈ S := hmem x
      rw [← heq, mem_filter] at h1
      exact lt_irrefl _ h1.2
    exact lt_of_lt_of_le hltS hp
  · intro x
    have hex : ∃ x' : X, v x' = v x := ⟨x, rfl⟩
    simp only [r, dif_pos hex]
    exact hinj (Classical.choose hex) x (Classical.choose_spec hex)
  · intro t
    by_cases huniv : (univ : Finset X).Nonempty
    · let T : Finset X := univ.filter (fun x => t ≤ v x)
      by_cases hT : T.Nonempty
      · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := exists_min_image T y hT
        refine ⟨y x₀, fun x => ⟨fun htx => ?_, fun hy => ?_⟩⟩
        · exact hx₀_min x (mem_filter.mpr ⟨mem_univ x, htx⟩)
        · have hx₀t : t ≤ v x₀ := (mem_filter.mp hx₀_mem).2
          exact le_trans hx₀t (hmono x₀ x (hq hy))
      · obtain ⟨x₁, -, hx₁_max⟩ := exists_max_image univ y huniv
        refine ⟨y x₁ + 1, fun x => ⟨fun htx => ?_, fun hy => ?_⟩⟩
        · exfalso
          exact hT ⟨x, mem_filter.mpr ⟨mem_univ x, htx⟩⟩
        · exfalso
          have hle : y x ≤ y x₁ := hx₁_max x (mem_univ x)
          linarith
    · refine ⟨0, fun x => ?_⟩
      exfalso
      exact huniv ⟨x, mem_univ x⟩

end

end RankCode

end UnitRankCode

-- ===== RatioProtocol.lean =====
/-!
An arbitrary monotone scalar quantizer with at most 2^p attained values
can be simulated by p comparisons on any finite input family. No bit cost
or boundedness assumption is imposed on the private real numbers.
-/
noncomputable section UnitRatioProtocol
namespace RatioProtocol
open Finset QueryTree DisjointCounts

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {n p : ℕ}

/-- A superlevel set is one comparison of two local reals. -/
def Comparable (y : X → Y → ℝ) : Prop :=
  ∀ b : ℝ, ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x z, b ≤ y x z ↔ g z ≤ f x

omit [Fintype X] [Fintype Y] in
theorem ratio (A C : X → ℝ) (B D : Y → ℝ) (h : ∀ x z, 0 < C x + D z) :
    Comparable (fun x z => (A x + B z) / (C x + D z)) := by
  intro b
  refine ⟨fun x => A x - b * C x, fun z => b * D z - B z, fun x z => ?_⟩
  rw [le_div_iff₀ (h x z)]
  constructor <;> intro hh <;> linarith

def Fits (y : X → Y → ℝ) (q : ℝ → ℝ) (p : ℕ) : Prop :=
  #(univ.image (fun z : X × Y => q (y z.1 z.2))) ≤ 2^p

theorem simulate (y : I → X → Y → ℝ) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hc : ∀ i, Comparable (y i)) (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, Fits (y i) (q i) p) :
    ∃ tree : Tree X Y Prop (Fintype.card I * p), ∀ x z,
      tree.run x z ↔ out (fun i => q i (y i x z)) := by
  choose v r hv hr ht using fun i => RankCode.code (fun a : X × Y => y i a.1 a.2)
    (q i) (hq i) p (hp i)
  have hu : ∀ i (t : ℕ), ∃ (f : X → ℝ) (g : Y → ℝ), ∀ x z,
      t ≤ v i (x,z) ↔ g z ≤ f x := by
    intro i t
    obtain ⟨b,hb⟩ := ht i t
    obtain ⟨f,g,hfg⟩ := hc i b
    exact ⟨f,g,fun x z => (hb (x,z)).trans (hfg x z)⟩
  obtain ⟨tree,htr⟩ := QueryTree.simulate (fun i x z => v i (x,z)) p
    (fun i x z => hv i (x,z)) hu (fun a => out (fun i => r i (a i)))
  refine ⟨tree, fun x z => ?_⟩
  simpa only [hr] using htr x z

theorem lower (y : I → Bits n → Bits n → ℝ) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hc : ∀ i, Comparable (y i)) (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, Fits (y i) (q i) p)
    (hs : ∀ a b, out (fun i => q i (y i a b)) ↔ meets a b) :
    n ≤ 256 * (Fintype.card I * p) := by
  obtain ⟨t, ht⟩ := simulate y q out hc hq hp
  exact GT.lower t fun a b => (ht a b).trans (hs a b)

end RatioProtocol

end UnitRatioProtocol

-- ===== Grid.lean =====
section UnitGrid
/-!
# Fixed-Point Grid Lemmas

Elementary truncation error and indicator lemmas for the `R^(-192)` fixed-point grid.
-/

namespace Grid

/-- Fixed-point truncation on the `R ^ (-192)` grid. -/
noncomputable def q (R t : ℝ) : ℝ := (⌊t * R ^ 192⌋ : ℝ) / R ^ 192

/-- Componentwise complex fixed-point truncation on the `R ^ (-192)` grid. -/
noncomputable def qc (R : ℝ) (z : ℂ) : ℂ :=
  (q R z.re : ℂ) + (q R z.im : ℂ) * Complex.I

theorem q_le {R : ℝ} (h : 4 ≤ R) (t : ℝ) : q R t ≤ t := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  unfold q
  rw [div_le_iff₀ hR192]
  exact Int.floor_le (t * R ^ 192)

theorem q_nonneg {R t : ℝ} (h : 4 ≤ R) (ht : 0 ≤ t) : 0 ≤ q R t := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  unfold q
  apply div_nonneg _ hR192.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg ht hR192.le)

theorem q_err {R : ℝ} (h : 4 ≤ R) (t : ℝ) : |q R t - t| ≤ 1 / R ^ 192 := by
  have hR : (0 : ℝ) < R := by linarith
  have hR192 : (0 : ℝ) < R ^ 192 := pow_pos hR 192
  have hle : q R t - t ≤ 0 := sub_nonpos.mpr (q_le h t)
  have hlow : t * R ^ 192 - 1 < (⌊t * R ^ 192⌋ : ℝ) := Int.sub_one_lt_floor (t * R ^ 192)
  have hlower : -(1 / R ^ 192) ≤ q R t - t := by
    unfold q
    have hdiv : (t * R ^ 192 - 1) / R ^ 192 < (⌊t * R ^ 192⌋ : ℝ) / R ^ 192 :=
      div_lt_div_of_pos_right hlow hR192
    have hsimp : (t * R ^ 192 - 1) / R ^ 192 = t - 1 / R ^ 192 := by
      field_simp [hR192.ne']
    linarith
  have hupper : q R t - t ≤ 1 / R ^ 192 := by
    have hpos : (0 : ℝ) ≤ 1 / R ^ 192 := by positivity
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

theorem qc_err {R : ℝ} (h : 4 ≤ R) (z : ℂ) : ‖qc R z - z‖ ≤ 2 / R ^ 192 := by
  have hdecomp :
      qc R z - z =
        ((q R z.re - z.re : ℝ) : ℂ) + ((q R z.im - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [qc]
  rw [hdecomp]
  have hre : |q R z.re - z.re| ≤ 1 / R ^ 192 := q_err h z.re
  have him : |q R z.im - z.im| ≤ 1 / R ^ 192 := q_err h z.im
  calc ‖((q R z.re - z.re : ℝ) : ℂ) + ((q R z.im - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((q R z.re - z.re : ℝ) : ℂ)‖ + ‖((q R z.im - z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |q R z.re - z.re| + |q R z.im - z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / R ^ 192 + 1 / R ^ 192 := add_le_add hre him
    _ = 2 / R ^ 192 := by ring

theorem q_exp_indicator {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L) (x y : ℕ) :
    q R (Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2)) = if x = y then 1 else 0 := by
  subst hR
  have hR192_pos : (0 : ℝ) < ((2 : ℝ) ^ L) ^ 192 := by positivity
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero, one_mul, q]
    have hint : ((2 : ℝ) ^ L) ^ 192 = (((2 ^ L) ^ 192 : ℕ) : ℝ) := by push_cast; rfl
    rw [hint, Int.floor_natCast, Int.cast_natCast]
    exact div_self (by positivity)
  · simp only [hxy, ↓reduceIte, q]
    have hdiff : (1 : ℝ) ≤ ((x : ℝ) - (y : ℝ)) ^ 2 := by
      have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
      have habs : (1 : ℤ) ≤ |(x : ℤ) - (y : ℤ)| := Int.one_le_abs hne
      have hsq : (1 : ℤ) ≤ ((x : ℤ) - (y : ℤ)) ^ 2 := by nlinarith [sq_abs ((x : ℤ) - (y : ℤ))]
      exact_mod_cast hsq
    have harg : -192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 ≤ -(192 * (L : ℝ)) := by
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith
    have hexp_le :
        Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) ≤ Real.exp (-(192 * (L : ℝ))) :=
      Real.exp_le_exp.mpr harg
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hpow_lt : ((2 : ℝ) ^ L) ^ 192 < Real.exp (192 * (L : ℝ)) := by
      have hn : 0 < 192 * L := by omega
      have h1 : (2 : ℝ) ^ (192 * L) < (Real.exp 1) ^ (192 * L) :=
        pow_lt_pow_left₀ h2lt (by norm_num) hn.ne'
      have h2 : ((2 : ℝ) ^ L) ^ 192 = (2 : ℝ) ^ (192 * L) := by
        rw [← pow_mul, Nat.mul_comm]
      have h3 : (Real.exp 1) ^ (192 * L) = Real.exp (192 * (L : ℝ)) := by
        rw [← Real.exp_nat_mul]
        push_cast
        ring_nf
      linarith
    have hprod_lt :
        Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192 < 1 := by
      calc Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192
          ≤ Real.exp (-(192 * (L : ℝ))) * ((2 : ℝ) ^ L) ^ 192 :=
            mul_le_mul_of_nonneg_right hexp_le hR192_pos.le
        _ < Real.exp (-(192 * (L : ℝ))) * Real.exp (192 * (L : ℝ)) :=
            mul_lt_mul_of_pos_left hpow_lt (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod_nonneg :
        0 ≤ Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192 :=
      mul_nonneg (Real.exp_pos _).le hR192_pos.le
    have hfl :
        ⌊Real.exp (-192 * (L : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2) * ((2 : ℝ) ^ L) ^ 192⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hprod_nonneg, hprod_lt⟩
    rw [hfl]
    simp

end Grid

end UnitGrid

-- ===== ExpGrid.lean =====
section UnitExpGrid
/-!
# Fixed-Point Exponential Grid Error Bound

Elementary error bound for evaluating `exp ((D : ℝ) * s)` by iterated fixed-point
multiplication `u (k + 1) ≈ u k * a` where `a ≈ exp sHat` and `sHat ≈ s ≤ 0`.
-/

namespace ExpGrid

/-- `Real.exp` is 1-Lipschitz on `(-∞, 0]`. -/
lemma exp_lipschitz_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  have hle : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := by
    intro u v huv hv
    have hexp_le_one : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
    have hpos : 0 ≤ 1 - Real.exp (u - v) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have h1 : 1 - Real.exp (u - v) ≤ v - u := by
      linarith [Real.add_one_le_exp (u - v)]
    have hfac : Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hfac]
    calc Real.exp v * (1 - Real.exp (u - v))
        ≤ 1 * (1 - Real.exp (u - v)) := mul_le_mul_of_nonneg_right hexp_le_one hpos
      _ = 1 - Real.exp (u - v) := one_mul _
      _ ≤ v - u := h1
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (Real.exp x) (Real.exp y),
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle hxy hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle hyx hx

/-- Inductive error accumulation over `k ≤ D` steps of fixed-point multiplication. -/
lemma iter_bound {D : ℕ} {s a ε : ℝ} (hs : s ≤ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ha : |a - Real.exp s| ≤ 2 * ε)
    {u : ℕ → ℝ} (hu0 : u 0 = 1)
    (hstep : ∀ k < D, |u (k + 1) - u k * a| ≤ ε) :
    ∀ k ≤ D, |u k - Real.exp ((k : ℝ) * s)| ≤ 3 * (k : ℝ) * ε := by
  intro k hk
  induction k with
  | zero =>
    simp [hu0]
  | succ k ih =>
    have hkD : k < D := Nat.lt_of_succ_le hk
    have ihk := ih (Nat.le_of_lt hkD)
    have hdecomp :
        u (k + 1) - Real.exp (((k + 1 : ℕ) : ℝ) * s) =
          (u (k + 1) - u k * a) +
          (u k - Real.exp ((k : ℝ) * s)) * a +
          Real.exp ((k : ℝ) * s) * (a - Real.exp s) := by
      have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * s) = Real.exp ((k : ℝ) * s) * Real.exp s := by
        rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      rw [hexp]
      ring
    have h1 : |u (k + 1) - u k * a| ≤ ε := hstep k hkD
    have h2 : |(u k - Real.exp ((k : ℝ) * s)) * a| ≤ 3 * (k : ℝ) * ε := by
      rw [abs_mul, abs_of_nonneg ha0]
      calc |u k - Real.exp ((k : ℝ) * s)| * a
          ≤ |u k - Real.exp ((k : ℝ) * s)| * 1 :=
            mul_le_mul_of_nonneg_left ha1 (abs_nonneg _)
        _ = |u k - Real.exp ((k : ℝ) * s)| := mul_one _
        _ ≤ 3 * (k : ℝ) * ε := ihk
    have h3 : |Real.exp ((k : ℝ) * s) * (a - Real.exp s)| ≤ 2 * ε := by
      have hks : (k : ℝ) * s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hs
      have hexp_le : Real.exp ((k : ℝ) * s) ≤ 1 := Real.exp_le_one_iff.mpr hks
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp ((k : ℝ) * s) * |a - Real.exp s|
          ≤ 1 * |a - Real.exp s| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = |a - Real.exp s| := one_mul _
        _ ≤ 2 * ε := ha
    rw [hdecomp]
    calc |(u (k + 1) - u k * a) + (u k - Real.exp ((k : ℝ) * s)) * a +
            Real.exp ((k : ℝ) * s) * (a - Real.exp s)|
        ≤ |(u (k + 1) - u k * a) + (u k - Real.exp ((k : ℝ) * s)) * a| +
          |Real.exp ((k : ℝ) * s) * (a - Real.exp s)| := abs_add_le _ _
      _ ≤ |u (k + 1) - u k * a| + |(u k - Real.exp ((k : ℝ) * s)) * a| +
          |Real.exp ((k : ℝ) * s) * (a - Real.exp s)| :=
            add_le_add_right (abs_add_le _ _) _
      _ ≤ 3 * (((k + 1 : ℕ) : ℝ)) * ε := by
            push_cast
            linarith

/-- Error bound for fixed-point evaluation of `Real.exp ((D : ℝ) * s)` after `D` steps. -/
theorem bound {R s sHat a : ℝ} {D : ℕ} {u : ℕ → ℝ}
    (hR : (4 : ℝ) ≤ R)
    (hD : (D : ℝ) ≤ R ^ 2)
    (hs : s ≤ 0)
    (hsHat : sHat ≤ 0)
    (hdiff : |sHat - s| ≤ 1 / R ^ 192)
    (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (ha : |a - Real.exp sHat| ≤ 1 / R ^ 192)
    (hu0 : u 0 = 1)
    (hstep : ∀ k < D, |u (k + 1) - u k * a| ≤ 1 / R ^ 192) :
    |u D - Real.exp ((D : ℝ) * s)| ≤ R ^ 3 / R ^ 192 := by
  have hRpos : (0 : ℝ) < R := by linarith
  have hε : 0 ≤ 1 / R ^ 192 := by positivity
  have ha_exp : |a - Real.exp s| ≤ 2 * (1 / R ^ 192) := by
    have hlip : |Real.exp sHat - Real.exp s| ≤ |sHat - s| :=
      exp_lipschitz_nonpos hsHat hs
    have htri : |a - Real.exp s| ≤ |a - Real.exp sHat| + |Real.exp sHat - Real.exp s| := by
      have : a - Real.exp s = (a - Real.exp sHat) + (Real.exp sHat - Real.exp s) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hiter : |u D - Real.exp ((D : ℝ) * s)| ≤ 3 * (D : ℝ) * (1 / R ^ 192) :=
    iter_bound hs ha0 ha1 ha_exp hu0 hstep D le_rfl
  have h3D : 3 * (D : ℝ) ≤ R ^ 3 := by
    have hR2 : 0 ≤ R ^ 2 := by positivity
    calc 3 * (D : ℝ)
        ≤ 3 * R ^ 2 := by linarith
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hR2
      _ = R ^ 3 := by ring
  calc |u D - Real.exp ((D : ℝ) * s)|
      ≤ 3 * (D : ℝ) * (1 / R ^ 192) := hiter
    _ ≤ R ^ 3 * (1 / R ^ 192) := mul_le_mul_of_nonneg_right h3D hε
    _ = R ^ 3 / R ^ 192 := by ring

end ExpGrid

end UnitExpGrid

-- ===== Match3.lean =====
/-!
Exact Match3 counting by two character transforms. Every modulus is allowed,
including composite ones. Indices are ordered and may be reused.
The robustness lemma takes as hypotheses absolute error bounds for the two
transforms. It does not assume a particular implementation of softmax.
-/
noncomputable section UnitMatch3
open Finset AddChar ZMod
namespace Match3
variable {N M : ℕ} [NeZero M]

def count (x : Fin N → ZMod M) (i : Fin N) : ℕ :=
  ∑ j, ∑ k, if x i + x j + x k = 0 then 1 else 0

def spectrum (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  ∑ j, stdAddChar (x j * r)

def readout (b : ZMod M → ℂ) (a : ZMod M) : ℂ :=
  (∑ r, stdAddChar (a * r) * b r) / (M : ℂ)

omit [NeZero M] in
theorem count_pos (x : Fin N → ZMod M) (i : Fin N) :
    0 < count x i ↔ ∃ j k, x i + x j + x k = 0 := by
  simp only [count, sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ,
    true_and]
  simp [Nat.pos_iff_ne_zero]

theorem character_sum (a : ZMod M) :
    ∑ r, stdAddChar (a * r) = if a = 0 then (M : ℂ) else 0 := by
  by_cases h : a = 0
  · simp [h, map_zero_eq_one, ZMod.card]
  · rw [if_neg h]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M h)

theorem character_norm (a : ZMod M) : ‖stdAddChar a‖ = 1 :=
  Circle.norm_coe (toCircle a)

/-- The positive sign in both transforms selects the negative pair sum. -/
theorem exact_count (x : Fin N → ZMod M) (i : Fin N) :
    readout (fun r => (spectrum x r)^2) (x i) = (count x i : ℂ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [readout, div_eq_iff hm]
  unfold spectrum count
  push_cast
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [← map_add_eq_mul, ← add_mul, ← add_assoc, character_sum]
  rw [add_right_comm (x i) (x k) (x j)]
  split <;> simp

theorem spectrum_bound (x : Fin N → ZMod M) (r : ZMod M) :
    ‖spectrum x r‖ ≤ (N : ℝ) := by
  unfold spectrum
  simpa only [character_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using norm_sum_le univ (fun j => stdAddChar (x j * r))

theorem readout_stable {b c : ZMod M → ℂ} (a : ZMod M) (δ : ℝ)
    (h : ∀ r, ‖b r - c r‖ ≤ δ) : ‖readout b a - readout c a‖ ≤ δ := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  unfold readout
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod M, δ := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul, character_norm, one_mul]
      exact h r
    _ = _ := by simp [ZMod.card]

theorem square_stable {a b : ℂ} {B ε : ℝ} (hb : ‖b‖ ≤ B)
    (he : ‖a - b‖ ≤ ε) : ‖a^2 - b^2‖ ≤ ε * (2 * B + ε) := by
  rw [sq_sub_sq, norm_mul]
  have hv : ‖a + b‖ ≤ 2 * B + ε := by
    linarith [norm_sub_norm_le a b, norm_add_le a b]
  rw [mul_comm ε]
  exact mul_le_mul hv he (norm_nonneg _) (le_trans (norm_nonneg _) hv)

/-- A single simultaneous error budget for all input lists of length N.
A is the first transform's approximate output. B includes any local squaring
error. Y is the approximate second transform at one original input. -/
theorem total_error (x : Fin N → ZMod M) (i : Fin N)
    (A B : ZMod M → ℂ) (Y : ℂ) (ε δ η : ℝ)
    (h₁ : ∀ r, ‖A r - spectrum x r‖ ≤ ε)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ δ)
    (h₃ : ‖Y - readout B (x i)‖ ≤ η) :
    ‖Y - (count x i : ℂ)‖ ≤ η + (δ + ε * (2 * N + ε)) := by
  rw [← exact_count]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (readout B (x i)) _).trans
    (add_le_add h₃ (readout_stable _ _ ?_))
  intro r
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((A r)^2) _).trans
    (add_le_add (h₂ r) (square_stable (spectrum_bound x r) (h₁ r)))

omit [NeZero M] in
theorem threshold (x : Fin N → ZMod M) (i : Fin N) (Y : ℂ)
    (h : ‖Y - (count x i : ℂ)‖ < (1 : ℝ) / 2) :
    1 / 2 < Y.re ↔ ∃ j k, x i + x j + x k = 0 := by
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  rw [Complex.sub_re, Complex.natCast_re] at hr
  rw [← count_pos x i]
  constructor
  · intro hY
    by_contra! ha
    have h0 : count x i = 0 := by omega
    rw [h0, Nat.cast_zero] at hr
    linarith
  · intro hpos
    have h1 : (1 : ℝ) ≤ (count x i : ℝ) := by exact_mod_cast hpos
    linarith

end Match3

end UnitMatch3

-- ===== PhaseBounds.lean =====
section UnitPhaseBounds
/-!
# Coefficient Estimates for the Fourier Kernel Argument

Defines the generalized binomial series coefficients `coeff w k`, bounds their norms by
`Nat.choose (A + k) k ≤ 2 ^ (A + k)` whenever `‖w‖ ≤ A`, expands
`∑ k ∈ Finset.range (K + 1), coeff w k * (1 - y) ^ k` into monomials `monomial w K h * y ^ h`,
and bounds `∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤ 2 ^ (A + 2 * K + 1)`.
-/

namespace PhaseBounds

open Finset

/-- Generalized binomial coefficients `(w)(w+1)⋯(w+k-1) / k!`. -/
noncomputable def coeff (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => coeff w k * ((k : ℂ) + w) / ((k : ℂ) + 1)

/-- Explicit coefficient of `y ^ h` in `∑ k ∈ range (K + 1), coeff w k * (1 - y) ^ k`. -/
noncomputable def monomial (w : ℂ) (K h : ℕ) : ℂ :=
  (-1 : ℂ) ^ h * ∑ k ∈ Finset.range (K + 1), coeff w k * (Nat.choose k h : ℂ)

private lemma choose_le_two_pow (n k : ℕ) : Nat.choose n k ≤ 2 ^ n := by
  by_cases hk : k < n + 1
  · calc
      Nat.choose n k ≤ ∑ i ∈ Finset.range (n + 1), Nat.choose n i :=
        Finset.single_le_sum (f := fun i => Nat.choose n i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hk)
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Binomial upper bound `‖coeff w k‖ ≤ choose (A + k) k` when `‖w‖ ≤ A`. -/
theorem coeff_norm_le_choose (w : ℂ) (A : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) (k : ℕ) :
    ‖coeff w k‖ ≤ (Nat.choose (A + k) k : ℝ) := by
  induction k with
  | zero =>
    simp [coeff]
  | succ k ih =>
    rw [coeff, norm_div, norm_mul]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnorm_den : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast
      ring
    rw [hnorm_den, div_le_iff₀ hk1_pos]
    have hnorm_num : ‖(k : ℂ) + w‖ ≤ (A + k + 1 : ℝ) := by
      calc
        ‖(k : ℂ) + w‖ ≤ ‖(k : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ = (k : ℝ) + ‖w‖ := by rw [Complex.norm_natCast]
        _ ≤ (k : ℝ) + (A : ℝ) := by linarith
        _ ≤ (A + k + 1 : ℝ) := by linarith
    have hmul :
        ‖coeff w k‖ * ‖(k : ℂ) + w‖ ≤ (Nat.choose (A + k) k : ℝ) * (A + k + 1 : ℝ) :=
      mul_le_mul ih hnorm_num (norm_nonneg _) (Nat.cast_nonneg _)
    have hchoose_nat :
        Nat.choose (A + k) k * (A + k + 1) = Nat.choose (A + (k + 1)) (k + 1) * (k + 1) := by
      have h := Nat.succ_mul_choose_eq (A + k) k
      have h' : A + (k + 1) = A + k + 1 := by omega
      rw [h']
      linarith
    have hchoose :
        (Nat.choose (A + k) k : ℝ) * (A + k + 1 : ℝ) =
          (Nat.choose (A + (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hchoose_nat
    linarith

/-- Exponential upper bound `‖coeff w k‖ ≤ 2 ^ (A + k)` when `‖w‖ ≤ A`. -/
theorem coeff_bound (w : ℂ) (A : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) (k : ℕ) :
    ‖coeff w k‖ ≤ (2 : ℝ) ^ (A + k) := by
  calc
    ‖coeff w k‖ ≤ (Nat.choose (A + k) k : ℝ) := coeff_norm_le_choose w A hw k
    _ ≤ ((2 ^ (A + k) : ℕ) : ℝ) := by exact_mod_cast choose_le_two_pow (A + k) k
    _ = (2 : ℝ) ^ (A + k) := by push_cast; rfl

/-- Polynomial expansion of `∑ k ≤ K, coeff w k * (1 - y) ^ k` into monomials in `y`. -/
theorem poly_expansion (w y : ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), coeff w k * (1 - y) ^ k =
      ∑ h ∈ Finset.range (K + 1), monomial w K h * y ^ h := by
  have hterm : ∀ k ∈ Finset.range (K + 1),
      coeff w k * (1 - y) ^ k =
        ∑ h ∈ Finset.range (K + 1),
          coeff w k * (Nat.choose k h : ℂ) * (-1 : ℂ) ^ h * y ^ h := by
    intro k hk
    have hk_le : k + 1 ≤ K + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hpow :
        (1 - y) ^ k =
          ∑ h ∈ Finset.range (k + 1), (Nat.choose k h : ℂ) * (-1 : ℂ) ^ h * y ^ h := by
      rw [show (1 - y : ℂ) = (-y) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [one_pow, mul_one, show (-y : ℂ) = (-1 : ℂ) * y by ring, mul_pow]
      ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_subset (Finset.range_mono hk_le) ?_ |>.trans ?_
    · intro h _ hnot
      have hlt : k < h := by
        have := Finset.mem_range.not.mp hnot
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    · refine Finset.sum_congr rfl fun h _ => ?_
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [monomial, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma sum_two_pow_mul_two_pow_le (A K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ (A + k) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by
  induction K with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, add_zero, pow_zero, mul_one, mul_zero]
    rw [pow_succ]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ A := by positivity
    linarith
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by positivity
    have hterm : (2 : ℝ) ^ (A + (K + 1)) * (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ (A + 2 * K + 1) := by
      rw [← pow_add, show A + (K + 1) + (K + 1) = (A + 2 * K + 1) + 1 by omega, pow_succ]
      ring
    have hrhs : (2 : ℝ) ^ (A + 2 * (K + 1) + 1) = 4 * (2 : ℝ) ^ (A + 2 * K + 1) := by
      rw [show A + 2 * (K + 1) + 1 = (A + 2 * K + 1) + 2 by omega, pow_add]
      norm_num
      ring
    linarith

/-- Sum of norms of the monomial coefficients is bounded by `2 ^ (A + 2 * K + 1)`. -/
theorem monomial_norm_sum_le (w : ℂ) (A K : ℕ) (hw : ‖w‖ ≤ (A : ℝ)) :
    ∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤ (2 : ℝ) ^ (A + 2 * K + 1) := by
  have h1 :
      ∑ h ∈ Finset.range (K + 1), ‖monomial w K h‖ ≤
        ∑ h ∈ Finset.range (K + 1),
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) := by
    refine Finset.sum_le_sum fun h _ => ?_
    rw [monomial, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      ‖∑ k ∈ Finset.range (K + 1), coeff w k * (Nat.choose k h : ℂ)‖ ≤
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k * (Nat.choose k h : ℂ)‖ :=
        norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_natCast]
  have h2 :
      ∑ h ∈ Finset.range (K + 1),
          ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (Nat.choose k h : ℝ) =
        ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (2 : ℝ) ^ k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hk_le : k + 1 ≤ K + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hsum_nat : ∑ h ∈ Finset.range (K + 1), Nat.choose k h = 2 ^ k := by
      rw [← Nat.sum_range_choose k]
      symm
      refine Finset.sum_subset (Finset.range_mono hk_le) ?_
      intro h _ hnot
      have hlt : k < h := by
        have := Finset.mem_range.not.mp hnot
        omega
      exact Nat.choose_eq_zero_of_lt hlt
    exact_mod_cast hsum_nat
  have h3 :
      ∑ k ∈ Finset.range (K + 1), ‖coeff w k‖ * (2 : ℝ) ^ k ≤
        ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ (A + k) * (2 : ℝ) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_right (coeff_bound w A hw k) (by positivity)
  exact le_trans h1 (h2 ▸ le_trans h3 (sum_two_pow_mul_two_pow_le A K))

end PhaseBounds

end UnitPhaseBounds

-- ===== BinaryPhase.lean =====
section UnitBinaryPhase
/-!
# Elementary Binary Phase Lemma

For natural numbers `L, M, a, b` with `0 < M` and `a < 2 ^ L`, the binary phase sum
`∑ t ∈ Finset.range L, bit a t * ((2 ^ t * b) % M)`
is:
1. equal to the least-significant-digit recursive form `binaryPhaseRec L M a b`,
2. congruent to `a * b` modulo `M`,
3. bounded above by `L * (M - 1) ≤ L * M` (and strictly `< L * M` when `0 < L`), and
4. yields the corresponding identity under the standard additive character `ZMod.stdAddChar`.
-/

namespace BinaryPhase

/-- The `t`-th binary digit (`0` or `1`) of a natural number `a`. -/
def bit (a t : ℕ) : ℕ :=
  (a / 2 ^ t) % 2

/-- Sum of reduced binary phase terms `bit a t * ((2 ^ t * b) % M)` for `t < L`. -/
def binaryPhaseSum (L M a b : ℕ) : ℕ :=
  ∑ t ∈ Finset.range L, bit a t * ((2 ^ t * b) % M)

/-- Equivalent least-significant-digit recursive form using `a % 2`, `a / 2`, and `2 * b`. -/
def binaryPhaseRec : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | L + 1, M, a, b => (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b)

lemma bit_zero (a : ℕ) : bit a 0 = a % 2 := by
  simp [bit]

lemma bit_succ (a t : ℕ) : bit a (t + 1) = bit (a / 2) t := by
  simp [bit, pow_succ', Nat.div_div_eq_div_mul]

lemma bit_le_one (a t : ℕ) : bit a t ≤ 1 := by
  have h : bit a t < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The `Finset.range` binary phase sum agrees with the least-significant-digit recursion. -/
theorem binaryPhaseSum_eq_rec (L M a b : ℕ) :
    binaryPhaseSum L M a b = binaryPhaseRec L M a b := by
  induction L generalizing a b with
  | zero =>
    simp [binaryPhaseSum, binaryPhaseRec]
  | succ L ih =>
    rw [binaryPhaseSum, Finset.sum_range_succ', binaryPhaseRec]
    have hsum :
        (∑ t ∈ Finset.range L, bit a (t + 1) * ((2 ^ (t + 1) * b) % M)) =
          binaryPhaseSum L M (a / 2) (2 * b) := by
      unfold binaryPhaseSum
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [bit_succ]
      have hpow : 2 ^ (t + 1) * b = 2 ^ t * (2 * b) := by ring
      rw [hpow]
    rw [hsum, bit_zero, pow_zero, one_mul, add_comm, ih]

/-- Modular congruence for the recursive binary phase sum. -/
theorem binaryPhaseRec_modEq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseRec L M a b ≡ a * b [MOD M] := by
  induction L generalizing a b with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp [binaryPhaseRec, Nat.ModEq]
  | succ L ih =>
    have ha' : a / 2 < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using ha
    have hrec : binaryPhaseRec L M (a / 2) (2 * b) ≡ (a / 2) * (2 * b) [MOD M] :=
      ih ha'
    have hlsb : (a % 2) * (b % M) ≡ (a % 2) * b [MOD M] :=
      Nat.ModEq.mul_left (a % 2) (Nat.mod_modEq b M)
    have hadd :
        (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b) ≡
          (a % 2) * b + (a / 2) * (2 * b) [MOD M] :=
      hlsb.add hrec
    have hab : (a % 2) * b + (a / 2) * (2 * b) = a * b := by
      have hdiv : a % 2 + 2 * (a / 2) = a := Nat.mod_add_div a 2
      calc
        (a % 2) * b + (a / 2) * (2 * b) = (a % 2 + 2 * (a / 2)) * b := by ring
        _ = a * b := by rw [hdiv]
    simpa [binaryPhaseRec, hab] using hadd

/-- Modular congruence for the `Finset.range` binary phase sum. -/
theorem binaryPhaseSum_modEq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] := by
  rw [binaryPhaseSum_eq_rec]
  exact binaryPhaseRec_modEq ha

/-- Explicit remainder form of the modular congruence. -/
theorem binaryPhaseSum_mod_eq {L M a b : ℕ} (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b % M = (a * b) % M :=
  binaryPhaseSum_modEq ha

/-- Sharp upper bound `≤ L * (M - 1)` for the recursive binary phase sum when `0 < M`. -/
theorem binaryPhaseRec_le_mul_sub_one {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseRec L M a b ≤ L * (M - 1) := by
  induction L generalizing a b with
  | zero =>
    simp [binaryPhaseRec]
  | succ L ih =>
    have hbit : a % 2 ≤ 1 := by
      have h : a % 2 < 2 := Nat.mod_lt a (by decide)
      omega
    have hmod : b % M ≤ M - 1 := by
      have h : b % M < M := Nat.mod_lt b hM
      omega
    have hterm : (a % 2) * (b % M) ≤ M - 1 := by
      calc
        (a % 2) * (b % M) ≤ 1 * (M - 1) := Nat.mul_le_mul hbit hmod
        _ = M - 1 := one_mul _
    have hrec : binaryPhaseRec L M (a / 2) (2 * b) ≤ L * (M - 1) := ih
    calc
      binaryPhaseRec (L + 1) M a b
          = (a % 2) * (b % M) + binaryPhaseRec L M (a / 2) (2 * b) := rfl
      _ ≤ (M - 1) + L * (M - 1) := Nat.add_le_add hterm hrec
      _ = (L + 1) * (M - 1) := by ring

/-- Sharp upper bound `≤ L * (M - 1)` for the `Finset.range` binary phase sum when `0 < M`. -/
theorem binaryPhaseSum_le_mul_sub_one {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseSum L M a b ≤ L * (M - 1) := by
  rw [binaryPhaseSum_eq_rec]
  exact binaryPhaseRec_le_mul_sub_one hM

/-- Weak upper bound `≤ L * M` for all `L` when `0 < M`. -/
theorem binaryPhaseSum_le {L M a b : ℕ} (hM : 0 < M) :
    binaryPhaseSum L M a b ≤ L * M := by
  calc
    binaryPhaseSum L M a b ≤ L * (M - 1) := binaryPhaseSum_le_mul_sub_one hM
    _ ≤ L * M := Nat.mul_le_mul_left L (Nat.sub_le M 1)

/-- Strict upper bound `< L * M` whenever `0 < L` and `0 < M`. -/
theorem binaryPhaseSum_lt {L M a b : ℕ} (hL : 0 < L) (hM : 0 < M) :
    binaryPhaseSum L M a b < L * M := by
  have h1 : binaryPhaseSum L M a b ≤ L * (M - 1) := binaryPhaseSum_le_mul_sub_one hM
  have h2 : M - 1 < M := Nat.sub_lt hM (by decide)
  have h3 : L * (M - 1) < L * M := Nat.mul_lt_mul_of_pos_left h2 hL
  exact lt_of_le_of_lt h1 h3

/-- Combined binary phase lemma (weak bound `≤ L * M`, valid for all `L ≥ 0`). -/
theorem binaryPhaseSum_spec {L M a b : ℕ} (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] ∧ binaryPhaseSum L M a b ≤ L * M :=
  ⟨binaryPhaseSum_modEq ha, binaryPhaseSum_le hM⟩

/-- Combined binary phase lemma (strict bound `< L * M`, for `0 < L`). -/
theorem binaryPhaseSum_spec_strict {L M a b : ℕ} (hL : 0 < L) (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseSum L M a b ≡ a * b [MOD M] ∧ binaryPhaseSum L M a b < L * M :=
  ⟨binaryPhaseSum_modEq ha, binaryPhaseSum_lt hL hM⟩

/-- Combined binary phase lemma in recursive least-significant-digit form. -/
theorem binaryPhaseRec_spec {L M a b : ℕ} (hM : 0 < M) (ha : a < 2 ^ L) :
    binaryPhaseRec L M a b ≡ a * b [MOD M] ∧ binaryPhaseRec L M a b ≤ L * M := by
  rw [← binaryPhaseSum_eq_rec]
  exact binaryPhaseSum_spec hM ha

/-- Equality in `ZMod M` induced by the binary phase congruence. -/
theorem binaryPhaseSum_natCast_zmod {L M a b : ℕ} (ha : a < 2 ^ L) :
    (binaryPhaseSum L M a b : ZMod M) = (a : ZMod M) * (b : ZMod M) := by
  have hmod : binaryPhaseSum L M a b ≡ a * b [MOD M] := binaryPhaseSum_modEq ha
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ M).2 hmod

/-- The binary phase sum evaluates to the same `ZMod.stdAddChar` phase as `a * b`. -/
theorem stdAddChar_binaryPhaseSum {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    ZMod.stdAddChar (N := M) (binaryPhaseSum L M a b : ZMod M) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [binaryPhaseSum_natCast_zmod ha]

private lemma addChar_map_sum_range {A R : Type*} [AddCommMonoid A] [CommMonoid R]
    (ψ : AddChar A R) (n : ℕ) (f : ℕ → A) :
    ψ (∑ t ∈ Finset.range n, f t) = ∏ t ∈ Finset.range n, ψ (f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, AddChar.map_add_eq_mul, ih]

/-- Product-of-characters form of the binary phase decomposition on `ZMod M`. -/
theorem prod_stdAddChar_binaryPhase {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    (∏ t ∈ Finset.range L,
        ZMod.stdAddChar (N := M) ((bit a t * ((2 ^ t * b) % M) : ℕ) : ZMod M)) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [← addChar_map_sum_range]
  have hcast :
      (∑ t ∈ Finset.range L, ((bit a t * ((2 ^ t * b) % M) : ℕ) : ZMod M)) =
        (binaryPhaseSum L M a b : ZMod M) := by
    simp [binaryPhaseSum]
  rw [hcast, stdAddChar_binaryPhaseSum ha]

/-- Bit-exponentiated product form of the binary phase decomposition on `ZMod M`. -/
theorem prod_stdAddChar_pow_bit {L M a b : ℕ} [NeZero M] (ha : a < 2 ^ L) :
    (∏ t ∈ Finset.range L,
        (ZMod.stdAddChar (N := M) (((2 ^ t * b) % M : ℕ) : ZMod M)) ^ (bit a t)) =
      ZMod.stdAddChar (N := M) ((a : ZMod M) * (b : ZMod M)) := by
  rw [← prod_stdAddChar_binaryPhase ha]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]

end BinaryPhase

end UnitBinaryPhase

-- ===== PhaseApprox.lean =====
/-!
A real exponential sum approximates the complex phase on a dot product
whose two arguments have L bits. Only real scores are used in attention.
The proof uses a finite polynomial and a derivative estimate on [0, 1/4].
-/
noncomputable section UnitPhaseApprox
open Finset Complex PhaseBounds
namespace PhaseApprox

def partialSum (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ range (K+1), coeff w k * (1 - cexp (-(s:ℂ)))^k

def residual (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  cexp (-w * s) * partialSum w K s

def remainder (w : ℂ) (K : ℕ) (s : ℝ) : ℂ :=
  -cexp (-w * s) * ((K:ℂ) + w) * coeff w K * (1 - cexp (-(s:ℂ)))^K

lemma coeff_step (w : ℂ) (k : ℕ) :
    coeff w (k+1) * ((k:ℂ)+1) = coeff w k * ((k:ℂ)+w) := by
  have h : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [coeff, div_mul_cancel₀ _ h]

/-- Multiplication by exp(-ws) makes all but the last terms telescope. -/
theorem residual_derivative (w : ℂ) (K : ℕ) (s : ℝ) :
    HasDerivAt (residual w K) (remainder w K s) s := by
  have hi : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) s := by
    simpa using (hasDerivAt_id' s).ofReal_comp
  have he := (hi.const_mul (-w)).cexp
  have hy := (hi.neg.cexp).const_sub (1:ℂ)
  induction K with
  | zero =>
    unfold residual
    simpa [residual, partialSum, remainder, coeff, mul_neg] using he
  | succ k ih =>
    have ht := he.mul (((hy.pow (k+1)).const_mul (coeff w (k+1))))
    have hh := ih.add ht
    have hf : residual w (k+1) =
        residual w k + (fun x : ℝ => cexp (-w * x)) *
        (fun x : ℝ => coeff w (k+1) * (1 - cexp (-(x:ℂ)))^(k+1)) := by
      funext t
      simp only [residual, partialSum, sum_range_succ _ (k+1), mul_add,
        Pi.add_apply, Pi.mul_apply]
    rw [hf]
    convert hh using 1
    simp only [remainder, Pi.pow_apply, Pi.neg_apply, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
    linear_combination
      -(cexp (-w * s) * (1 - cexp (-(s:ℂ)))^k) * (coeff_step w k)

lemma at_zero (w : ℂ) (K : ℕ) : residual w K 0 = 1 := by
  induction K with
  | zero => simp [residual, partialSum, coeff]
  | succ K ih =>
    simpa [residual, partialSum, sum_range_succ _ (K+1)] using ih

lemma exp_norm (w : ℂ) (hw : w.re = 0) (s : ℝ) :
    ‖cexp (-w * s)‖ = 1 := by simp [Complex.norm_exp, hw]

lemma step_norm {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖1 - cexp (-(s:ℂ))‖ ≤ (1:ℝ)/4 := by
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-s)]

theorem remainder_bound (w : ℂ) (A K : ℕ) (hw : w.re = 0) (ha : ‖w‖ ≤ (A:ℝ))
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖remainder w K s‖ ≤ ((K:ℝ) + A) * 2^(A+K) * (1/4:ℝ)^K := by
  simp only [remainder, norm_mul, norm_neg, exp_norm w hw, one_mul, norm_pow]
  have hk : ‖(K:ℂ) + w‖ ≤ (K:ℝ)+A := by
    simpa using (norm_add_le (K:ℂ) w).trans (add_le_add le_rfl ha)
  gcongr
  · exact coeff_bound w A ha K
  · exact step_norm hs ht

theorem approximation (w : ℂ) (A K : ℕ) (hw : w.re = 0) (ha : ‖w‖ ≤ (A:ℝ))
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/4) :
    ‖partialSum w K s - cexp (w*s)‖ ≤
      ((K:ℝ) + A) * 2^(A+K) * (1/4:ℝ)^K * (1/4) := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := residual w K) (f' := remainder w K)
    (fun x _ => (residual_derivative w K x).hasDerivWithinAt)
    (fun x hx => remainder_bound w A K hw ha hx.1 hx.2)
    (convex_Icc (0:ℝ) (1/4)) (Set.left_mem_Icc.mpr (by norm_num)) (show s ∈ Set.Icc _ _ from ⟨hs,ht⟩)
  rw [at_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs] at hb
  have he : residual w K s - 1 = cexp (-w * s) * (partialSum w K s - cexp (w*s)) := by
    rw [residual, mul_sub, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  rw [he, norm_mul, exp_norm w hw, one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))

end PhaseApprox

end UnitPhaseApprox

-- ===== PhaseKernel.lean =====
/-!
Uniform approximation of a modular character by O(L) real exponentials.
Each score uses a dot product of L binary digits and L reduced residues.
-/
noncomputable section UnitPhaseKernel
open Finset Complex PhaseBounds PhaseApprox BinaryPhase
namespace PhaseKernel

def rate (L : ℕ) : ℂ := (8 : ℂ) * Real.pi * L * I

def angle (L M a b : ℕ) : ℝ :=
  (binaryPhaseSum L M a b : ℝ) / (4 * L * M)

def weight (L h : ℕ) : ℂ := monomial (rate L) (48 * L) h

def kernel (L M a b : ℕ) : ℂ :=
  ∑ h ∈ range (48 * L + 1), weight L h * (Real.exp (-h * angle L M a b) : ℂ)

lemma rate_re (L : ℕ) : (rate L).re = 0 := by simp [rate]

lemma rate_bound (L : ℕ) : ‖rate L‖ ≤ ((32*L : ℕ) : ℝ) := by
  simp only [rate, norm_mul, norm_I, mul_one, norm_natCast, norm_real,
    Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α:=ℝ) L)]

theorem weight_budget (L : ℕ) :
    ∑ h ∈ range (48 * L + 1), ‖weight L h‖ ≤ (2:ℝ)^(128 * L + 1) := by
  have hh := monomial_norm_sum_le (rate L) (32*L) (48*L) (rate_bound L)
  rwa [show 32*L + 2*(48*L) + 1 = 128*L+1 by omega] at hh

lemma angle_range {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (a b : ℕ) :
    0 ≤ angle L M a b ∧ angle L M a b ≤ 1/4 := by
  unfold angle
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (binaryPhaseSum L M a b : ℝ) ≤ (L:ℝ)*M := by
    exact_mod_cast (binaryPhaseSum_le (L:=L) (a:=a) (b:=b) hM)
  linarith

theorem kernel_eq (L M a b : ℕ) :
    kernel L M a b = partialSum (rate L) (48*L) (angle L M a b) := by
  unfold kernel partialSum weight
  rw [poly_expansion]
  refine sum_congr rfl fun h _ => ?_
  rw [ofReal_exp, ← Complex.exp_nat_mul]
  push_cast
  rw [neg_mul, mul_neg]

theorem phase_eq {L M a b : ℕ} [NeZero M] (hL : 0 < L) (ha : a < 2^L) :
    cexp (rate L * angle L M a b) =
      ZMod.stdAddChar ((a : ZMod M) * (b : ZMod M)) := by
  rw [← stdAddChar_binaryPhaseSum ha, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  unfold rate angle
  push_cast
  congr 1
  field_simp
  ring

lemma bound_arithmetic {L : ℕ} (hL : 0 < L) :
    (((48*L:ℕ):ℝ) + ((32*L:ℕ):ℝ)) * 2^(32*L+48*L) *
        (1/4:ℝ)^(48*L) * (1/4) ≤ 1 / (2:ℝ)^(10*L) := by
  have hp : (L:ℝ) ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hp' : (20:ℝ) * L ≤ 2^(6*L) := by
    have hh : (20:ℝ) ≤ 2^(5*L) := calc
      (20:ℝ) ≤ 2^5 := by norm_num
      _ ≤ 2^(5*L) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show 6*L = 5*L + L by omega, pow_add]
    exact mul_le_mul hh hp (by positivity) (by positivity)
  rw [div_pow, one_pow, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  push_cast
  field_simp
  rw [show 2*(48*L) = 6*L + (32*L+48*L) + 10*L by omega]
  have hmul := mul_le_mul_of_nonneg_right hp' (show (0:ℝ) ≤ 2^(32*L+48*L) * 2^(10*L) by positivity)
  simp only [pow_add] at hmul ⊢
  linarith

/-- Uniform bound, with no primality or power-of-two assumption on M. -/
theorem kernel_error {L M a b : ℕ} [NeZero M] (hL : 0 < L) (ha : a < 2^L) :
    ‖kernel L M a b - ZMod.stdAddChar ((a : ZMod M) * (b : ZMod M))‖ ≤
      1 / (2:ℝ)^(10*L) := by
  rw [kernel_eq, ← phase_eq hL ha]
  have hh := angle_range hL (NeZero.pos M) a b
  exact (approximation _ (32*L) (48*L) (rate_re L) (rate_bound L) hh.1 hh.2).trans
    (bound_arithmetic hL)

end PhaseKernel

end UnitPhaseKernel

-- ===== HeadError.lean =====
section UnitHeadError
/-!
# Head Combination Error Estimate

Elementary triangle-inequality estimate for approximating a weighted sum
`∑ h ∈ Finset.range (48 * L + 1), w h * u h` by `∑ h ∈ Finset.range (48 * L + 1), w' h * u' h`,
where `R = (2 : ℝ) ^ L` with `2 ≤ L`.
-/

namespace HeadError

open Finset

lemma four_le_two_pow {L : ℕ} (hL : 2 ≤ L) : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
  calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL

lemma card_le_pow_five {L : ℕ} (hL : 2 ≤ L) :
    ((48 * L + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ L) ^ 5 := by
  have h1 : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have h2 : (64 : ℝ) ≤ (2 : ℝ) ^ (3 * L) := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * L) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : ((48 * L + 1 : ℕ) : ℝ) ≤ 64 * (L : ℝ) := by
    have hL' : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    push_cast
    linarith
  have h4 : (2 : ℝ) ^ (4 * L) ≤ ((2 : ℝ) ^ L) ^ 5 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc ((48 * L + 1 : ℕ) : ℝ)
      ≤ 64 * (L : ℝ) := h3
    _ ≤ (2 : ℝ) ^ (3 * L) * (2 : ℝ) ^ L :=
        mul_le_mul h2 h1 (Nat.cast_nonneg L) (by positivity)
    _ = (2 : ℝ) ^ (4 * L) := by
        rw [← pow_add, show 3 * L + L = 4 * L by omega]
    _ ≤ ((2 : ℝ) ^ L) ^ 5 := h4

lemma mul_sub_mul_norm_le (w w' u u' : ℂ) :
    ‖w' * u' - w * u‖ ≤ ‖w‖ * ‖u' - u‖ + ‖w' - w‖ * ‖u‖ + ‖w' - w‖ * ‖u' - u‖ := by
  have h : w' * u' - w * u = w * (u' - u) + (w' - w) * u + (w' - w) * (u' - u) := by ring
  rw [h]
  calc ‖w * (u' - u) + (w' - w) * u + (w' - w) * (u' - u)‖
      ≤ ‖w * (u' - u) + (w' - w) * u‖ + ‖(w' - w) * (u' - u)‖ := norm_add_le _ _
    _ ≤ ‖w * (u' - u)‖ + ‖(w' - w) * u‖ + ‖(w' - w) * (u' - u)‖ :=
        add_le_add_right (norm_add_le _ _) _
    _ = ‖w‖ * ‖u' - u‖ + ‖w' - w‖ * ‖u‖ + ‖w' - w‖ * ‖u' - u‖ := by simp only [norm_mul]

/-- Stronger error bound `1 / R ^ 41` for the weighted sum approximation. -/
theorem head_error_strong {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ 1 / R ^ 190)
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ 1 / R ^ 170) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 41 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  have hcard : ((48 * L + 1 : ℕ) : ℝ) ≤ R ^ 5 := hR.symm ▸ card_le_pow_five hL
  have hsum :
      ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
        (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤
        (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) +
        ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) +
        ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) := by
    rw [← sum_sub_distrib]
    calc ‖∑ h ∈ range (48 * L + 1), (w' h * u' h - w h * u h)‖
        ≤ ∑ h ∈ range (48 * L + 1), ‖w' h * u' h - w h * u h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ range (48 * L + 1),
            (‖w h‖ * (1 / R ^ 170) + (1 / R ^ 190) * R ^ 5 +
              (1 / R ^ 190) * (1 / R ^ 170)) := by
          refine sum_le_sum fun h hh => ?_
          calc ‖w' h * u' h - w h * u h‖
              ≤ ‖w h‖ * ‖u' h - u h‖ + ‖w' h - w h‖ * ‖u h‖ +
                  ‖w' h - w h‖ * ‖u' h - u h‖ := mul_sub_mul_norm_le _ _ _ _
            _ ≤ ‖w h‖ * (1 / R ^ 170) + (1 / R ^ 190) * R ^ 5 +
                  (1 / R ^ 190) * (1 / R ^ 170) := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_left (hdu h hh) (norm_nonneg _)
                · exact mul_le_mul (hdw h hh) (hu h hh) (norm_nonneg _) (by positivity)
                · exact mul_le_mul (hdw h hh) (hdu h hh) (norm_nonneg _) (by positivity)
      _ = (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) +
          ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) +
          ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) := by
          simp only [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
          ring
  have ht1 : (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170) ≤ 2 / R ^ 42 := by
    have hpow : (2 : ℝ) ^ (128 * L + 1) = 2 * R ^ 128 := by
      rw [hR, pow_succ, ← pow_mul, mul_comm L 128, mul_comm]
    calc (∑ h ∈ range (48 * L + 1), ‖w h‖) * (1 / R ^ 170)
        ≤ (2 : ℝ) ^ (128 * L + 1) * (1 / R ^ 170) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 2 * R ^ 128 * (1 / R ^ 170) := by rw [hpow]
      _ = 2 / R ^ 42 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
  have ht2 : ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5) ≤ 1 / R ^ 42 := by
    calc ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * R ^ 5)
        ≤ R ^ 5 * ((1 / R ^ 190) * R ^ 5) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / R ^ 180 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
      _ ≤ 1 / R ^ 42 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num))
  have ht3 : ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170)) ≤ 1 / R ^ 42 := by
    calc ((48 * L + 1 : ℕ) : ℝ) * ((1 / R ^ 190) * (1 / R ^ 170))
        ≤ R ^ 5 * ((1 / R ^ 190) * (1 / R ^ 170)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 / R ^ 355 := by
          have : R ≠ 0 := hRpos.ne'
          field_simp
      _ ≤ 1 / R ^ 42 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num))
  calc ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
        (∑ h ∈ range (48 * L + 1), w h * u h)‖
      ≤ 2 / R ^ 42 + 1 / R ^ 42 + 1 / R ^ 42 :=
        hsum.trans (add_le_add (add_le_add ht1 ht2) ht3)
    _ = 4 / R ^ 42 := by ring
    _ ≤ R / R ^ 42 := div_le_div_of_nonneg_right hR4 (by positivity)
    _ = 1 / R ^ 41 := by
        have : R ≠ 0 := hRpos.ne'
        field_simp

/-- Main total error bound `1 / R ^ 24` for the weighted sum over `0 .. 48 * L`. -/
theorem head_error {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ 1 / R ^ 190)
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ 1 / R ^ 170) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 24 := by
  have hR4 : (4 : ℝ) ≤ R := hR.symm ▸ four_le_two_pow hL
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hRpos : (0 : ℝ) < R := by linarith
  exact (head_error_strong hL hR w w' u u' hw hu hdw hdu).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR1 (by norm_num)))

/-- Equivalent formulation using negative integer powers `R ^ (-190 : ℤ)` and `R ^ (-170 : ℤ)`. -/
theorem head_error_zpow {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : R = (2 : ℝ) ^ L)
    (w w' u u' : ℕ → ℂ)
    (hw : ∑ h ∈ range (48 * L + 1), ‖w h‖ ≤ (2 : ℝ) ^ (128 * L + 1))
    (hu : ∀ h ∈ range (48 * L + 1), ‖u h‖ ≤ R ^ 5)
    (hdw : ∀ h ∈ range (48 * L + 1), ‖w' h - w h‖ ≤ R ^ (-190 : ℤ))
    (hdu : ∀ h ∈ range (48 * L + 1), ‖u' h - u h‖ ≤ R ^ (-170 : ℤ)) :
    ‖(∑ h ∈ range (48 * L + 1), w' h * u' h) -
      (∑ h ∈ range (48 * L + 1), w h * u h)‖ ≤ 1 / R ^ 24 := by
  refine head_error hL hR w w' u u' hw hu (fun h hh => ?_) (fun h hh => ?_)
  · have h := hdw h hh
    rwa [show (-190 : ℤ) = -((190 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_one_div] at h
  · have h := hdu h hh
    rwa [show (-170 : ℤ) = -((170 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_one_div] at h

end HeadError

end UnitHeadError

-- ===== SoftmaxSums.lean =====
section UnitSoftmaxSums
/-!
# Softmax Unnormalized Sum Recovery via Reference Positions

Consider `N` positions split into:
* active positions `j ∈ active` with logit `t j ≤ 0` and value `v j`, and
* `b > 0` reference positions with logit `0`, value `0`, and reference indicator `1`,
  satisfying `b ≥ N / 3`.

The softmax partition function is `Z = b + ∑ j ∈ active, exp (t j)`. A softmax head returning
the value coordinate `u = (∑ j ∈ active, exp (t j) * v j) / Z` and the reference-indicator
coordinate `a = b / Z` satisfies:
1. `b * u / a = ∑ j ∈ active, exp (t j) * v j` (exact unnormalized sum recovery),
2. `1 / 3 ≤ a ≤ 1`, and
3. a perturbation stability bound on `b * u' / a' - b * u / a` for perturbed `(u', a')`.
-/

namespace SoftmaxSums

section Definitions

variable {ι : Type*}

/-- The desired unnormalized weighted sum over active positions: `∑ j ∈ active, exp (t j) * v j`. -/
noncomputable def unnormSum (active : Finset ι) (t v : ι → ℝ) : ℝ :=
  ∑ j ∈ active, Real.exp (t j) * v j

/-- The total softmax weight of active positions: `∑ j ∈ active, exp (t j)`. -/
noncomputable def activeWeight (active : Finset ι) (t : ι → ℝ) : ℝ :=
  ∑ j ∈ active, Real.exp (t j)

/-- The softmax partition function `Z = b + ∑ j ∈ active, exp (t j)`. -/
noncomputable def partitionFn (active : Finset ι) (t : ι → ℝ) (b : ℝ) : ℝ :=
  b + activeWeight active t

/-- The softmax value coordinate `u = (∑ j ∈ active, exp (t j) * v j) / Z`. -/
noncomputable def softmaxValue (active : Finset ι) (t v : ι → ℝ) (b : ℝ) : ℝ :=
  unnormSum active t v / partitionFn active t b

/-- The softmax reference-indicator coordinate `a = b / Z`. -/
noncomputable def softmaxRef (active : Finset ι) (t : ι → ℝ) (b : ℝ) : ℝ :=
  b / partitionFn active t b

end Definitions

section BasicBounds

variable {ι : Type*}

lemma activeWeight_nonneg (active : Finset ι) (t : ι → ℝ) :
    0 ≤ activeWeight active t :=
  Finset.sum_nonneg fun j _ => le_of_lt (Real.exp_pos (t j))

lemma activeWeight_le_card {active : Finset ι} {t : ι → ℝ}
    (ht : ∀ j ∈ active, t j ≤ 0) :
    activeWeight active t ≤ (active.card : ℝ) := by
  calc
    activeWeight active t = ∑ j ∈ active, Real.exp (t j) := rfl
    _ ≤ ∑ _j ∈ active, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact Real.exp_le_one_iff.mpr (ht j hj)
    _ = (active.card : ℝ) := by simp

lemma partitionFn_ge_ref (active : Finset ι) (t : ι → ℝ) (b : ℝ) :
    b ≤ partitionFn active t b := by
  unfold partitionFn
  linarith [activeWeight_nonneg active t]

lemma partitionFn_pos {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    0 < partitionFn active t b :=
  lt_of_lt_of_le hb (partitionFn_ge_ref active t b)

lemma partitionFn_ne_zero {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    partitionFn active t b ≠ 0 :=
  ne_of_gt (partitionFn_pos hb)

lemma partitionFn_le_add_card {active : Finset ι} {t : ι → ℝ} {b : ℝ}
    (ht : ∀ j ∈ active, t j ≤ 0) :
    partitionFn active t b ≤ b + (active.card : ℝ) := by
  unfold partitionFn
  linarith [activeWeight_le_card ht]

lemma softmaxRef_pos {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    0 < softmaxRef active t b :=
  div_pos hb (partitionFn_pos hb)

lemma softmaxRef_le_one {active : Finset ι} {t : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    softmaxRef active t b ≤ 1 := by
  unfold softmaxRef
  exact (div_le_one (partitionFn_pos hb)).2 (partitionFn_ge_ref active t b)

/-- Lower bound `1 / 3 ≤ a` when `t j ≤ 0` on active positions and `b ≥ N / 3`
where `N = active.card + b`. -/
lemma one_third_le_softmaxRef {active : Finset ι} {t : ι → ℝ} {b N : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b) :
    (1 : ℝ) / 3 ≤ softmaxRef active t b := by
  unfold softmaxRef
  have hZpos : 0 < partitionFn active t b := partitionFn_pos hb
  have hZle : partitionFn active t b ≤ 3 * b := by
    have h1 : partitionFn active t b ≤ b + (active.card : ℝ) := partitionFn_le_add_card ht
    linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hZpos]
  linarith

/-- Combined bounds `1 / 3 ≤ a ≤ 1`. -/
theorem softmaxRef_bounds {active : Finset ι} {t : ι → ℝ} {b N : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b) :
    (1 : ℝ) / 3 ≤ softmaxRef active t b ∧ softmaxRef active t b ≤ 1 :=
  ⟨one_third_le_softmaxRef hb ht hN hfrac, softmaxRef_le_one hb⟩

/-- Exact recovery of the unnormalized sum: `b * u / a = ∑ j ∈ active, exp (t j) * v j`. -/
theorem recover_unnormSum {active : Finset ι} {t v : ι → ℝ} {b : ℝ} (hb : 0 < b) :
    b * softmaxValue active t v b / softmaxRef active t b = unnormSum active t v := by
  unfold softmaxValue softmaxRef
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hZ0 : partitionFn active t b ≠ 0 := partitionFn_ne_zero hb
  field_simp [hb0, hZ0]

end BasicBounds

section PartitionForm

variable {ι : Type*} [DecidableEq ι]

/-- Partition function over the disjoint union `active ∪ ref` when active positions have
logits `t j` and reference positions have logit `0`. -/
lemma partitionFn_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t : ι → ℝ) :
    (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      partitionFn active t (ref.card : ℝ) := by
  rw [Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active, Real.exp (if j ∈ active then t j else 0)) = activeWeight active t := by
    unfold activeWeight
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  have href :
      (∑ j ∈ ref, Real.exp (if j ∈ active then t j else 0)) = (ref.card : ℝ) := by
    have hmem : ∀ j ∈ ref, j ∉ active := fun j hj =>
      Finset.disjoint_right.mp hdisj hj
    calc
      (∑ j ∈ ref, Real.exp (if j ∈ active then t j else 0))
          = ∑ _j ∈ ref, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [hmem j hj]
      _ = (ref.card : ℝ) := by simp
  rw [hact, href, partitionFn, add_comm]

/-- Softmax value coordinate over the disjoint union `active ∪ ref` when reference positions
carry value `0`. -/
lemma softmaxValue_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t v : ι → ℝ) :
    (∑ j ∈ active ∪ ref,
        Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) /
      (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      softmaxValue active t v (ref.card : ℝ) := by
  rw [partitionFn_eq_union_sum hdisj t, Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) =
        unnormSum active t v := by
    unfold unnormSum
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  have href :
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : j ∉ active := Finset.disjoint_right.mp hdisj hj
    simp [hnot]
  rw [hact, href, add_zero, softmaxValue]

/-- Softmax reference-indicator coordinate over the disjoint union `active ∪ ref`. -/
lemma softmaxRef_eq_union_sum {active ref : Finset ι} (hdisj : Disjoint active ref)
    (t : ι → ℝ) :
    (∑ j ∈ active ∪ ref,
        Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) /
      (∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)) =
      softmaxRef active t (ref.card : ℝ) := by
  rw [partitionFn_eq_union_sum hdisj t, Finset.sum_union hdisj]
  have hact :
      (∑ j ∈ active,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : j ∉ ref := Finset.disjoint_left.mp hdisj hj
    simp [hnot]
  have href :
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) =
        (ref.card : ℝ) := by
    calc
      (∑ j ∈ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0))
          = ∑ _j ∈ ref, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hnot : j ∉ active := Finset.disjoint_right.mp hdisj hj
            simp [hj, hnot]
      _ = (ref.card : ℝ) := by simp
  rw [hact, href, zero_add, softmaxRef]

/-- Full split-position theorem: for a disjoint split `active ∪ ref` of `N` positions with
`b = ref.card > 0`, `b ≥ N / 3`, and `t j ≤ 0` on active positions, the softmax head outputs
`u` and `a` satisfy `b * u / a = ∑ j ∈ active, exp (t j) * v j` and `1 / 3 ≤ a ≤ 1`. -/
theorem split_softmax_recovery {active ref : Finset ι} {N : ℕ} {t v : ι → ℝ}
    (hdisj : Disjoint active ref)
    (hcard : (active ∪ ref).card = N)
    (hb : 0 < ref.card)
    (hfrac : (N : ℝ) / 3 ≤ (ref.card : ℝ))
    (ht : ∀ j ∈ active, t j ≤ 0) :
    let b : ℝ := (ref.card : ℝ)
    let Z : ℝ := ∑ j ∈ active ∪ ref, Real.exp (if j ∈ active then t j else 0)
    let u : ℝ :=
      (∑ j ∈ active ∪ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ active then v j else 0)) / Z
    let a : ℝ :=
      (∑ j ∈ active ∪ ref,
          Real.exp (if j ∈ active then t j else 0) * (if j ∈ ref then (1 : ℝ) else 0)) / Z
    b * u / a = unnormSum active t v ∧ (1 : ℝ) / 3 ≤ a ∧ a ≤ 1 := by
  intro b Z u a
  have hb_real : (0 : ℝ) < b := by
    dsimp [b]
    exact_mod_cast hb
  have hu : u = softmaxValue active t v b := softmaxValue_eq_union_sum hdisj t v
  have ha : a = softmaxRef active t b := softmaxRef_eq_union_sum hdisj t
  have hN : (active.card : ℝ) + b = (N : ℝ) := by
    have hsum : active.card + ref.card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hcard]
    dsimp [b]
    exact_mod_cast hsum
  rw [hu, ha]
  refine ⟨recover_unnormSum hb_real, ?_⟩
  exact softmaxRef_bounds hb_real ht hN hfrac

end PartitionForm

section Stability

/-- Exact perturbation identity for the ratio `b * u / a`. -/
lemma ratio_sub_identity {b u a u' a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    b * u' / a' - b * u / a =
      (b * (u' - u) - (b * u / a) * (a' - a)) / a' := by
  field_simp [ha, ha']
  ring

/-- General stability bound for the ratio `b * u' / a'` when `0 ≤ b` and `0 < a'`. -/
theorem ratio_stability {b u a u' a' : ℝ}
    (hb : 0 ≤ b) (ha : a ≠ 0) (ha' : 0 < a') :
    |b * u' / a' - b * u / a| ≤
      (b * |u' - u| + |b * u / a| * |a' - a|) / a' := by
  rw [ratio_sub_identity ha (ne_of_gt ha'), abs_div, abs_of_pos ha']
  refine div_le_div_of_nonneg_right ?_ (le_of_lt ha')
  calc
    |b * (u' - u) - (b * u / a) * (a' - a)|
        ≤ |b * (u' - u)| + |(b * u / a) * (a' - a)| := abs_sub _ _
    _ = b * |u' - u| + |b * u / a| * |a' - a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb]

/-- Stability bound when `1 / 3 ≤ a` and `|a' - a| ≤ ε_a < 1 / 3`. -/
theorem ratio_stability_of_lower_bound {b u a u' a' ε_u ε_a : ℝ}
    (hb : 0 ≤ b)
    (ha : (1 : ℝ) / 3 ≤ a)
    (hu' : |u' - u| ≤ ε_u)
    (ha' : |a' - a| ≤ ε_a)
    (hε : ε_a < (1 : ℝ) / 3) :
    |b * u' / a' - b * u / a| ≤
      (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) := by
  have ha_pos : 0 < a := by linarith
  have hlow_pos : 0 < (1 : ℝ) / 3 - ε_a := by linarith
  have ha'_ge : (1 : ℝ) / 3 - ε_a ≤ a' := by
    have h1 : -(a' - a) ≤ |a' - a| := neg_le_abs (a' - a)
    linarith
  have ha'_pos : 0 < a' := lt_of_lt_of_le hlow_pos ha'_ge
  have hmain := ratio_stability (u := u) (u' := u') hb (ne_of_gt ha_pos) ha'_pos
  have hnum_nonneg : 0 ≤ b * |u' - u| + |b * u / a| * |a' - a| := by
    positivity
  have hnum_le :
      b * |u' - u| + |b * u / a| * |a' - a| ≤ b * ε_u + |b * u / a| * ε_a := by
    have h1 : b * |u' - u| ≤ b * ε_u := mul_le_mul_of_nonneg_left hu' hb
    have h2 : |b * u / a| * |a' - a| ≤ |b * u / a| * ε_a :=
      mul_le_mul_of_nonneg_left ha' (abs_nonneg _)
    linarith
  calc
    |b * u' / a' - b * u / a|
        ≤ (b * |u' - u| + |b * u / a| * |a' - a|) / a' := hmain
    _ ≤ (b * |u' - u| + |b * u / a| * |a' - a|) / ((1 : ℝ) / 3 - ε_a) :=
      div_le_div_of_nonneg_left hnum_nonneg hlow_pos ha'_ge
    _ ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hlow_pos)

/-- Explicit factor-`6` stability corollary when `1 / 3 ≤ a` and `|a' - a| ≤ 1 / 6`. -/
theorem ratio_stability_six {b u a u' a' ε_u ε_a : ℝ}
    (hb : 0 ≤ b)
    (ha : (1 : ℝ) / 3 ≤ a)
    (hu' : |u' - u| ≤ ε_u)
    (ha' : |a' - a| ≤ ε_a)
    (hε : ε_a ≤ (1 : ℝ) / 6) :
    |b * u' / a' - b * u / a| ≤ 6 * (b * ε_u + |b * u / a| * ε_a) := by
  have hε_lt : ε_a < (1 : ℝ) / 3 := by linarith
  have h := ratio_stability_of_lower_bound hb ha hu' ha' hε_lt
  have hnum_nonneg : 0 ≤ b * ε_u + |b * u / a| * ε_a := by
    have hεu : 0 ≤ ε_u := le_trans (abs_nonneg _) hu'
    have hεa : 0 ≤ ε_a := le_trans (abs_nonneg _) ha'
    positivity
  have hdenom : (1 : ℝ) / 6 ≤ (1 : ℝ) / 3 - ε_a := by linarith
  calc
    |b * u' / a' - b * u / a|
        ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 3 - ε_a) := h
    _ ≤ (b * ε_u + |b * u / a| * ε_a) / ((1 : ℝ) / 6) :=
      div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hdenom
    _ = 6 * (b * ε_u + |b * u / a| * ε_a) := by ring

/-- Applied stability bound for the recovered unnormalized sum under perturbed softmax outputs. -/
theorem recover_unnormSum_stability {ι : Type*} {active : Finset ι} {t v : ι → ℝ}
    {b N u' a' ε_u ε_a : ℝ}
    (hb : 0 < b)
    (ht : ∀ j ∈ active, t j ≤ 0)
    (hN : (active.card : ℝ) + b = N)
    (hfrac : N / 3 ≤ b)
    (hu' : |u' - softmaxValue active t v b| ≤ ε_u)
    (ha' : |a' - softmaxRef active t b| ≤ ε_a)
    (hε : ε_a < (1 : ℝ) / 3) :
    |b * u' / a' - unnormSum active t v| ≤
      (b * ε_u + |unnormSum active t v| * ε_a) / ((1 : ℝ) / 3 - ε_a) := by
  have hrec := recover_unnormSum (active := active) (t := t) (v := v) hb
  have ha := one_third_le_softmaxRef hb ht hN hfrac
  have hstab :=
    ratio_stability_of_lower_bound (le_of_lt hb) ha hu' ha' hε
  simpa [hrec] using hstab

end Stability

end SoftmaxSums

end UnitSoftmaxSums

-- ===== Transforms.lean =====
/-!
An entire row of an approximate character transform. Complex values stand for
two signed real coordinates. The lemmata cover both rounds of the construction.
-/
noncomputable section UnitTransforms
open Finset PhaseKernel Match3 SoftmaxSums
namespace Transforms
variable {J : Type*} [Fintype J] {M L : ℕ}

def logit (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  -h * angle L M a.val b.val

def moment (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (h : ℕ) : ℂ :=
  ∑ j, (Real.exp (logit L a (b j) h) : ℂ) * v j

def transform (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) : ℂ :=
  ∑ h ∈ range (48*L+1), weight L h * moment L a b v h

def exact [NeZero M] (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) : ℂ :=
  ∑ j, ZMod.stdAddChar (a * b j) * v j

theorem score_nonpos (a b : ZMod M) (L h : ℕ) : logit L a b h ≤ 0 := by
  unfold logit angle
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem expanded (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) :
    transform L a b v = ∑ j, kernel L M a.val (b j).val * v j := by
  simp only [transform, moment, mul_sum, kernel, sum_mul, logit, mul_assoc]
  rw [sum_comm]

theorem transform_error [NeZero M] (hL : 0 < L) (hM : M ≤ 2^L)
    (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (V : ℝ) (hv : ∀ j, ‖v j‖ ≤ V) :
    ‖transform L a b v - exact a b v‖ ≤
      (Fintype.card J : ℝ) * ((1 / ((2:ℝ)^L)^10) * V) := by
  rw [expanded, exact, ← sum_sub_distrib]
  have hh : ∀ j, ‖kernel L M a.val (b j).val - ZMod.stdAddChar (a * b j)‖ ≤
        1 / ((2:ℝ)^L)^10 := by
    intro j
    have hp := kernel_error (b := (b j).val) (M:=M) hL ((ZMod.val_lt a).trans_le hM)
    simpa only [ZMod.natCast_zmod_val, ← pow_mul, Nat.mul_comm L 10] using hp
  calc
    _ ≤ ∑ _ : J, (1 / ((2:ℝ)^L)^10) * V := by
      apply norm_sum_le_of_le
      intro j _
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hh j) (hv j) (norm_nonneg _) (by positivity)
    _ = _ := by simp

theorem moment_bound (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (V : ℝ)
    (hv : ∀ j, ‖v j‖ ≤ V) (h : ℕ) :
    ‖moment L a b v h‖ ≤ (Fintype.card J : ℝ) * V := by
  unfold moment
  calc
    _ ≤ ∑ _ : J, V := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (score_nonpos _ _ _ _))).trans (hv j)
    _ = _ := by simp

/-- Recombining split reference heads on any finite disjoint cover yields
the same unnormalized moment as a single conceptual sum. -/
def recovered (g : Finset J) (t : J → ℝ) (v : J → ℂ) (b : ℝ) : ℂ :=
  let a := softmaxRef g t b
  let realPart := b * softmaxValue g t (fun j => (v j).re) b / a
  let imagPart := b * softmaxValue g t (fun j => (v j).im) b / a
  (realPart : ℂ) + (imagPart : ℂ) * Complex.I

omit [Fintype J] in
lemma recovered_eq (g : Finset J) (t : J → ℝ) (v : J → ℂ) {b : ℝ} (hb : 0 < b) :
    recovered g t v b = ∑ j ∈ g, (Real.exp (t j) : ℂ) * v j := by
  unfold recovered
  dsimp only
  rw [recover_unnormSum hb, recover_unnormSum hb]
  unfold unnormSum
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← mul_add, Complex.re_add_im]

theorem head_pair [DecidableEq J] (g₀ g₁ : Finset J) (hg : Disjoint g₀ g₁)
    (cover : g₀ ∪ g₁ = univ) (hb₀ : 0 < (#g₀ : ℝ)) (hb₁ : 0 < (#g₁ : ℝ))
    (L : ℕ) (a : ZMod M) (b : J → ZMod M) (v : J → ℂ) (h : ℕ) :
    recovered g₀ (fun j => logit L a (b j) h) v (#g₁) +
    recovered g₁ (fun j => logit L a (b j) h) v (#g₀) = moment L a b v h := by
  rw [recovered_eq _ _ _ hb₁, recovered_eq _ _ _ hb₀, ← sum_union hg, cover]
  rfl

/-- Recovered moments and coefficients at finite accuracy. The hypotheses
bound errors after the division and the final local products respectively. -/
theorem row_roundoff {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (a : ZMod M) (b : J → ZMod M) (v : J → ℂ)
    (w' u' : ℕ → ℂ) (y : ℂ)
    (hu : ∀ h ∈ range (48*L+1), ‖moment L a b v h‖ ≤ R^5)
    (hw' : ∀ h ∈ range (48*L+1), ‖w' h - weight L h‖ ≤ 1/R^190)
    (hu' : ∀ h ∈ range (48*L+1), ‖u' h - moment L a b v h‖ ≤ 1/R^170)
    (hy : ‖y - ∑ h ∈ range (48*L+1), w' h * u' h‖ ≤ 1/R^24) :
    ‖y - transform L a b v‖ ≤ 2/R^24 := by
  have hz := HeadError.head_error hL hR _ w' _ u' (weight_budget L) hu hw' hu'
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ h ∈ range (48*L+1), w' h * u' h) _).trans ?_
  exact (add_le_add hy hz).trans_eq (by ring)

end Transforms

end UnitTransforms

-- ===== FixedScores.lean =====
/-!
Quantized real exponentials for a sequence of length N with alphabet size M.
A score is the dot product of a bit query multiplied by the quantized slope
and an integer key vector of reduced doubles. Hence that dot product already
lies on the fixed-point grid. The final scalar exponential is truncated.
-/
noncomputable section UnitFixedScores
open BinaryPhase Transforms PhaseKernel Grid Finset
namespace FixedScores
variable {M L : ℕ}

def slope (L M h : ℕ) : ℝ := -(h:ℝ) / (4 * L * M)

def score (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  q R (slope L M h) * binaryPhaseSum L M a.val b.val

def mass (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) : ℝ :=
  q R (Real.exp (score R L a b h))

theorem dot (R : ℝ) (L : ℕ) (a b : ZMod M) (h : ℕ) :
    score R L a b h = ∑ k ∈ range L,
      (q R (slope L M h) * (bit a.val k : ℝ)) * (((2^k * b.val) % M : ℕ) : ℝ) := by
  unfold score binaryPhaseSum
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, mul_assoc]

theorem slope_nonpos (L M h : ℕ) : slope L M h ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)

theorem mass_nonneg {R : ℝ} (hr : 4 ≤ R) (a b : ZMod M) (h : ℕ) :
    0 ≤ mass R L a b h :=
  q_nonneg hr (Real.exp_pos _).le

theorem mass_error [NeZero M] {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hM : M ≤ 2^L) (a b : ZMod M) (h : ℕ) :
    |mass R L a b h - Real.exp (logit L a b h)| ≤ R^3 / R^192 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hp : 0 < R := by linarith
  have hs := (q_le hr (slope L M h)).trans (slope_nonpos _ _ _)
  have hs' : score R L a b h ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hs (by positivity)
  have hb : (binaryPhaseSum L M a.val b.val : ℝ) ≤ R^2 := by
    rw [hR]
    have hnat := (binaryPhaseSum_le (a:=a.val) (b:=b.val) (L:=L) (NeZero.pos M)).trans
      (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=L)).le hM)
    rw [pow_two]
    exact_mod_cast hnat
  have ht : logit L a b h = slope L M h * (binaryPhaseSum L M a.val b.val:ℝ) := by
    unfold logit slope angle
    ring
  have hd : |score R L a b h - logit L a b h| ≤ 1/R^192 * R^2 := by
    rw [ht, score, ← sub_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (binaryPhaseSum L M a.val b.val))]
    exact mul_le_mul (q_err hr _) hb (Nat.cast_nonneg _) (by positivity)
  have h1 := q_err hr (Real.exp (score R L a b h))
  have h2 := (ExpGrid.exp_lipschitz_nonpos hs' (score_nonpos a b L h)).trans hd
  refine (abs_sub_le _ (Real.exp (score R L a b h)) _).trans ((add_le_add h1 h2).trans ?_)
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ R - 4 by linarith) (sq_nonneg R)]

end FixedScores

end UnitFixedScores

-- ===== Coord.lean =====
section UnitCoord
/-!
# Real-Coordinate Perturbation Bound for Softmax Unnormalized Sum Recovery

Elementary perturbation estimate for recovering `SoftmaxSums.unnormSum g t v`
from rounded exponentials `e`, rounded normalized probabilities `p`, rounded
reference weight `a`, rounded value readout `r`, and reconstructed coordinate `y`.
-/

namespace Coord

open Finset

private lemma pow_le_pow_of_ge_one {R : ℝ} (hR1 : 1 ≤ R) {m n : ℕ} (h : m ≤ n) :
    R ^ m ≤ R ^ n :=
  pow_le_pow_right₀ hR1 h

private lemma poly_p {R : ℝ} (hR : 4 ≤ R) : 1 + R ^ 3 + R ^ 4 ≤ R ^ 5 := by
  have hR1 : 1 ≤ R := by linarith
  have h1 : (1 : ℝ) ≤ R ^ 4 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 0 ≤ 4 by omega)
  have h3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_of_ge_one hR1 (show 3 ≤ 4 by omega)
  have h45 : 3 * R ^ 4 ≤ R ^ 5 := by
    calc
      3 * R ^ 4 ≤ R * R ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = R ^ 5 := by ring
  linarith

private lemma poly_a {R : ℝ} (hR : 4 ≤ R) : R + R ^ 5 ≤ R ^ 6 := by
  have hR1 : 1 ≤ R := by linarith
  have h15 : R ≤ R ^ 5 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 1 ≤ 5 by omega)
  have h56 : 2 * R ^ 5 ≤ R ^ 6 := by
    calc
      2 * R ^ 5 ≤ R * R ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = R ^ 6 := by ring
  linarith

private lemma poly_r {R : ℝ} (hR : 4 ≤ R) : R + 4 * R ^ 8 ≤ R ^ 10 := by
  have hR1 : 1 ≤ R := by linarith
  have h18 : R ≤ R ^ 8 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 1 ≤ 8 by omega)
  have h5 : (5 : ℝ) ≤ R ^ 2 := by nlinarith
  have h810 : 5 * R ^ 8 ≤ R ^ 10 := by
    calc
      5 * R ^ 8 ≤ R ^ 2 * R ^ 8 := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = R ^ 10 := by ring
  linarith

private lemma poly_eps {R : ℝ} (hR : 4 ≤ R) : R ^ 6 * (1 / R ^ 192) ≤ (1 : ℝ) / 6 := by
  have hRpos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  rw [mul_one_div, div_le_div_iff₀ (pow_pos hRpos 192) (by norm_num : (0 : ℝ) < 6)]
  have h6 : (6 : ℝ) ≤ R ^ 2 := by nlinarith
  have h8 : R ^ 8 ≤ R ^ 192 := pow_le_pow_of_ge_one hR1 (show 8 ≤ 192 by omega)
  calc
    R ^ 6 * 6 ≤ R ^ 6 * R ^ 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = R ^ 8 := by ring
    _ ≤ R ^ 192 := h8
    _ = 1 * R ^ 192 := (one_mul _).symm

private lemma poly_final {R : ℝ} (hR : 4 ≤ R) : 1 + 6 * R ^ 11 + 24 * R ^ 9 ≤ R ^ 13 := by
  have hR1 : 1 ≤ R := by linarith
  have h1 : (1 : ℝ) ≤ R ^ 11 := by
    simpa using pow_le_pow_of_ge_one hR1 (show 0 ≤ 11 by omega)
  have h24' : (24 : ℝ) ≤ 2 * R ^ 2 := by nlinarith
  have h24 : 24 * R ^ 9 ≤ 2 * R ^ 11 := by
    calc
      24 * R ^ 9 ≤ (2 * R ^ 2) * R ^ 9 := mul_le_mul_of_nonneg_right h24' (by positivity)
      _ = 2 * R ^ 11 := by ring
  have h9' : (9 : ℝ) ≤ R ^ 2 := by nlinarith
  have h9 : 9 * R ^ 11 ≤ R ^ 13 := by
    calc
      9 * R ^ 11 ≤ R ^ 2 * R ^ 11 := mul_le_mul_of_nonneg_right h9' (by positivity)
      _ = R ^ 13 := by ring
  linarith

/-- Real scalar error bound for reconstructing `SoftmaxSums.unnormSum g t v`
from approximate exponentials `e`, normalized probabilities `p`, reference weight `a`,
weighted sum `r`, and ratio `y ≈ b * r / a`. -/
theorem bound {ι : Type*} {g : Finset ι} {R b : ℝ}
    {t v e p : ι → ℝ} {a r y : ℝ}
    (hR : 4 ≤ R)
    (hb : 1 ≤ b)
    (hN : (g.card : ℝ) + b ≤ R)
    (hfrac : ((g.card : ℝ) + b) / 3 ≤ b)
    (ht : ∀ j ∈ g, t j ≤ 0)
    (hv : ∀ j ∈ g, |v j| ≤ 4 * R ^ 2)
    (he0 : ∀ j ∈ g, 0 ≤ e j)
    (he : ∀ j ∈ g, |e j - Real.exp (t j)| ≤ R ^ 3 / R ^ 192)
    (hp : ∀ j ∈ g, |p j - e j / (b + ∑ j ∈ g, e j)| ≤ 1 / R ^ 192)
    (ha : |a - b / (b + ∑ j ∈ g, e j)| ≤ b / R ^ 192)
    (hr : |r - ∑ j ∈ g, p j * v j| ≤ (g.card : ℝ) / R ^ 192)
    (hy : |y - b * r / a| ≤ 1 / R ^ 192) :
    |y - SoftmaxSums.unnormSum g t v| ≤ R ^ 13 / R ^ 192 := by
  set u : ℝ := 1 / R ^ 192
  set D : ℝ := b + ∑ j ∈ g, e j
  set Z : ℝ := SoftmaxSums.partitionFn g t b
  have hRpos : 0 < R := by linarith only [hR]
  have hu_nonneg : 0 ≤ u := by positivity
  have hb_pos : 0 < b := by linarith only [hb]
  have hg_nonneg : (0 : ℝ) ≤ (g.card : ℝ) := Nat.cast_nonneg _
  have hb_le : b ≤ R := by linarith only [hN, hg_nonneg]
  have hg_le : (g.card : ℝ) ≤ R := by linarith only [hN, hb]
  have hD_ge : 1 ≤ D := by
    have hsum_nonneg : 0 ≤ ∑ j ∈ g, e j := Finset.sum_nonneg he0
    dsimp [D]
    linarith only [hb, hsum_nonneg]
  have hD_pos : 0 < D := by linarith only [hD_ge]
  have hZ_ge : 1 ≤ Z := le_trans hb (SoftmaxSums.partitionFn_ge_ref g t b)
  have hZ_pos : 0 < Z := by linarith only [hZ_ge]
  have hDZ_ge : 1 ≤ D * Z := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ D * Z := mul_le_mul hD_ge hZ_ge (by norm_num) (le_of_lt hD_pos)
  have hDZ_pos : 0 < D * Z := mul_pos hD_pos hZ_pos
  -- Step 1: |D - Z| ≤ R ^ 4 * u
  have hDZ : |D - Z| ≤ R ^ 4 * u := by
    have hsub : D - Z = ∑ j ∈ g, (e j - Real.exp (t j)) := by
      dsimp [D, Z]
      unfold SoftmaxSums.partitionFn SoftmaxSums.activeWeight
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsub]
    calc
      |∑ j ∈ g, (e j - Real.exp (t j))|
          ≤ ∑ j ∈ g, |e j - Real.exp (t j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ g, (R ^ 3 * u) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simpa [u, div_eq_mul_inv] using he j hj
      _ = (g.card : ℝ) * (R ^ 3 * u) := by simp
      _ ≤ R * (R ^ 3 * u) := mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ = R ^ 4 * u := by ring
  -- Step 2: |p j - exp (t j) / Z| ≤ R ^ 5 * u for j ∈ g
  have hpZ : ∀ j ∈ g, |p j - Real.exp (t j) / Z| ≤ R ^ 5 * u := by
    intro j hj
    have hexp_pos : 0 < Real.exp (t j) := Real.exp_pos (t j)
    have hexp_le : Real.exp (t j) ≤ 1 := Real.exp_le_one_iff.mpr (ht j hj)
    have hdiff :
        e j / D - Real.exp (t j) / Z =
          (e j - Real.exp (t j)) / D + Real.exp (t j) * (Z - D) / (D * Z) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hZ_pos]
      ring
    have hterm1 : |(e j - Real.exp (t j)) / D| ≤ R ^ 3 * u := by
      rw [abs_div, abs_of_pos hD_pos]
      calc
        |e j - Real.exp (t j)| / D
            ≤ |e j - Real.exp (t j)| := div_le_self (abs_nonneg _) hD_ge
        _ ≤ R ^ 3 * u := by simpa [u, div_eq_mul_inv] using he j hj
    have hterm2 : |Real.exp (t j) * (Z - D) / (D * Z)| ≤ R ^ 4 * u := by
      rw [abs_div, abs_mul, abs_of_pos hexp_pos, abs_of_pos hDZ_pos, abs_sub_comm]
      calc
        Real.exp (t j) * |D - Z| / (D * Z)
            ≤ Real.exp (t j) * |D - Z| := div_le_self (by positivity) hDZ_ge
        _ ≤ 1 * |D - Z| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = |D - Z| := one_mul _
        _ ≤ R ^ 4 * u := hDZ
    calc
      |p j - Real.exp (t j) / Z|
          ≤ |p j - e j / D| + |e j / D - Real.exp (t j) / Z| := abs_sub_le _ _ _
      _ ≤ u + (|(e j - Real.exp (t j)) / D| + |Real.exp (t j) * (Z - D) / (D * Z)|) := by
          refine add_le_add (hp j hj) ?_
          rw [hdiff]
          exact abs_add_le _ _
      _ ≤ u + (R ^ 3 * u + R ^ 4 * u) := add_le_add_left (add_le_add hterm1 hterm2) u
      _ = (1 + R ^ 3 + R ^ 4) * u := by ring
      _ ≤ R ^ 5 * u := mul_le_mul_of_nonneg_right (poly_p hR) hu_nonneg
  -- Step 3: |a - b / Z| ≤ R ^ 6 * u
  have haZ : |a - SoftmaxSums.softmaxRef g t b| ≤ R ^ 6 * u := by
    have href : SoftmaxSums.softmaxRef g t b = b / Z := rfl
    rw [href]
    have hdiff : b / D - b / Z = b * (Z - D) / (D * Z) := by
      field_simp [ne_of_gt hD_pos, ne_of_gt hZ_pos]
    have hterm1 : |a - b / D| ≤ R * u := by
      calc
        |a - b / D| ≤ b * u := by simpa [u, div_eq_mul_inv] using ha
        _ ≤ R * u := mul_le_mul_of_nonneg_right hb_le hu_nonneg
    have hterm2 : |b / D - b / Z| ≤ R ^ 5 * u := by
      rw [hdiff, abs_div, abs_mul, abs_of_pos hb_pos, abs_of_pos hDZ_pos, abs_sub_comm]
      calc
        b * |D - Z| / (D * Z)
            ≤ b * |D - Z| := div_le_self (by positivity) hDZ_ge
        _ ≤ R * (R ^ 4 * u) := mul_le_mul hb_le hDZ (abs_nonneg _) (le_of_lt hRpos)
        _ = R ^ 5 * u := by ring
    calc
      |a - b / Z|
          ≤ |a - b / D| + |b / D - b / Z| := abs_sub_le _ _ _
      _ ≤ R * u + R ^ 5 * u := add_le_add hterm1 hterm2
      _ = (R + R ^ 5) * u := by ring
      _ ≤ R ^ 6 * u := mul_le_mul_of_nonneg_right (poly_a hR) hu_nonneg
  -- Step 4: |r - unnormSum / Z| ≤ R ^ 10 * u
  have hrZ : |r - SoftmaxSums.softmaxValue g t v b| ≤ R ^ 10 * u := by
    have hval : SoftmaxSums.softmaxValue g t v b = ∑ j ∈ g, (Real.exp (t j) / Z) * v j := by
      unfold SoftmaxSums.softmaxValue SoftmaxSums.unnormSum
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hval]
    have hterm1 : |r - ∑ j ∈ g, p j * v j| ≤ R * u := by
      calc
        |r - ∑ j ∈ g, p j * v j|
            ≤ (g.card : ℝ) * u := by simpa [u, div_eq_mul_inv] using hr
        _ ≤ R * u := mul_le_mul_of_nonneg_right hg_le hu_nonneg
    have hterm2 :
        |(∑ j ∈ g, p j * v j) - ∑ j ∈ g, (Real.exp (t j) / Z) * v j| ≤ 4 * R ^ 8 * u := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ j ∈ g, (p j * v j - (Real.exp (t j) / Z) * v j)|
            ≤ ∑ j ∈ g, |p j * v j - (Real.exp (t j) / Z) * v j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ g, (R ^ 5 * u) * (4 * R ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_mul (hpZ j hj) (hv j hj) (abs_nonneg _) (by positivity)
        _ = (g.card : ℝ) * ((R ^ 5 * u) * (4 * R ^ 2)) := by simp
        _ ≤ R * ((R ^ 5 * u) * (4 * R ^ 2)) :=
            mul_le_mul_of_nonneg_right hg_le (by positivity)
        _ = 4 * R ^ 8 * u := by ring
    calc
      |r - ∑ j ∈ g, (Real.exp (t j) / Z) * v j|
          ≤ |r - ∑ j ∈ g, p j * v j| +
            |(∑ j ∈ g, p j * v j) - ∑ j ∈ g, (Real.exp (t j) / Z) * v j| := abs_sub_le _ _ _
      _ ≤ R * u + 4 * R ^ 8 * u := add_le_add hterm1 hterm2
      _ = (R + 4 * R ^ 8) * u := by ring
      _ ≤ R ^ 10 * u := mul_le_mul_of_nonneg_right (poly_r hR) hu_nonneg
  -- Step 5: Bound |unnormSum g t v| and apply SoftmaxSums.ratio_stability_six
  have hunnorm_le : |SoftmaxSums.unnormSum g t v| ≤ 4 * R ^ 3 := by
    unfold SoftmaxSums.unnormSum
    calc
      |∑ j ∈ g, Real.exp (t j) * v j|
          ≤ ∑ j ∈ g, |Real.exp (t j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ g, (4 * R ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos (t j))]
          have hexp_le : Real.exp (t j) ≤ 1 := Real.exp_le_one_iff.mpr (ht j hj)
          calc
            Real.exp (t j) * |v j|
                ≤ 1 * (4 * R ^ 2) :=
                  mul_le_mul hexp_le (hv j hj) (abs_nonneg _) (by positivity)
            _ = 4 * R ^ 2 := one_mul _
      _ = (g.card : ℝ) * (4 * R ^ 2) := by simp
      _ ≤ R * (4 * R ^ 2) := mul_le_mul_of_nonneg_right hg_le (by positivity)
      _ = 4 * R ^ 3 := by ring
  have h_ref_lb : (1 : ℝ) / 3 ≤ SoftmaxSums.softmaxRef g t b :=
    SoftmaxSums.one_third_le_softmaxRef hb_pos ht rfl hfrac
  have hrec :
      b * SoftmaxSums.softmaxValue g t v b / SoftmaxSums.softmaxRef g t b =
        SoftmaxSums.unnormSum g t v :=
    SoftmaxSums.recover_unnormSum hb_pos
  have hstab :
      |b * r / a - SoftmaxSums.unnormSum g t v| ≤
        6 * (b * (R ^ 10 * u) + |SoftmaxSums.unnormSum g t v| * (R ^ 6 * u)) := by
    simpa [hrec] using
      SoftmaxSums.ratio_stability_six (le_of_lt hb_pos) h_ref_lb hrZ haZ (poly_eps hR)
  have hratio : |b * r / a - SoftmaxSums.unnormSum g t v| ≤ (6 * R ^ 11 + 24 * R ^ 9) * u := by
    have h1 : b * (R ^ 10 * u) ≤ R ^ 11 * u := by
      calc
        b * (R ^ 10 * u) ≤ R * (R ^ 10 * u) := mul_le_mul_of_nonneg_right hb_le (by positivity)
        _ = R ^ 11 * u := by ring
    have h2 : |SoftmaxSums.unnormSum g t v| * (R ^ 6 * u) ≤ 4 * R ^ 9 * u := by
      calc
        |SoftmaxSums.unnormSum g t v| * (R ^ 6 * u)
            ≤ (4 * R ^ 3) * (R ^ 6 * u) := mul_le_mul_of_nonneg_right hunnorm_le (by positivity)
        _ = 4 * R ^ 9 * u := by ring
    linarith only [hstab, h1, h2]
  -- Step 6: Combine with |y - b * r / a| ≤ u
  calc
    |y - SoftmaxSums.unnormSum g t v|
        ≤ |y - b * r / a| + |b * r / a - SoftmaxSums.unnormSum g t v| := abs_sub_le _ _ _
    _ ≤ u + (6 * R ^ 11 + 24 * R ^ 9) * u := add_le_add hy hratio
    _ = (1 + 6 * R ^ 11 + 24 * R ^ 9) * u := by ring
    _ ≤ R ^ 13 * u := mul_le_mul_of_nonneg_right (poly_final hR) hu_nonneg
    _ = R ^ 13 / R ^ 192 := by dsimp [u]; ring

end Coord

end UnitCoord

-- ===== Margins.lean =====
section UnitMargins
namespace Margins

private lemma inv_pow_anti {R : ℝ} (hr : 4 ≤ R) {a b : ℕ} (h : a ≤ b) :
    (R ^ b)⁻¹ ≤ (R ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ (by linarith) h)

private lemma inv_pow_le_four {R : ℝ} (hr : 4 ≤ R) (k : ℕ) :
    (R ^ k)⁻¹ ≤ ((4 : ℝ) ^ k)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr k)

theorem first {R n : ℝ} (hr : 4 ≤ R) (hn : n ≤ R) :
    2/R^24 + n*(1/R^10) ≤ 1/R^8 := by
  have hR : 0 < R := by linarith
  have h1 : (R ^ 24)⁻¹ ≤ (R ^ 9)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : n * (1 / R ^ 10) ≤ R * (1 / R ^ 10) :=
    mul_le_mul_of_nonneg_right hn (by positivity)
  have h3 : R * (1 / R ^ 10) = (R ^ 9)⁻¹ := by field_simp
  have h4 : 3 * (R ^ 9)⁻¹ ≤ (R ^ 8)⁻¹ := by
    have : 3 * (R ^ 9)⁻¹ ≤ R * (R ^ 9)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hEq : R * (R ^ 9)⁻¹ = (R ^ 8)⁻¹ := by field_simp
    linarith
  simp only [div_eq_mul_inv] at h2 h3 ⊢
  linarith

theorem size {R : ℝ} (hr : 4 ≤ R) :
    (R + 1/R^8)^2 + 1/R^8 ≤ 4*R^2 := by
  have h1 : 0 ≤ 1 / R ^ 8 := by positivity
  have h2 : 1 / R ^ 8 ≤ 1 := by
    simpa [div_eq_mul_inv] using inv_pow_anti hr (a := 0) (b := 8) (by norm_num)
  nlinarith

theorem second {R : ℝ} (hr : 4 ≤ R) :
    2/R^23 + (1/R^10)*(4*R^2) ≤ 1/R^5 := by
  have hR : 0 < R := by linarith
  have h1 : (R ^ 23)⁻¹ ≤ (R ^ 8)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : (1 / R ^ 10) * (4 * R ^ 2) = 4 * (R ^ 8)⁻¹ := by field_simp
  have h3 : (6 : ℝ) ≤ R ^ 3 := by nlinarith
  have h4 : 6 * (R ^ 8)⁻¹ ≤ R ^ 3 * (R ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : R ^ 3 * (R ^ 8)⁻¹ = (R ^ 5)⁻¹ := by field_simp
  rw [h2]
  simp only [div_eq_mul_inv]
  linarith

theorem total {R n : ℝ} (hr : 4 ≤ R) (hn : n ≤ R) :
    1/R^5 + (1/R^8 + 1/R^8*(2*n + 1/R^8)) < 1/2 := by
  have hR : 0 < R := by linarith
  have h0 : 1 / R ^ 8 ≤ 1 := by
    simpa [div_eq_mul_inv] using inv_pow_anti hr (a := 0) (b := 8) (by norm_num)
  have h1 : 1 / R ^ 8 * (2 * n + 1 / R ^ 8) ≤ 1 / R ^ 8 * (2 * R + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 1 / R ^ 8 * (2 * R + 1) = 2 * (R ^ 7)⁻¹ + (R ^ 8)⁻¹ := by field_simp
  have h3 : (R ^ 8)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h4 : (R ^ 7)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h5 : (R ^ 5)⁻¹ ≤ ((4 : ℝ) ^ 5)⁻¹ := inv_pow_le_four hr 5
  have h6 : ((4 : ℝ) ^ 5)⁻¹ = 1 / 1024 := by norm_num
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

theorem extra {R : ℝ} (hr : 4 ≤ R) :
    3/R^5 + 2/R^6 + 2/R^192 < 1/2 := by
  have h1 : (R ^ 6)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h2 : (R ^ 192)⁻¹ ≤ (R ^ 5)⁻¹ := inv_pow_anti hr (by norm_num)
  have h3 : (R ^ 5)⁻¹ ≤ ((4 : ℝ) ^ 5)⁻¹ := inv_pow_le_four hr 5
  have h4 : ((4 : ℝ) ^ 5)⁻¹ = 1 / 1024 := by norm_num
  simp only [div_eq_mul_inv]
  linarith

end Margins

end UnitMargins

-- ===== TwoRound.lean =====
/-!
Two character transforms joined by pointwise squaring. All arithmetic errors
are measured against the *finite sums of real exponentials*, not against an
oracle for a Fourier transform. Thus the phase approximation is included.
-/
noncomputable section UnitTwoRound
open Finset PhaseKernel Match3 Transforms
namespace TwoRound
variable {N M L : ℕ} [NeZero M]

def first (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  transform L r x (fun _ => 1)

def last (L : ℕ) (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) : ℂ :=
  transform L (x i) id B / (M:ℂ)

theorem first_error (hL : 0 < L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (r : ZMod M) :
    ‖first L x r - spectrum x r‖ ≤ (N:ℝ) * (1 / ((2:ℝ)^L)^10) := by
  have ht := transform_error hL hM r x (fun _ => 1) 1 (fun _ => by simp)
  simpa only [first, Transforms.exact, Match3.spectrum, mul_one, Fintype.card_fin, mul_comm r] using ht

theorem last_error (hL : 0 < L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) (V : ℝ) (hv : ∀ r, ‖B r‖ ≤ V) :
    ‖last L x i B - readout B (x i)‖ ≤ (1 / ((2:ℝ)^L)^10) * V := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have ht := transform_error hL hM (x i) id B V hv
  rw [last, readout, ← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
  simpa only [ZMod.card, Transforms.exact, id_eq] using ht

/-- One statement for both the mathematical map and all sufficiently accurate
implementations. The three error hypotheses are the two complete row maps
(excluding their analytic errors) and the intervening complex square. -/
theorem robust_count {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (A B : ZMod M → ℂ) (Y : ℂ)
    (h₁ : ∀ r, ‖A r - first L x r‖ ≤ 2/R^24)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ 1/R^8)
    (h₃ : ‖Y - last L x i B‖ ≤ 2/R^23) :
    ‖Y - (count x i : ℂ)‖ < 1/2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hN
  have hl : 0 < L := by omega
  have hA : ∀ r, ‖A r - spectrum x r‖ ≤ 1/R^8 := by
    intro r
    have hf := first_error hl hM x r
    rw [← hR] at hf
    exact (norm_sub_le_norm_sub_add_norm_sub _ (first L x r) _).trans
      ((add_le_add (h₁ r) hf).trans (Margins.first hr hn))
  have hB : ∀ r, ‖B r‖ ≤ 4*R^2 := by
    intro r
    have hs : ‖A r‖ ≤ R + 1/R^8 := by
      linarith [spectrum_bound x r, norm_sub_norm_le (A r) (spectrum x r), hA r]
    have hq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have hd := (norm_sub_norm_le (B r) ((A r)^2)).trans (h₂ r)
    rw [norm_pow] at hd
    linarith [Margins.size hr]
  have hlast := last_error hl hM x i B _ hB
  rw [← hR] at hlast
  have hY := (norm_sub_le_norm_sub_add_norm_sub Y (last L x i B) _).trans
    ((add_le_add h₃ hlast).trans (Margins.second hr))
  exact (total_error x i A B Y _ _ _ hA h₂ hY).trans_lt (Margins.total hr hn)

theorem robust_decision {R : ℝ} (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) (A B : ZMod M → ℂ) (Y : ℂ)
    (h₁ : ∀ r, ‖A r - first L x r‖ ≤ 2/R^24)
    (h₂ : ∀ r, ‖B r - (A r)^2‖ ≤ 1/R^8)
    (h₃ : ‖Y - last L x i B‖ ≤ 2/R^23) :
    1 / 2 < Y.re ↔ ∃ j k, x i + x j + x k = 0 :=
  threshold x i Y (robust_count hL hR hN hM x i A B Y h₁ h₂ h₃)

/-- No numerical hypotheses. These are the finite real-exponential sums
above, with real arithmetic. See the robust version for perturbations. -/
theorem decision (hL : 2 ≤ L) (hN : N ≤ 2^L) (hM : M ≤ 2^L)
    (x : Fin N → ZMod M) (i : Fin N) :
    1 / 2 < (last L x i (fun r => (first L x r)^2)).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  apply robust_decision hL rfl hN hM x i (first L x) (fun r => (first L x r)^2)
  all_goals simp only [sub_self, norm_zero]
  all_goals first | positivity | intro; positivity

end TwoRound

end UnitTwoRound

-- ===== Packing.lean =====
/-!
Packing residues of `ZMod` across `N` token positions.
-/

noncomputable section UnitPacking
open Finset
namespace Packing

/-- Summing over `ZMod M` equals summing over `range M` via `Nat` casts. -/
lemma sum_zmod_eq_sum_range {M : ℕ} [NeZero M] (g : ZMod M → ℂ) :
    ∑ x : ZMod M, g x = ∑ k ∈ range M, g (k : ZMod M) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (k : ZMod M))]
  refine Fintype.sum_equiv
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun k => (k.val : ZMod M)
      left_inv := fun x => ZMod.natCast_zmod_val x
      right_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt) }
    g (fun k => g (k.val : ZMod M)) (fun x => ?_)
  simp

/-- Summing a function over `ZMod (2 * N)` equals summing pairs `g(p)` and `g(N + p)`
over the `N` positions `p : Fin N`. -/
theorem sum_zmod_two_mul {N : ℕ} [NeZero N] (g : ZMod (2 * N) → ℂ) :
    ∑ x : ZMod (2 * N), g x =
      ∑ p : Fin N, (g ((p : ℕ) : ZMod (2 * N)) + g ((N + p : ℕ) : ZMod (2 * N))) := by
  rw [sum_zmod_eq_sum_range, show range (2 * N) = range (N + N) by rw [two_mul],
    sum_range_add, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range]

private lemma sum_range_mul_eq (f : ℕ → ℂ) (C N : ℕ) :
    ∑ k ∈ range (C * N), f k =
      ∑ c ∈ range C, ∑ p ∈ range N, f (p + c * N) := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.add_comm]

/-- General packing of `ZMod M` into `N` positions with `C` channels (`C * N ≥ M`),
placing `0` when `p + c * N ≥ M`. -/
theorem sum_zmod_packed {M C N : ℕ} [NeZero M] (hM : M ≤ C * N) (g : ZMod M → ℂ) :
    ∑ x : ZMod M, g x =
      ∑ p : Fin N, ∑ c : Fin C,
        if (p : ℕ) + (c : ℕ) * N < M then g (((p : ℕ) + (c : ℕ) * N : ℕ) : ZMod M) else 0 := by
  have h1 :
      ∑ k ∈ range (C * N), (if k < M then g (k : ZMod M) else 0) =
        ∑ k ∈ range M, g (k : ZMod M) := by
    have hsplit : C * N = M + (C * N - M) := (Nat.add_sub_of_le hM).symm
    rw [hsplit, sum_range_add]
    have hfirst :
        ∑ k ∈ range M, (if k < M then g (k : ZMod M) else 0) =
          ∑ k ∈ range M, g (k : ZMod M) :=
      sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
    have hsecond :
        ∑ k ∈ range (C * N - M), (if M + k < M then g ((M + k : ℕ) : ZMod M) else 0) = 0 :=
      sum_eq_zero fun k _ => if_neg (by linarith)
    rw [hfirst, hsecond, add_zero]
  rw [sum_zmod_eq_sum_range, ← h1, sum_range_mul_eq, sum_comm]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

end Packing

end UnitPacking

-- ===== Packed.lean =====
/-!
The physical summation indices in each attention layer range over Fin N.
All C slots are parallel features. The only condition on C is C*N ≥ M.
This file treats the analytic (real-valued) score and the input value retained
at its own position. The perturbation theorem covers implementation error.
-/
noncomputable section UnitPacked
open Finset PhaseKernel Transforms
namespace Packed
variable {N M C L : ℕ}

structure Split (N : ℕ) where
  left : Finset (Fin N)
  right : Finset (Fin N)
  disjoint : Disjoint left right
  cover : left ∪ right = univ
  leftpos : 0 < (#left : ℝ)
  rightpos : 0 < (#right : ℝ)

def heads (g : Split N) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  ∑ h ∈ range (48*L + 1), weight L h *
    (recovered g.left (fun j => logit L a (b j) h) v (#g.right) +
     recovered g.right (fun j => logit L a (b j) h) v (#g.left))

theorem heads_eq (g : Split N) (L : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    heads g L a b v = transform L a b v := by
  unfold heads transform
  refine sum_congr rfl fun h _ => ?_
  rw [head_pair _ _ g.disjoint g.cover g.leftpos g.rightpos]

def indexOf (p : Fin N) (c : Fin C) : ℕ := p.val + c.val * N

def channel {N : ℕ} (L : ℕ) (a : ZMod M) (v : ZMod M → ℂ) (c : Fin C) : ℂ :=
  transform L a (fun p : Fin N => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then v (indexOf p c : ZMod M) else 0)

theorem channels_eq [NeZero M] (hc : M ≤ C * N) (L : ℕ) (a : ZMod M) (v : ZMod M → ℂ) :
    ∑ c : Fin C, channel (N:=N) L a v c = transform L a id v := by
  simp only [channel, expanded, id_eq]
  rw [Packing.sum_zmod_packed hc (fun j => kernel L M a.val (ZMod.val j) * v j), sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun c _ => ?_
  unfold indexOf
  split <;> simp

def raw (g : Split N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  (∑ c : Fin C, heads g L (x i) (fun p => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then
       (heads g L (indexOf p c : ZMod M) x (fun _ => 1))^2 else 0)) / (M:ℂ)

theorem raw_eq [NeZero M] (g : Split N) (hc : M ≤ C*N) (L : ℕ)
    (x : Fin N → ZMod M) (i : Fin N) :
    raw g L C x i = TwoRound.last L x i (fun r => (TwoRound.first L x r)^2) := by
  simp only [raw, heads_eq, TwoRound.last, TwoRound.first]
  rw [← channels_eq hc]
  rfl

/-- Exact decisions from two rounds of packed, normalized real-score heads. -/
theorem decision [NeZero M] (g : Split N) (hL : 2 ≤ L) (hN : N ≤ 2^L)
    (hM : M ≤ 2^L) (hc : M ≤ C*N) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (raw g L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [raw_eq g hc]
  exact TwoRound.decision hL hN hM x i

/-- Add the C channel errors, divide by M, and account for the final rounding.
The last hypothesis is a bound on local rounding after adding exact-grid words. -/
theorem merge [NeZero M] {R : ℝ} (hr : 4 ≤ R) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) (B : ZMod M → ℂ) (out : Fin C → ℂ) (y : ℂ)
    (h : ∀ c, ‖out c - channel (N:=N) L (x i) B c‖ ≤ 2/R^24)
    (hy : ‖y - (∑ c, out c) / (M:ℂ)‖ ≤ 2/R^24) :
    ‖y - TwoRound.last L x i B‖ ≤ 2/R^23 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hp : 0 < R := by linarith
  have hs : ‖(∑ c, out c)/(M:ℂ) - TwoRound.last L x i B‖ ≤ 2/R^24 := by
    rw [TwoRound.last, ← channels_eq hc, ← sub_div, ← sum_sub_distrib, norm_div,
      Complex.norm_natCast, div_le_iff₀ hm, mul_comm]
    calc
      _ ≤ ∑ _ : Fin C, (2:ℝ)/R^24 := norm_sum_le_of_le _ (fun c _ => h c)
      _ = (C:ℝ) * (2/R^24) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ c, out c) / (M:ℂ)) _).trans
    ((add_le_add hy hs).trans ?_)
  field_simp
  linarith

end Packed

end UnitPacked

-- ===== Balanced.lean =====
/-! Public position split used by both attention layers. -/
noncomputable section UnitBalanced
open Finset
namespace Balanced

structure Groups (N : ℕ) extends Packed.Split N where
  left_big : N ≤ 3 * #left
  right_big : N ≤ 3 * #right

variable {N : ℕ}

def halves (hn : 2 ≤ N) : Groups N := by
  let g := Iio (⟨N/2, by omega⟩ : Fin N)
  have hl : #g = N/2 := Fin.card_Iio _
  have hr : #gᶜ = N - N/2 := by rw [card_compl, Fintype.card_fin, hl]
  refine ⟨⟨g, gᶜ, ?_, union_compl g, ?_, ?_⟩, ?_, ?_⟩
  · exact disjoint_compl_right
  · rw [Nat.cast_pos]; omega
  · rw [Nat.cast_pos]; omega
  · change N ≤ 3 * #g
    omega
  · change N ≤ 3 * #gᶜ
    omega

theorem card_pair (g : Groups N) : #g.left + #g.right = N := by
  rw [← card_union_of_disjoint g.disjoint, g.cover, card_fin]

theorem one_le {s : Finset (Fin N)} (h : 0 < (#s : ℝ)) : 1 ≤ (#s : ℝ) := by
  rw [Nat.cast_pos] at h
  exact_mod_cast h

end Balanced

end UnitBalanced

-- ===== FixedHeads.lean =====
/-!
All-rounding version of a pair of softmax heads, including the two signed
value coordinates and the reference flag. Products inside the local map can
be computed exactly on twice as many fractional bits and then truncated.
-/
noncomputable section UnitFixedHeads
open Finset Grid Transforms FixedScores Balanced PhaseKernel
namespace FixedHeads
variable {N M L : ℕ} {R : ℝ}

def coord (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e v : Fin N → ℝ) : ℝ :=
  let D := b + ∑ j ∈ s, e j
  let p := fun j => q R (e j / D)
  let a := b * q R (1 / D)
  let u := ∑ j ∈ s, q R (p j * v j)
  q R (b * u / a)

theorem coord_err (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hn : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b)
    {t v e : Fin N → ℝ}
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, |v j| ≤ 4*R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    |coord R s b e v - SoftmaxSums.unnormSum s t v| ≤ R^13/R^192 := by
  let D := b + ∑ j ∈ s, e j
  let p := fun j => q R (e j / D)
  let a := b * q R (1 / D)
  let u := ∑ j ∈ s, q R (p j * v j)
  refine Coord.bound (p:=p) (a:=a) (r:=u) (e:=e) hr hb hn hf (fun j _ => ht j)
    (fun j _ => hv j) (fun j _ => he0 j) (fun j _ => he j)
    (fun j _ => q_err hr _) ?_ ?_ (q_err hr _)
  · change |b * q R (1 / D) - b / D| ≤ b / R^192
    rw [show b / D = b * (1 / D) by ring, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ b by linarith)]
    exact (mul_le_mul_of_nonneg_left (q_err hr _) (by linarith : 0 ≤ b)).trans_eq (by ring)
  · unfold u
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, (1:ℝ) / R^192 := sum_le_sum fun _ _ => q_err hr _
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

def side (R : ℝ) (s : Finset (Fin N)) (b : ℝ) (e : Fin N → ℝ)
    (v : Fin N → ℂ) : ℂ :=
  (coord R s b e (fun j => (v j).re) : ℂ) +
  (coord R s b e (fun j => (v j).im) : ℂ) * Complex.I

theorem side_err (hr : 4 ≤ R) {s : Finset (Fin N)} {b : ℝ}
    (hb : 1 ≤ b) (hn : (#s:ℝ) + b ≤ R) (hf : ((#s:ℝ) + b)/3 ≤ b)
    {t e : Fin N → ℝ} {v : Fin N → ℂ}
    (ht : ∀ j, t j ≤ 0) (hv : ∀ j, ‖v j‖ ≤ 4*R^2)
    (he0 : ∀ j, 0 ≤ e j) (he : ∀ j, |e j - Real.exp (t j)| ≤ R^3/R^192) :
    ‖side R s b e v - recovered s t v b‖ ≤ R^13/R^192 + R^13/R^192 := by
  have hu := coord_err hr hb hn hf ht (v:=fun j => (v j).re)
    (fun j => (Complex.abs_re_le_norm _).trans (hv j)) he0 he
  have hw := coord_err hr hb hn hf ht (v:=fun j => (v j).im)
    (fun j => (Complex.abs_im_le_norm _).trans (hv j)) he0 he
  have bp : 0 < b := by linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simpa [side, recovered, SoftmaxSums.recover_unnormSum bp] using add_le_add hu hw

def approxMoment (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (h : ℕ) : ℂ :=
  let e := fun j => mass R L a (b j) h
  side R g.left (#g.right) e v + side R g.right (#g.left) e v

theorem moment_err [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4 * R^2) (h : ℕ) :
    ‖approxMoment g R L a b v h - moment L a b v h‖ ≤ 1/R^170 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hp : 0 < R := by linarith
  have hc : (#g.left:ℝ) + #g.right = (N:ℝ) := by exact_mod_cast card_pair g
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hl : (N:ℝ) ≤ 3 * (#g.left:ℝ) := by exact_mod_cast g.left_big
  have hr' : (N:ℝ) ≤ 3 * (#g.right:ℝ) := by exact_mod_cast g.right_big
  have hu := side_err (s:=g.left) hr (one_le g.rightpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => mass_nonneg hr a (b j) h) (fun j => mass_error hL hR hm a (b j) h)
  have hw := side_err (s:=g.right) hr (one_le g.leftpos) (by linarith) (by linarith)
    (fun j => score_nonpos a (b j) L h) hv
    (fun j => mass_nonneg hr a (b j) h) (fun j => mass_error hL hR hm a (b j) h)
  rw [← head_pair g.left g.right g.disjoint g.cover g.leftpos g.rightpos]
  unfold approxMoment
  dsimp only
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hu hw).trans ?_)
  have h9 : 4 ≤ R^9 := hr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by decide))
  field_simp
  linarith

end FixedHeads

end UnitFixedHeads

-- ===== FixedRow.lean =====
/-! A complete fixed-point transform row, prior to the pointwise square. -/
noncomputable section UnitFixedRow
open Finset Grid PhaseKernel Transforms Balanced FixedHeads
namespace FixedRow
variable {R : ℝ} {L N M : ℕ}

def run (g : Groups N) (R : ℝ) (L : ℕ) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), qc R (weight L h) * approxMoment g R L a b v h)

lemma eps {d : ℕ} (hr : 4 ≤ R) (hd : d ≤ 190) :
    2/R^192 ≤ 1/R^d := by
  have h1 : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  calc
    _ ≤ R/R^192 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 1/R^191 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))

lemma weight_err (hr : 4 ≤ R) (z : ℂ) :
    ‖qc R z - z‖ ≤ 1/R^190 := (qc_err hr z).trans (eps hr le_rfl)

theorem error [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (a : ZMod M) (b : Fin N → ZMod M)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*R^2) :
    ‖run g R L a b v - transform L a b v‖ ≤ 2/R^24 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have hmom : ∀ h, ‖moment L a b v h‖ ≤ R^5 := by
    intro h
    have hb := moment_bound (L:=L) a b v _ hv h
    rw [Fintype.card_fin] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_right hn' (show 0 ≤ 4*R^2 by positivity)).trans ?_)
    calc
      _ = 4 * R^3 := by ring
      _ ≤ R^2 * R^3 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (by linarith) 3)
      _ = R^5 := by ring
  exact row_roundoff hL hR a b v (fun h => qc R (weight L h))
    (approxMoment g R L a b v) _ (fun h _ => hmom h) (fun _ _ => weight_err hr _)
    (fun h _ => moment_err g hL hR hn hm a b v hv h) ((qc_err hr _).trans (eps hr (by decide)))

end FixedRow

end UnitFixedRow

-- ===== FixedMatch.lean =====
/-!
Main correctness result for the fully specified dyadic formulas.
N token rows with positions, two layers, C channels. Each channel has
two groups of 48*L+1 heads. The sole local access to the input value
in layer two can be implemented by the copy operation below.
-/
noncomputable section UnitFixedMatch
open Finset Grid Balanced FixedRow Packed Match3
namespace FixedMatch
variable {N M L C : ℕ} {R : ℝ}

def stageOne (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  run g R L r x (fun _ => 1)

def square (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (r : ZMod M) : ℂ :=
  qc R ((stageOne g R L x r)^2)

def stageTwo (g : Groups N) (R : ℝ) (L : ℕ) (x : Fin N → ZMod M) (i : Fin N)
    (c : Fin C) : ℂ :=
  run g R L (x i) (fun p => (indexOf p c : ZMod M))
    (fun p => if indexOf p c < M then square g R L x (indexOf p c : ZMod M) else 0)

def result (g : Groups N) (R : ℝ) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  qc R ((∑ c : Fin C, stageTwo g R L x i c) / (M:ℂ))

theorem first_stage [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖stageOne g R L x r - TwoRound.first L x r‖ ≤ 2/R^24 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  exact FixedRow.error g hL hR hn hm r x _ (fun _ => by rw [norm_one]; nlinarith)

theorem square_size [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (r : ZMod M) :
    ‖square g R L x r‖ ≤ 4*R^2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  have hn' : (N:ℝ) ≤ R := by rw [hR]; exact_mod_cast hn
  have he := TwoRound.first_error (by omega : 0 < L) hm x r
  rw [← hR] at he
  have hA := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (first_stage g hL hR hn hm x r) he).trans (Margins.first hr hn'))
  have hnorm : ‖stageOne g R L x r‖ ≤ R + 1/R^8 := by
    linarith [spectrum_bound x r, norm_sub_norm_le (stageOne g R L x r) (Match3.spectrum x r)]
  have hq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hd := (norm_sub_norm_le (square g R L x r) ((stageOne g R L x r)^2)).trans
    ((qc_err hr _).trans (eps hr (show 8 ≤ 190 by decide)))
  rw [norm_pow] at hd
  linarith [Margins.size hr]

theorem second_stage [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (x : Fin N → ZMod M) (i : Fin N) (c : Fin C) :
    ‖stageTwo g R L x i c - channel (N:=N) L (x i) (square g R L x) c‖ ≤ 2/R^24 := by
  unfold stageTwo channel
  apply FixedRow.error g hL hR hn hm
  intro j
  split
  · exact square_size g hL hR hn hm x _
  · rw [norm_zero]; positivity

/-- All positions are within half a unit of the exact ordered pair count. -/
theorem count_error [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    ‖result g R L C x i - (count x i : ℂ)‖ < 1/2 := by
  have hr : 4 ≤ R := hR.symm ▸ HeadError.four_le_two_pow hL
  apply TwoRound.robust_count hL hR hn hm x i (stageOne g R L x) (square g R L x)
  · exact first_stage g hL hR hn hm x
  · intro r
    exact (qc_err hr _).trans (eps hr (by decide))
  · exact merge hr hc hc' x i _ _ _ (second_stage g hL hR hn hm x i)
      ((qc_err hr _).trans ((eps hr (show 24 ≤ 190 by decide)).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))))

/-- The finite-precision formula for arbitrary allowed channel counts. -/
theorem decision [NeZero M] (g : Groups N) (hL : 2 ≤ L) (hR : R = (2:ℝ)^L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (result g R L C x i).re ↔ ∃ j k, x i + x j + x k = 0 :=
  threshold x i _ (count_error g hL hR hn hm hc hc' x i)

/-- Public N determines everything. No unspecified approximation hypotheses. -/
def bits (N : ℕ) := max 2 (Nat.clog 2 (2*N))

theorem two_slots [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (result (halves hn) ((2:ℝ)^bits N) (bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  have hL : 2 ≤ bits N := le_max_left _ _
  have hM : 2*N ≤ 2 ^ bits N := (Nat.le_pow_clog (by decide : 1 < 2) (2*N)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  exact decision (halves hn) hL rfl (by omega) hM le_rfl (by omega) x i

/-- An additional head with score -192 L (i-j)^2 has exactly the identity
mass matrix after truncation, so its normalized weights also equal identity. -/
theorem copy (hL : 2 ≤ L) (hR : R = (2:ℝ)^L) (i : Fin N)
    (v : Fin N → ℝ) :
    let a := fun j : Fin N => q R (Real.exp (-192 * (L : ℝ) * ((i.val : ℝ) - (j.val : ℝ))^2))
    (∑ j, a j * v j) / (∑ j, a j) = v i := by
  dsimp only
  simp only [q_exp_indicator hL hR, Fin.val_inj]
  simp

end FixedMatch

end UnitFixedMatch

-- ===== FullHead.lean =====
/-!
Finite-precision softmax attention head over all `N` token positions, and its
exact equivalence under a disjoint partition `(g, r)` of `univ` to the masked
coordinate formula `FixedHeads.coord`.
-/

noncomputable section UnitFullHead
open Grid Finset FixedHeads

namespace FullHead

def head {N : ℕ} (R : ℝ) (t v : Fin N → ℝ) : ℝ :=
  let e := fun j => q R (Real.exp (t j))
  let Z := ∑ j, e j
  ∑ j, q R (q R (e j / Z) * v j)

private theorem q_zero (R : ℝ) : q R 0 = 0 := by
  simp [q]

private theorem q_idem {R : ℝ} (h : q R 1 = 1) (x : ℝ) : q R (q R x) = q R x := by
  have hR : R ^ 192 ≠ 0 := by
    intro h0
    simp [q, h0] at h
  unfold q
  rw [div_mul_cancel₀ _ hR, Int.floor_intCast]

theorem grid_one (L : ℕ) : q ((2:ℝ)^L) 1 = 1 := by
  unfold q
  rw [one_mul]
  have hint : ((2 : ℝ) ^ L) ^ 192 = (((2 ^ L) ^ 192 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hint, Int.floor_natCast, Int.cast_natCast]
  exact div_self (by positivity)

theorem masked {N : ℕ} (R : ℝ) (h : q R 1 = 1) (g r : Finset (Fin N))
    (hd : Disjoint g r) (hc : g ∪ r = univ) (t v : Fin N → ℝ) :
    let s := fun j => if j ∈ g then t j else 0
    let b : ℝ := (r.card : ℝ)
    q R (b * head R s (fun j => if j ∈ g then v j else 0) /
      head R s (fun j => if j ∈ g then 0 else 1)) =
    FixedHeads.coord R g b (fun j => q R (Real.exp (t j))) v := by
  intro s b
  let e : Fin N → ℝ := fun j => q R (Real.exp (t j))
  let es : Fin N → ℝ := fun j => q R (Real.exp (s j))
  let D : ℝ := b + ∑ j ∈ g, e j
  have hes_g : ∀ j ∈ g, es j = e j := by
    intro j hj
    simp [es, e, s, hj]
  have hes_r : ∀ j ∈ r, es j = 1 := by
    intro j hj
    have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
    simp [es, s, hjg, h]
  have hZ : ∑ j : Fin N, es j = D := by
    rw [← hc, sum_union hd, sum_congr rfl hes_g, sum_congr rfl hes_r, sum_const,
      nsmul_eq_mul, mul_one, add_comm]
  have hnum : head R s (fun j => if j ∈ g then v j else 0) =
      ∑ j ∈ g, q R (q R (e j / D) * v j) := by
    unfold head
    change ∑ j : Fin N, q R (q R (es j / ∑ k : Fin N, es k) * (if j ∈ g then v j else 0)) = _
    rw [hZ, ← hc, sum_union hd]
    have hg : ∑ j ∈ g, q R (q R (es j / D) * (if j ∈ g then v j else 0)) =
        ∑ j ∈ g, q R (q R (e j / D) * v j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hes_g j hj, if_pos hj]
    have hr : ∑ j ∈ r, q R (q R (es j / D) * (if j ∈ g then v j else 0)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
      rw [if_neg hjg, mul_zero, q_zero]
    rw [hg, hr, add_zero]
  have hden : head R s (fun j => if j ∈ g then 0 else 1) = b * q R (1 / D) := by
    unfold head
    change ∑ j : Fin N, q R (q R (es j / ∑ k : Fin N, es k) * (if j ∈ g then 0 else 1)) = _
    rw [hZ, ← hc, sum_union hd]
    have hg : ∑ j ∈ g, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [if_pos hj, mul_zero, q_zero]
    have hr : ∑ j ∈ r, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = b * q R (1 / D) := by
      have hterm : ∀ j ∈ r, q R (q R (es j / D) * (if j ∈ g then 0 else 1)) = q R (1 / D) := by
        intro j hj
        have hjg : j ∉ g := Finset.disjoint_right.mp hd hj
        rw [hes_r j hj, if_neg hjg, mul_one, q_idem h]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    rw [hg, hr, zero_add]
  rw [hnum, hden]
  rfl

end FullHead

end UnitFullHead

-- ===== Network.lean =====
/-!
End-to-end formula for the two rounds. All communication is via FullHead.head,
which takes an N-vector of dot-product scores and an N-vector of values.
Real heads with identical scores are coordinates of one vector-valued head.
The stored position may equivalently be copied along with the original token.

Fixed-point grid truncation is exact in this formalization. The conversion
to matrices, allocation of coordinates, and integer range count are described
in the accompanying note.
-/
noncomputable section UnitNetwork
open Finset Grid FullHead FixedScores BinaryPhase Balanced Packed
namespace Network
variable {N M C L : ℕ} {R : ℝ}

def logits (g : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (j : Fin N) : ℝ :=
  ∑ t ∈ range L,
    (q R (slope L M h) * (bit a.val t : ℝ)) *
    (if j ∈ g then (((2^t * (b j).val) % M : ℕ) : ℝ) else 0)

theorem logits_eq (g : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) :
    logits g R L h a b = fun j => if j ∈ g then score R L a (b j) h else 0 := by
  funext j
  by_cases hj : j ∈ g <;> simp [logits, hj, FixedScores.dot]

/-- A coordinate of one normalized head followed by row-local recovery. -/
def component (g r : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℝ) : ℝ :=
  let t := logits g R L h a b
  let z := head R t (fun j => if j ∈ g then 0 else 1)
  let y := head R t (fun j => if j ∈ g then v j else 0)
  q R ((#r:ℝ) * y / z)

def pair (g r : Finset (Fin N)) (R : ℝ) (L h : ℕ) (a : ZMod M)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  (component g r R L h a b (fun j => (v j).re) : ℂ) +
  (component g r R L h a b (fun j => (v j).im) : ℂ) * Complex.I

theorem pair_eq (g r : Finset (Fin N)) (hd : Disjoint g r) (hc : g ∪ r = univ)
    (ho : q R 1 = 1) (L h : ℕ) (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    pair g r R L h a b v = FixedHeads.side R g (#r)
      (fun j => mass R L a (b j) h) v := by
  have he : ∀ u : Fin N → ℝ, component g r R L h a b u = FixedHeads.coord R g (#r)
      (fun j => mass R L a (b j) h) u := by
    intro u
    unfold component
    rw [logits_eq]
    exact masked R ho g r hd hc (fun j => score R L a (b j) h) u
  simp only [pair, he, FixedHeads.side]

def bank (g : Groups N) (R : ℝ) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) : ℂ :=
  qc R (∑ h ∈ range (48*L+1), qc R (PhaseKernel.weight L h) *
    (pair g.left g.right R L h a b v + pair g.right g.left R L h a b v))

theorem bank_eq (g : Groups N) (ho : q R 1 = 1) (L : ℕ)
    (a : ZMod M) (b : Fin N → ZMod M) (v : Fin N → ℂ) :
    bank g R L a b v = FixedRow.run g R L a b v := by
  have hswap : g.right ∪ g.left = univ := by rw [union_comm, g.cover]
  simp only [bank, pair_eq _ _ g.disjoint g.cover ho,
    pair_eq _ _ g.disjoint.symm hswap ho, FixedRow.run, FixedHeads.approxMoment]

def keep (L : ℕ) (i : Fin N) (x : Fin N → ℕ) : ℕ :=
  ⌊head ((2:ℝ)^L) (fun j : Fin N => -192 * (L:ℝ) * ((i.val:ℝ) - j.val)^2)
      (fun j => (x j:ℝ))⌋₊

theorem truncate_nat (L a : ℕ) : q ((2:ℝ)^L) a = a := by
  unfold q
  have he : ((2:ℝ)^L)^192 = (((2^L)^192 : ℕ) : ℝ) := by push_cast; rfl
  rw [he, ← Nat.cast_mul, Int.floor_natCast, Int.cast_natCast, Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]

theorem keep_eq (hL : 2 ≤ L) (i : Fin N) (x : Fin N → ℕ) : keep L i x = x i := by
  simp only [keep, head, q_exp_indicator hL rfl, Fin.val_inj]
  have hz : q ((2:ℝ)^L) 0 = 0 := by simp [q]
  simp only [sum_ite_eq, mem_univ, if_true, div_one]
  rw [sum_eq_single i]
  · simp [grid_one, truncate_nat]
  · intro j _ h
    simp [Ne.symm h, hz]
  · simp

/-- A real-data row with C frequency slots. The square is local. -/
def middle (g : Groups N) (L : ℕ) (x : Fin N → ZMod M) (p : Fin N) (c : Fin C) : ℂ :=
  let R := (2:ℝ)^L
  let r := keep L p Fin.val + c.val * N
  if r < M then qc R ((bank g R L (indexOf p c : ZMod M) x (fun _ => 1))^2) else 0

/-- The 2nd bank uses only locally retained data and first-layer results. -/
def compute (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  let R := (2:ℝ)^L
  let a : ZMod M := (keep L i (fun j => (x j).val) : ZMod M)
  qc R ((∑ c : Fin C, bank g R L a
    (fun p => ((keep L p Fin.val + c.val * N : ℕ) : ZMod M))
    (fun p => middle g L x p c)) / (M:ℂ))

theorem compute_eq [NeZero M] (g : Groups N) (hL : 2 ≤ L)
    (x : Fin N → ZMod M) (i : Fin N) :
    compute g L C x i = FixedMatch.result g ((2:ℝ)^L) L C x i := by
  simp only [compute, middle, keep_eq hL, ZMod.natCast_zmod_val, bank_eq g (grid_one L),
    FixedMatch.result, FixedMatch.stageTwo, FixedMatch.square, FixedMatch.stageOne, indexOf]

theorem all_moduli [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L) (hn' : N ≤ 2^L)
    (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (compute (halves hn) L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [compute_eq _ hL]
  exact FixedMatch.decision _ hL rfl hn' hm hc hc' x i

/-- Main theorem. Two frequency slots at every position suffice for modulus 2N. -/
theorem match3 [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (compute (halves hn) (FixedMatch.bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  rw [compute_eq _ (show 2 ≤ FixedMatch.bits N from le_max_left _ _)]
  exact FixedMatch.two_slots hn x i

end Network

end UnitNetwork

-- ===== RealHead.lean =====
noncomputable section UnitRealHead
open Finset Grid

namespace RealHead

def head {N : ℕ} (R : ℝ) (t v : Fin N → ℝ) : ℝ :=
  q R ((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j))

def keep {N : ℕ} (L : ℕ) (i : Fin N) (x : Fin N → ℕ) : ℕ :=
  ⌊head ((2:ℝ)^L) (fun j : Fin N => -192 * (L:ℝ) * ((i.val:ℝ) - j.val)^2)
      (fun j => (x j:ℝ)) + 1/2⌋₊

theorem keep_eq {N L : ℕ} (hL : 2 ≤ L) (hn : N ≤ 2^L) (i : Fin N) (x : Fin N → ℕ)
    (hx : ∀ j, x j ≤ 2^L) : keep L i x = x i := by
  let R : ℝ := (2 : ℝ) ^ L
  let t : Fin N → ℝ := fun j => -192 * (L : ℝ) * ((i.val : ℝ) - j.val) ^ 2
  let e : Fin N → ℝ := fun j => Real.exp (t j)
  let Z : ℝ := ∑ j : Fin N, e j
  let u : ℝ := (∑ j : Fin N, e j * (x j : ℝ)) / Z
  have hR4 : (4 : ℝ) ≤ R := by
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hL
    norm_num at hpow
    exact hpow
  have hRpos : (0 : ℝ) < R := by linarith
  have hR192_pos : (0 : ℝ) < R ^ 192 := pow_pos hRpos 192
  have hei : e i = 1 := by
    simp [e, t]
  have he_nonneg : ∀ j : Fin N, 0 ≤ e j := fun j => (Real.exp_pos _).le
  have hZ1 : (1 : ℝ) ≤ Z := by
    have hle : e i ≤ ∑ j ∈ (univ : Finset (Fin N)), e j :=
      single_le_sum (fun j _ => he_nonneg j) (mem_univ i)
    simpa [Z, hei] using hle
  have hZpos : (0 : ℝ) < Z := by linarith
  have he_off : ∀ j : Fin N, j ≠ i → e j ≤ 1 / R ^ 192 := by
    intro j hji
    have hval : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    have hq0 : q R (e j) = 0 := by
      simpa [e, t, hval] using q_exp_indicator hL (rfl : R = (2 : ℝ) ^ L) i.val j.val
    have herr := q_err hR4 (e j)
    rw [hq0, zero_sub, abs_neg, abs_of_nonneg (he_nonneg j)] at herr
    exact herr
  have hterm : ∀ j : Fin N, |e j * ((x j : ℝ) - (x i : ℝ))| ≤ (1 / R ^ 192) * R := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [sub_self, mul_zero, abs_zero]
      positivity
    · have hxj : (x j : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hx j
      have hxi : (x i : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hx i
      have hdiff : |(x j : ℝ) - (x i : ℝ)| ≤ R := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x j), Nat.cast_nonneg (α := ℝ) (x i)]
      rw [abs_mul, abs_of_nonneg (he_nonneg j)]
      exact mul_le_mul (he_off j hji) hdiff (abs_nonneg _) (by positivity)
  have hsum_bound : |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| ≤ R ^ 2 / R ^ 192 := by
    have hN : (N : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hn
    calc |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))|
        ≤ ∑ j : Fin N, |e j * ((x j : ℝ) - (x i : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (1 / R ^ 192) * R := sum_le_sum (fun j _ => hterm j)
      _ = (N : ℝ) * ((1 / R ^ 192) * R) := by simp
      _ ≤ R * ((1 / R ^ 192) * R) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = R ^ 2 / R ^ 192 := by ring
  have hu_diff : u - (x i : ℝ) = (∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))) / Z := by
    have hsub :
        (∑ j : Fin N, e j * (x j : ℝ)) - Z * (x i : ℝ) =
          ∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ)) := by
      simp only [Z, sum_mul, ← sum_sub_distrib, mul_sub]
    dsimp [u]
    rw [div_sub' hZpos.ne', hsub]
  have hu_err : |u - (x i : ℝ)| ≤ R ^ 2 / R ^ 192 := by
    rw [hu_diff, abs_div, abs_of_pos hZpos]
    calc |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| / Z
        ≤ |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hZ1
      _ = |∑ j : Fin N, e j * ((x j : ℝ) - (x i : ℝ))| := div_one _
      _ ≤ R ^ 2 / R ^ 192 := hsum_bound
  have htotal : |q R u - (x i : ℝ)| < 1 / 2 := by
    have htri : |q R u - (x i : ℝ)| ≤ |q R u - u| + |u - (x i : ℝ)| := by
      have : q R u - (x i : ℝ) = (q R u - u) + (u - (x i : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    have hqerr : |q R u - u| ≤ 1 / R ^ 192 := q_err hR4 u
    have hR3_le : R ^ 3 ≤ R ^ 192 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hsmall : (1 + R ^ 2) / R ^ 192 < 1 / 2 := by
      rw [div_lt_div_iff₀ hR192_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hadd : 1 / R ^ 192 + R ^ 2 / R ^ 192 = (1 + R ^ 2) / R ^ 192 := by ring
    linarith
  have habs := abs_lt.mp htotal
  change ⌊q R u + 1 / 2⌋₊ = x i
  rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) (x i)])]
  constructor <;> linarith

end RealHead

end UnitRealHead

-- ===== RealLower.lean =====
/-!
Exact softmax with arbitrary real logits and values, followed by a
monotone scalar quantizer per exposed coordinate. The readout can be
arbitrary. The sequence in the reduction is assembled from two inputs
according to any fixed partition of its positions.
-/
noncomputable section UnitRealLower
namespace RealLower
open Finset DisjointCounts RatioProtocol

variable {N n p : ℕ} {T I : Type}

def assemble (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (a b : Bits n) (j : Fin N) := if j ∈ S then l a j else r b j

def mean (t v : Fin N → T → ℝ) (x : Fin N → T) : ℝ :=
  (∑ j, Real.exp (t j (x j)) * v j (x j)) / ∑ j, Real.exp (t j (x j))

def sumAt (S : Finset (Fin N)) (u : Bits n → Fin N → T) (f : Fin N → T → ℝ)
    (a : Bits n) : ℝ := ∑ j ∈ S, f j (u a j)

theorem split (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (a b : Bits n) (f : Fin N → T → ℝ) :
    ∑ j, f j (assemble S l r a b j) = sumAt S l f a + sumAt Sᶜ r f b := by
  rw [← Finset.sum_add_sum_compl S]
  unfold sumAt
  congr 1
  · exact sum_congr rfl fun j hj => by simp [assemble, hj]
  · exact sum_congr rfl fun j hj => by simp [assemble, mem_compl.mp hj]

theorem comparable [NeZero N] (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (t v : Fin N → T → ℝ) :
    Comparable (fun a b => mean t v (assemble S l r a b)) := by
  let f := fun j u => Real.exp (t j u) * v j u
  let w := fun j u => Real.exp (t j u)
  have pos : ∀ a b, 0 < sumAt S l w a + sumAt Sᶜ r w b := by
    intro a b
    rw [← split]
    exact sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  have h := ratio (sumAt S l f) (sumAt S l w) (sumAt Sᶜ r f) (sumAt Sᶜ r w) pos
  change Comparable (fun a b =>
    (∑ j, f j (assemble S l r a b j)) / ∑ j, w j (assemble S l r a b j))
  simp_rw [split]
  exact h

theorem lower [NeZero N] [Fintype I] (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (t v : I → Fin N → T → ℝ) (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hq : ∀ i, Monotone (q i))
    (hp : ∀ i, Fits (fun a b => mean (t i) (v i) (assemble S l r a b)) (q i) p)
    (hs : ∀ a b, out (fun i => q i (mean (t i) (v i) (assemble S l r a b))) ↔ meets a b) :
    n ≤ 256 * (Fintype.card I * p) :=
  RatioProtocol.lower _ q out (fun i => comparable S l r (t i) (v i)) hq hp hs

theorem monotone {R : ℝ} (hR : 0 < R) : Monotone (Grid.q R) := by
  intro x y h
  have hpow : 0 ≤ R^192 := (pow_pos hR _).le
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.floor_mono
    (mul_le_mul_of_nonneg_right h hpow))) hpow

/-- The grid-rounded exact weighted mean from the matrix upper bound. -/
theorem grid [NeZero N] [Fintype I] (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (R : ℝ) (hR : 0 < R) (t v : I → Fin N → T → ℝ) (out : (I → ℝ) → Prop)
    (hp : ∀ i, Fits (fun a b => mean (t i) (v i) (assemble S l r a b)) (Grid.q R) p)
    (hs : ∀ a b, out (fun i => RealHead.head R
      (fun j => t i j (assemble S l r a b j)) (fun j => v i j (assemble S l r a b j))) ↔
      meets a b) :
    n ≤ 256 * (Fintype.card I * p) :=
  lower S l r t v (fun _ => Grid.q R) out (fun _ => monotone hR) hp hs

end RealLower

end UnitRealLower

-- ===== SparseLayer.lean =====
noncomputable section UnitSparseLayer
namespace SparseLayer
open Finset

def select {I : Type} [DecidableEq I] (i : I) (c : ℝ) : I → ℝ :=
  fun k => if k = i then c else 0

def project {I : Type} [Fintype I] (x a : I → ℝ) : ℝ :=
  ∑ i, x i * a i

@[simp] theorem project_select {I : Type} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (i : I) (c : ℝ) :
    project x (select i c) = x i * c := by
  simp [project, select]

@[simp] theorem project_zero {I : Type} [Fintype I] (x : I → ℝ) :
    project x (fun _ => 0) = 0 := by
  simp [project]

def layer {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H]
    (R : ℝ) (Q K : H → J → I → ℝ) (V : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (o : O) : ℝ :=
  ∑ h, FullHead.head R
    (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
    (fun j => project (X j) (V h o))

def route {I H O : Type} [DecidableEq H] (W : H → O → I → ℝ) (h : H) (o : H × O) : I → ℝ :=
  if h = o.1 then W h o.2 else fun _ => 0

theorem layer_route {N : ℕ} {I J H O : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    (R : ℝ) (Q K : H → J → I → ℝ) (W : H → O → I → ℝ) (X : Fin N → I → ℝ)
    (i : Fin N) (h : H) (o : O) :
    layer R Q K (route W) X i (h, o) =
      FullHead.head R
        (fun j => ∑ t, project (X i) (Q h t) * project (X j) (K h t))
        (fun j => project (X j) (W h o)) := by
  unfold layer
  rw [Finset.sum_eq_single h]
  · simp [route]
  · intro h' _ hh'
    simp [route, hh', FullHead.head, Grid.q]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

end SparseLayer

end UnitSparseLayer

-- ===== PosFree.lean =====
/-!
Position-free matrix attention. All maps operate on one row, with no
index argument. The scalar primitive specifies where rounding occurs.
Matrices are square, and heads are summed before the next local map.
-/
noncomputable section UnitPosFree
namespace PosFree
open Finset SparseLayer

structure Primitive where
  eval : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  zero : ∀ {n : ℕ} (t : Fin n → ℝ), eval t (fun _ => 0) = 0

def exactMean (q : ℝ → ℝ) (hq : q 0 = 0) : Primitive where
  eval t v := q ((∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j))
  zero t := by simp [hq]

def outputGrid (R : ℝ) := exactMean (Grid.q R) (by simp [Grid.q])

def fixed (R : ℝ) : Primitive where
  eval t v := FullHead.head R t v
  zero t := by simp [FullHead.head,Grid.q]

abbrev Row (F : Type) := F → ℝ

structure Block (F H : Type) where
  Q : H → F → Row F
  K : H → F → Row F
  V : H → F → Row F
  act : Row F → Row F

structure Model (F H : Type) where
  embed : ℕ → Row F
  blocks : List (Block F H)
  read : Row F → ℕ

variable {F H : Type} [Fintype F] [Fintype H] {n : ℕ}

def score (A : Block F H) (h : H) (u v : Row F) : ℝ :=
  ∑ a, project u (A.Q h a) * project v (A.K h a)

def coord (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (h : H) (o : F) :=
  P.eval (fun j => score A h (X i) (X j)) (fun j => project (X j) (A.V h o))

def raw (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :=
  ∑ h, coord P A X i h o

def step (P : Primitive) (A : Block F H) (X : Fin n → Row F) (i : Fin n) :=
  A.act (raw P A X i)

def run (P : Primitive) : List (Block F H) → (Fin n → Row F) → Fin n → Row F
  | [], X => X
  | A::rest, X => run P rest (step P A X)

def output (P : Primitive) (T : Model F H) (x : Fin n → ℕ) (i : Fin n) :=
  T.read (run P T.blocks (T.embed ∘ x) i)

def cost (T : Model F H) (p : ℕ) :=
  Fintype.card F * p * Fintype.card H * T.blocks.length

theorem grid_eq (R : ℝ) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :
    raw (fixed R) A X i o = SparseLayer.layer R A.Q A.K A.V X i o := rfl

theorem boundary_eq (R : ℝ) (A : Block F H) (X : Fin n → Row F) (i : Fin n) (o : F) :
    raw (outputGrid R) A X i o =
      ∑ h, RealHead.head R (fun j => score A h (X i) (X j)) (fun j => project (X j) (A.V h o)) := rfl

end PosFree

end UnitPosFree

-- ===== TileBlocks.lean =====
/-!
Three independent copies of the same model executed in parallel.
The ordinary sum over heads is retained. Block-diagonal projections
ensure every coordinate receives only the heads for its own branch.
-/
noncomputable section UnitTileBlocks
namespace TileBlocks
open PosFree SparseLayer Finset
variable {F H : Type} {n : ℕ}

abbrev Lane := Fin 3
abbrev Wide (F : Type) := Lane × F

def part (x : Row (Wide F)) (b : Lane) : Row F := fun o => x (b,o)
def branch (X : Fin n → Row (Wide F)) (b : Lane) := fun i => part (X i) b

def mat (W : H → F → Row F) (h : Wide H) (o : Wide F) : Row (Wide F) :=
  fun u => if o.1 = h.1 ∧ u.1 = h.1 then W h.2 o.2 u.2 else 0

def tile (A : Block F H) : Block (Wide F) (Wide H) where
  Q := mat A.Q
  K := mat A.K
  V := mat A.V
  act x u := A.act (part x u.1) u.2

def parallel (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) :
    Model (Wide F) (Wide H) where
  embed x u := T.embed (e u.1 x) u.2
  blocks := T.blocks.map tile
  read x := f (fun w => T.read (part x w))

variable [Fintype F] [Fintype H]

omit [Fintype H] in
theorem projection (W : H → F → Row F) (x : Row (Wide F)) (h : Wide H) (o : Wide F) :
    project x (mat W h o) =
    if o.1 = h.1 then project (part x h.1) (W h.2 o.2) else 0 := by
  by_cases he : o.1 = h.1
  · simp only [project,mat,he,true_and,if_true,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem h.1 (mem_univ _)]
    · simp [part]
    · intro b _ hb; simp [hb]
  · simp [project,mat,he]

omit [Fintype H] in
theorem score_eq (A : Block F H) (h : Wide H) (x y : Row (Wide F)) :
    score (tile A) h x y = score A h.2 (part x h.1) (part y h.1) := by
  unfold score
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem h.1 (mem_univ _)]
  · simp only [tile,projection,if_true]
  · intro b _ hb
    simp [tile,projection,hb]

theorem raw_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide F)) (i : Fin n)
    (b : Lane) : part (raw P (tile A) X i) b = raw P A (branch X b) i := by
  funext o
  unfold part raw
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ _)]
  · apply sum_congr rfl
    intro h _
    unfold coord
    simp only [score_eq,show (tile A).V = mat A.V by rfl,projection,if_true]
    rfl
  · intro a _ ha
    apply sum_eq_zero
    intro h _
    unfold coord
    simp only [show (tile A).V = mat A.V by rfl,projection,Ne.symm ha,if_false]
    exact P.zero _

theorem step_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide F)) (b : Lane) :
    branch (step P (tile A) X) b = step P A (branch X b) := by
  funext i
  change A.act (part (raw P (tile A) X i) b) = _
  rw [raw_eq]
  rfl

theorem run_eq (P : Primitive) (As : List (Block F H)) (X : Fin n → Row (Wide F)) (b : Lane) :
    branch (run P (As.map tile) X) b = run P As (branch X b) := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [List.map_cons, run, run, ih, step_eq]

theorem output_eq (P : Primitive) (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ)
    (x : Fin n → ℕ) (i : Fin n) :
    output P (parallel T e f) x i = f (fun w => output P T (e w ∘ x) i) := by
  let X := (parallel T e f).embed ∘ x
  apply congrArg f
  funext w
  change T.read (branch (run P (T.blocks.map tile) X) w i) = _
  rw [run_eq]
  rfl

theorem resources (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) (p : ℕ) :
    (parallel T e f).blocks.length = T.blocks.length ∧
      cost (parallel T e f) p = 9 * cost T p := by
  simp only [parallel,List.length_map,cost,Wide,Lane,Fintype.card_prod,Fintype.card_fin]
  exact ⟨trivial,by ring⟩

end TileBlocks

end UnitTileBlocks

-- ===== CountOracle.lean =====
/-!
The reduction only changes input symbols, never the number or identity of
rows. Its oracle gives exact counts for ordered pairs and a fixed policy
on indices. The two standard policies permit repetition or require three
different indices. No oracle observation of a particular witness is needed.
-/
noncomputable section UnitCountOracle
namespace CountOracle
open Finset
open scoped Classical
variable {N C : ℕ}

abbrev Rule (N : ℕ) := Fin N → Fin N → Fin N → Prop
abbrev Oracle (N : ℕ) := (Fin N → ℕ) → Fin N → ℕ

def policy (d : Bool) : Rule N := fun i j k => d = true → i ≠ j ∧ i ≠ k ∧ j ≠ k

def qty (r f : Rule N) (i : Fin N) := ∑ j, ∑ k, if r i j k ∧ f i j k then 1 else (0:ℕ)
def add (x : Fin N → ℕ) (i j k : Fin N) := x i + x j + x k

def spec (r : Rule N) (M : ℕ) (x : Fin N → ℕ) :=
  qty r (fun i j k => add x i j k % M = 0)

def implements (r : Rule N) (C : ℕ) (O : Oracle N) :=
  ∀ x : Fin N → ℕ, (∀ i, x i < C) → O x = spec r C x

def exactAt (r : Rule N) (x : Fin N → ℕ) (t : ℕ) :=
  qty r (fun i j k => add x i j k = t)

def hits (r : Rule N) (x : Fin N → ℕ) (t b : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b)

def both (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) :=
  qty r (fun i j k => add x i j k % b = t % b ∧ add x i j k % p = t % p)

theorem qty_union {I : Type} (U : Finset I) (r : Rule N) (f : I → Rule N) (g : Rule N)
    (i : Fin N) (he : ∀ j k, g i j k ↔ ∃! a, a ∈ U ∧ f a i j k) 
    (hf : ∀ a ∈ U, ∀ j k, f a i j k → g i j k) :
    ∑ a ∈ U, qty r (f a) i = qty r g i := by
  unfold qty
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  by_cases hr : r i j k
  · by_cases hg : g i j k
    · obtain ⟨a,⟨ha,ha'⟩,hu⟩ := (he j k).mp hg
      rw [sum_eq_single_of_mem a ha]
      · simp [hg,hr,ha']
      intro a' ha' he'
      exact if_neg fun h => he' (hu a' ⟨ha',h.2⟩)
    · rw [if_neg (fun h => hg h.2)]
      exact sum_eq_zero fun a ha => if_neg fun h => hg (hf a ha j k h.2)
  · simp [hr]

theorem mono {r f g : Rule N} (h : ∀ i j k, f i j k → g i j k)
    (i : Fin N) : qty r f i ≤ qty r g i := by
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro k _
  by_cases hf : r i j k ∧ f i j k
  · rw [if_pos hf,if_pos ⟨hf.1,h i j k hf.2⟩]
  · rw [if_neg hf]; exact Nat.zero_le _

theorem exact_le (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ) (i : Fin N) :
    exactAt r x t i ≤ both r x t b p i :=
  mono (fun _ _ _ h => by simp only [h,and_self]) i

theorem wraps {M : ℕ} (r : Rule N) (x : Fin N → ℕ) (hx : ∀ j, x j < M)
    (i : Fin N) : ∑ w : Fin 3, exactAt r x (w.val*M) i = spec r M x i := by
  refine qty_union univ r (fun w : Fin 3 => fun i j k => add x i j k = w.val*M)
    (fun i j k => add x i j k % M = 0) i ?_ ?_
  · intro j k
    have hp : 0 < M := (Nat.zero_le _).trans_lt (hx i)
    have hv : add x i j k < 3*M := by unfold add; have := hx i; have := hx j; have := hx k; omega
    constructor
    · intro h
      have ha := Nat.div_add_mod (add x i j k) M
      rw [h,add_zero,mul_comm] at ha
      refine ⟨⟨add x i j k/M, (Nat.div_lt_iff_lt_mul hp).mpr hv⟩,⟨mem_univ _,ha.symm⟩,?_⟩
      intro b hb
      exact Fin.ext (mul_right_cancel₀ hp.ne' (hb.2.symm.trans ha.symm))
    · rintro ⟨a,⟨_,he⟩,_⟩
      simp [he]
  · intro w _ j k hw; simp [hw]

end CountOracle

end UnitCountOracle

-- ===== ReplicateCounts.lean =====
/-!
Replicating each of `n` rows `r` times projects `Fin (n * r)` onto `Fin n` with
uniform fibers of size `r`. Reindexing along `finProdFinEquiv` scales finite
sums by `r` and scales ordered modulo-`M` triple counts under the unrestricted
policy `policy false` by `r ^ 2`.
-/
noncomputable section UnitReplicateCounts
namespace ReplicateCounts
open Finset CountOracle
variable {n r : ℕ}

def proj (n r : ℕ) (a : Fin (n*r)) : Fin n := (finProdFinEquiv.symm a).1

theorem onto (hr : 0 < r) : Function.Surjective (proj n r) := by
  intro i
  refine ⟨finProdFinEquiv (i, ⟨0, hr⟩), ?_⟩
  simp [proj]

theorem sum {A : Type} [CommSemiring A] (f : Fin n → A) :
    (∑ a : Fin (n*r), f (proj n r a)) = (r:A) * ∑ i, f i := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [proj, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

theorem ordered (M : ℕ) (x : Fin n → ℕ) (a : Fin (n*r)) :
    spec (policy false) M (x ∘ proj n r) a = r^2 * spec (policy false) M x (proj n r a) := by
  simp only [spec, qty, policy, add, Function.comp_apply, Bool.false_eq_true,
    IsEmpty.forall_iff, true_and]
  have hinner : ∀ b : Fin (n*r),
      (∑ c : Fin (n*r), if (x (proj n r a) + x (proj n r b) + x (proj n r c)) % M = 0 then 1 else (0:ℕ)) =
      r * ∑ k : Fin n, if (x (proj n r a) + x (proj n r b) + x k) % M = 0 then 1 else (0:ℕ) := by
    intro b
    simpa only [Nat.cast_id] using
      (sum (r := r) (A := ℕ) (fun k : Fin n =>
        if (x (proj n r a) + x (proj n r b) + x k) % M = 0 then 1 else (0:ℕ)))
  simp_rw [hinner]
  have houter :=
    sum (r := r) (A := ℕ) (fun j : Fin n =>
      r * ∑ k : Fin n, if (x (proj n r a) + x j + x k) % M = 0 then 1 else (0:ℕ))
  simp only [Nat.cast_id] at houter
  rw [houter, ← mul_sum, ← mul_assoc, ← sq]

end ReplicateCounts

end UnitReplicateCounts

-- ===== GridReplication.lean =====
/-!
Replicating every token position `r` times in `FullHead.head` does NOT leave the
head output invariant on the unchanged `R^(-192)` grid. Instead, while the
exponentiated scores `q R (Real.exp (t j))` stay on the `R^(-192)` grid, both
the normalized attention weights and the weighted value terms are rounded with
`each r R`, which truncates to the coarser grid of step `r / R^192`
(scale `R^192 / r`).
-/

noncomputable section UnitGridReplication
open Grid Finset

namespace GridReplication

variable {n r : ℕ}

def each (r : ℕ) (R x : ℝ) : ℝ :=
  r * q R (x / r)

def compact (r : ℕ) (R : ℝ) (t v : Fin n → ℝ) : ℝ :=
  let e := fun j => q R (Real.exp (t j))
  let Z := ∑ j, e j
  ∑ j, each r R (each r R (e j / Z) * v j)

theorem replicate (hr : 0 < r) (R : ℝ) (t v : Fin n → ℝ)
    (π : Fin (n * r) → Fin n)
    (hπ : ∀ f : Fin n → ℝ, (∑ a, f (π a)) = (r : ℝ) * ∑ i, f i) :
    FullHead.head R (t ∘ π) (v ∘ π) = compact r R t v := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold FullHead.head compact
  dsimp only [Function.comp_apply]
  let e : Fin n → ℝ := fun j => q R (Real.exp (t j))
  let Z : ℝ := ∑ j, e j
  have hZ : (∑ a : Fin (n * r), q R (Real.exp (t (π a)))) = (r : ℝ) * Z := hπ e
  rw [hZ]
  have hsum :
      (∑ a : Fin (n * r), q R (q R (q R (Real.exp (t (π a))) / ((r : ℝ) * Z)) * v (π a))) =
        (r : ℝ) * ∑ j : Fin n, q R (q R (e j / ((r : ℝ) * Z)) * v j) :=
    hπ (fun j => q R (q R (e j / ((r : ℝ) * Z)) * v j))
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (r : ℝ) * q R (q R (e j / ((r : ℝ) * Z)) * v j) =
    each r R (each r R (e j / Z) * v j)
  unfold each
  have h1 : e j / Z / (r : ℝ) = e j / ((r : ℝ) * Z) := by
    rw [div_div, mul_comm]
  have h2 : (r : ℝ) * q R (e j / Z / (r : ℝ)) * v j / (r : ℝ) =
      q R (e j / ((r : ℝ) * Z)) * v j := by
    rw [h1, mul_assoc, mul_div_cancel_left₀ _ hr0]
  rw [h2]

theorem scale (hr : 0 < r) (R x : ℝ) :
    each r R x = (⌊x * (R ^ 192 / r)⌋ : ℝ) / (R ^ 192 / r) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold each q
  have harg : x / (r : ℝ) * R ^ 192 = x * (R ^ 192 / (r : ℝ)) := by ring
  rw [harg]
  by_cases hR : R ^ 192 = 0
  · simp [hR]
  · field_simp [hr0, hR]

end GridReplication

end UnitGridReplication

-- ===== ReplicateLayers.lean =====
/-!
A layer-by-layer simulation between models differing only in the
number of token copies. Exact normalized heads use the identical
arithmetic rule. Fixed grids require a change in two rounding steps.
-/
noncomputable section UnitReplicateLayers
namespace ReplicateLayers
open PosFree ReplicateCounts Finset
variable {F H : Type} {n r : ℕ} {P P' : Primitive}

def Mirrors (P P' : Primitive) (n r : ℕ) :=
  ∀ t v : Fin n → ℝ, P.eval (t ∘ proj n r) (v ∘ proj n r) = P'.eval t v

theorem boundary (q : ℝ → ℝ) (hq : q 0 = 0) (hr : 0 < r) :
    Mirrors (exactMean q hq) (exactMean q hq) n r := by
  intro t v
  have hr' : (r:ℝ) ≠ 0 := by positivity
  have h₁ := ReplicateCounts.sum (r:=r) (fun i => Real.exp (t i) * v i)
  have h₂ := ReplicateCounts.sum (r:=r) (fun i => Real.exp (t i))
  simp only [exactMean,Function.comp_apply,h₁,h₂,mul_div_mul_left _ _ hr']

def compact (r : ℕ) (R : ℝ) : Primitive where
  eval t v := GridReplication.compact r R t v
  zero t := by simp [GridReplication.compact,GridReplication.each,Grid.q]

theorem grid (R : ℝ) (hr : 0 < r) :
    Mirrors (fixed R) (compact r R) n r := by
  intro t v
  exact GridReplication.replicate hr R t v _ (ReplicateCounts.sum (r:=r))

variable [Fintype F] [Fintype H]

omit [Fintype H] in
theorem coord_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F)
    (a : Fin (n*r)) (h : H) (o : F) :
    coord P A (X ∘ proj n r) a h o = coord P' A X (proj n r a) h o :=
  hp (fun j => score A h (X (proj n r a)) (X j)) (fun j => SparseLayer.project (X j) (A.V h o))

theorem raw_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F)
    (a : Fin (n*r)) :
    raw P A (X ∘ proj n r) a = raw P' A X (proj n r a) := by
  funext o
  exact sum_congr rfl (fun h _ => coord_eq hp A X a h o)

theorem step_eq (hp : Mirrors P P' n r) (A : Block F H) (X : Fin n → Row F) :
    step P A (X ∘ proj n r) = step P' A X ∘ proj n r := by
  funext a
  exact congrArg A.act (raw_eq hp A X a)

theorem run_eq (hp : Mirrors P P' n r) (As : List (Block F H)) (X : Fin n → Row F) :
    run P As (X ∘ proj n r) = run P' As X ∘ proj n r := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [run,run,step_eq hp,ih]

theorem output_eq (hp : Mirrors P P' n r) (T : Model F H) (x : Fin n → ℕ)
    (a : Fin (n*r)) : output P T (x ∘ proj n r) a = output P' T x (proj n r a) := by
  change T.read (run P T.blocks ((T.embed ∘ x) ∘ proj n r) a) = _
  rw [run_eq hp]
  rfl

end ReplicateLayers

end UnitReplicateLayers

-- ===== TraceWords.lean =====
/-!
Bookkeeping for the stored alphabet. It covers the Q/K/V matrices,
each embedded row, all projections, logits, returned coordinates and
sums across heads. The internal calculation of a primitive or a local
row map is outside this definition.
-/
noncomputable section UnitTraceWords
namespace TraceWords
open PosFree ReplicateCounts ReplicateLayers SparseLayer
variable {F H : Type} [Fintype F] [Fintype H] {n r : ℕ}
    {P P' : Primitive} {S : Finset ℝ}

def MatrixOK (S : Finset ℝ) (A : H → F → Row F) (X : Fin n → Row F) :=
  (∀ h o u, A h o u ∈ S) ∧ ∀ i h o, project (X i) (A h o) ∈ S

structure BlockOK (S : Finset ℝ) (P : Primitive) (A : Block F H) (X : Fin n → Row F) : Prop where
  q : MatrixOK S A.Q X
  k : MatrixOK S A.K X
  v : MatrixOK S A.V X
  logits : ∀ h i j, score A h (X i) (X j) ∈ S
  head : ∀ i h o, coord P A X i h o ∈ S
  sum : ∀ i o, raw P A X i o ∈ S

def Uses (S : Finset ℝ) (P : Primitive) : List (Block F H) → (Fin n → Row F) → Prop
  | [], X => ∀ i o, X i o ∈ S
  | A::rest, X => (∀ i o, X i o ∈ S) ∧ BlockOK S P A X ∧ Uses S P rest (step P A X)

def Fits (S : Finset ℝ) (P : Primitive) (T : Model F H) (n B : ℕ) :=
  ∀ x : Fin n → ℕ, (∀ i, x i < B) → Uses S P T.blocks (T.embed ∘ x)

omit [Fintype H] in
theorem matrix (hr : 0 < r) {W : H → F → Row F} {X : Fin n → Row F}
    (h : MatrixOK S W (X ∘ proj n r)) : MatrixOK S W X := by
  refine ⟨h.1,?_⟩
  intro i k o
  obtain ⟨a,rfl⟩ := onto hr i
  exact h.2 a k o

theorem block (hr : 0 < r) (hp : Mirrors P P' n r) {A : Block F H} {X : Fin n → Row F}
    (h : BlockOK S P A (X ∘ proj n r)) : BlockOK S P' A X := by
  refine ⟨matrix hr h.q,matrix hr h.k,matrix hr h.v,?_,?_,?_⟩
  · intro k i j
    obtain ⟨a,rfl⟩ := onto hr i
    obtain ⟨b,rfl⟩ := onto hr j
    exact h.logits k a b
  · intro i k o
    obtain ⟨a,rfl⟩ := onto hr i
    rw [← coord_eq hp A X a k o]
    exact h.head a k o
  · intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    rw [← raw_eq hp A X a]
    exact h.sum a o

theorem uses (hr : 0 < r) (hp : Mirrors P P' n r) (As : List (Block F H)) (X : Fin n → Row F)
    (h : Uses S P As (X ∘ proj n r)) : Uses S P' As X := by
  induction As generalizing X with
  | nil =>
    intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    exact h a o
  | cons A As ih =>
    rw [Uses,step_eq hp] at h
    rw [Uses]
    refine ⟨?_,block hr hp h.2.1,ih _ h.2.2⟩
    intro i o
    obtain ⟨a,rfl⟩ := onto hr i
    exact h.1 a o

theorem fits (hr : 0 < r) (hp : Mirrors P P' n r) {T : Model F H} {B : ℕ}
    (h : Fits S P T (n*r) B) : Fits S P' T n B := by
  intro x hx
  exact uses hr hp _ _ (h (x ∘ proj n r) (fun j => hx _))

end TraceWords

end UnitTraceWords

-- ===== OneSided.lean =====
/-!
A one-sided real comparison test.  A positive answer must certify
disjointness. The test may reject arbitrarily many disjoint pairs.
Adapted from the checkpoint GT and SplitCount proofs.
-/
noncomputable section UnitOneSided
namespace OneSided
open Finset DisjointCounts QueryTree
variable {n h : ℕ} (E : Finset (Bits n × Bits n))

def hits (A B : Finset (Bits n)) := (A ×ˢ B).filter (· ∈ E)

private lemma hits_union_left {A₀ A₁ B : Finset (Bits n)}
    (da : Disjoint A₀ A₁) :
    #(hits E A₀ B) + #(hits E A₁ B) = #(hits E (A₀ ∪ A₁) B) := by
  have hdisj : Disjoint (hits E A₀ B) (hits E A₁ B) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [hits, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp da hz0.1.1 hz1.1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [hits, mem_union, mem_filter, mem_product]
  tauto

private lemma hits_union_right {A B₀ B₁ : Finset (Bits n)}
    (db : Disjoint B₀ B₁) :
    #(hits E A B₀) + #(hits E A B₁) = #(hits E A (B₀ ∪ B₁)) := by
  have hdisj : Disjoint (hits E A B₀) (hits E A B₁) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    simp only [hits, mem_filter, mem_product] at hz0 hz1
    exact Finset.disjoint_left.mp db hz0.1.2 hz1.1.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [hits, mem_union, mem_filter, mem_product]
  tauto

theorem parts {A B A₀ A₁ B₀ B₁ : Finset (Bits n)}
    (da : Disjoint A₀ A₁) (ua : A₀ ∪ A₁ = A)
    (db : Disjoint B₀ B₁) (ub : B₀ ∪ B₁ = B) :
    #(hits E A₀ B₀) + #(hits E A₀ B₁) +
      #(hits E A₁ B₀) + #(hits E A₁ B₁) =
      #(hits E A B) := by
  rw [← ua, ← ub, ← hits_union_left E da,
    ← hits_union_right E db, ← hits_union_right E db]
  omega

def agrees (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n)) :=
  ∀ a ∈ A, ∀ b ∈ B, tree.run a b ↔ (a,b) ∈ E

theorem count_le (A B : Finset (Bits n)) : #(hits E A B) ≤ #A * #B := by
  rw [← card_product]
  exact card_filter_le _ _

variable (hs : ∀ z ∈ E, ¬ meets z.1 z.2)
include hs

theorem leaf (P : Prop) (A B : Finset (Bits n))
    (hc : agrees E (Tree.leaf P) A B) : Potential.cap n 0 #A #B #(hits E A B) := by
  classical
  by_cases hp : P
  · exact Potential.small (count_le E A B) <| rectangle A B fun a ha b hb =>
      hs (a,b) ((hc a ha b hb).mp hp)
  · have he : hits E A B = ∅ := by
      ext z
      simp only [hits, mem_filter, mem_product, notMem_empty, iff_false]
      rintro ⟨⟨ha, hb⟩, h⟩
      exact hp ((hc z.1 ha z.2 hb).mpr h)
    rw [he, card_empty]
    exact Potential.zero _ _ _ _

theorem cap (tree : Tree (Bits n) (Bits n) Prop h) (A B : Finset (Bits n))
    (hc : agrees E tree A B) : Potential.cap n h #A #B #(hits E A B) := by
  classical
  induction tree generalizing A B with
  | leaf P => exact leaf E hs P A B hc
  | @ask h f g yes no hy hn =>
    generalize hsize : #A = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m ih =>
      subst m
      by_cases small : #A * #B ≤ 2^n
      · exact Potential.small (count_le E A B) small
      have ha : 2 ≤ #A := by
        by_contra! hl
        apply small
        have hb : #B ≤ 2^n := (card_le_univ B).trans_eq (card_bits n)
        simpa using Nat.mul_le_mul (show #A ≤ 1 by omega) hb
      obtain ⟨A₀, A₁, w, da, ua, h0, h1, low, high⟩ := MedianSplit.split A f ha
      let B₀ := B.filter (fun b => g b ≤ w)
      let B₁ := B \ B₀
      have db : Disjoint B₀ B₁ := disjoint_sdiff
      have ub : B₀ ∪ B₁ = B := union_sdiff_of_subset (filter_subset _ _)
      have a0 : A₀ ⊆ A := ua ▸ subset_union_left
      have a1 : A₁ ⊆ A := ua ▸ subset_union_right
      have b0 : B₀ ⊆ B := filter_subset _ _
      have b1 : B₁ ⊆ B := sdiff_subset
      have ca : #A₀ + #A₁ = #A := (card_union_of_disjoint da).symm.trans (congrArg card ua)
      have cb : #B₀ + #B₁ = #B := (card_union_of_disjoint db).symm.trans (congrArg card ub)
      refine Potential.combine ca cb (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_ge small)) h0 h1 (parts E da ua db ub)
        (ih #A₀ (by omega) A₀ B₀ (fun a haa b hbb => hc a (a0 haa) b (b0 hbb)) rfl)
        (hn A₀ B₁ ?_) (hy A₁ B₀ ?_)
        (ih #A₁ (by omega) A₁ B₁ (fun a haa b hbb => hc a (a1 haa) b (b1 hbb)) rfl)
      · intro a haa b hbb
        have ht : ¬ g b ≤ f a := fun hba => (mem_sdiff.mp hbb).2
          (mem_filter.mpr ⟨b1 hbb, hba.trans (low a haa)⟩)
        simpa only [Tree.run, if_neg ht] using hc a (a0 haa) b (b1 hbb)
      · intro a haa b hbb
        have ht : g b ≤ f a := (mem_filter.mp hbb).2.trans (high a haa)
        simpa only [Tree.run, if_pos ht] using hc a (a1 haa) b (b0 hbb)

theorem mass (tree : Tree (Bits n) (Bits n) Prop h)
    (hc : ∀ a b, tree.run a b ↔ (a,b) ∈ E) :
    (#E)^9 ≤ 16384^n * (100^9)^h := by
  have hh := cap E hs tree univ univ (fun a _ b _ => hc a b)
  have he : hits E univ univ = E := by ext z; simp [hits]
  rw [Potential.cap, he, card_univ, card_bits] at hh
  calc
    _ ≤ _ := hh
    _ = (16 * (2 * 2)^5)^n * (100^9)^h := by
      rw [← mul_pow (2 : ℕ) 2 n, mul_pow 16, ← pow_mul (2*2 : ℕ) 5, Nat.mul_comm 5 n, pow_mul]
      ring
    _ = _ := by norm_num

end OneSided

end UnitOneSided

-- ===== FirstState.lean =====
/-!
If a pair of rows distinguishes set intersection from the empty case at the
output, then an exact-softmax first layer can merge these two rows on very
few disjoint inputs. The same suffix is applied to all rows, at any depth.
The split inputs and their output-separation property are hypotheses here.
-/
noncomputable section UnitFirstState
namespace FirstState
open Finset PosFree DisjointCounts RealLower
open scoped Classical
variable {F H : Type} [Fintype F] [Fintype H] {n p N : ℕ}

theorem persists (P : Primitive) (As : List (Block F H)) (X : Fin N → Row F)
    (i j : Fin N) (e : X i = X j) : run P As X i = run P As X j := by
  induction As generalizing X with
  | nil => exact e
  | cons A As ih =>
    apply ih
    apply congrArg A.act
    funext o
    simp only [raw, coord, e]

def equalAt (P : Primitive) (A : Block F H) (emb : ℕ → Row F)
    (S : Finset (Fin N)) (l r : Bits n → Fin N → ℕ) (i : Bool → Fin N) :=
  univ.filter (fun z : Bits n × Bits n =>
    let Y := step P A (emb ∘ assemble S l r z.1 z.2)
    Y (i false) = Y (i true))

theorem rare [NeZero N] (A : Block F H) (As : List (Block F H))
    (emb : ℕ → Row F) (read : Row F → ℕ)
    (S : Finset (Fin N)) (l r : Bits n → Fin N → ℕ)
    (i : Bool → Fin N) (c : Bool → ℕ)
    (hc : ∀ a b z, assemble S l r a b (i z) = c z)
    (R : ℝ) (hR : 0 < R) (alphabet : Finset ℝ) (hcard : #alphabet ≤ 2^p)
    (hw : ∀ a b, TraceWords.BlockOK alphabet (outputGrid R) A (emb ∘ assemble S l r a b))
    (different : ∀ a b, meets a b →
      output (outputGrid R) ⟨emb, A::As, read⟩ (assemble S l r a b) (i false) ≠
      output (outputGrid R) ⟨emb, A::As, read⟩ (assemble S l r a b) (i true)) :
    (#(equalAt (outputGrid R) A emb S l r i))^9 ≤
      16384^n * (100^9)^(2 * Fintype.card H * Fintype.card F * p) := by
  let I := (Bool × H) × F
  let t := fun (k : I) (_j : Fin N) (x : ℕ) => score A k.1.2 (emb (c k.1.1)) (emb x)
  let v := fun (k : I) (_j : Fin N) (x : ℕ) =>
    SparseLayer.project (emb x) (A.V k.1.2 k.2)
  let y := fun (k : I) a b => mean (t k) (v k) (assemble S l r a b)
  let q := fun (_ : I) => Grid.q R
  let test := fun (w : I → ℝ) => A.act (fun o => ∑ h, w ((false,h),o)) =
    A.act (fun o => ∑ h, w ((true,h),o))
  have eq : ∀ a b k, q k (y k a b) =
      coord (outputGrid R) A (emb ∘ assemble S l r a b) (i k.1.1) k.1.2 k.2 := by
    intro a b k
    simp only [coord, outputGrid, exactMean, Function.comp_apply, hc]
    rfl
  have fit : ∀ k, RatioProtocol.Fits (y k) (q k) p := by
    intro k
    apply le_trans _ hcard
    apply card_le_card
    intro z hz
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
    rw [eq]
    exact (hw a b).head _ _ _
  obtain ⟨tree,ht⟩ := RatioProtocol.simulate y q test
    (fun k => comparable S l r (t k) (v k)) (fun _ => monotone hR) fit
  let E := equalAt (outputGrid R) A emb S l r i
  have dis : ∀ z ∈ E, ¬meets z.1 z.2 := by
    intro z hz h
    apply different z.1 z.2 h
    exact congrArg read (persists (outputGrid R) As _ _ _ (mem_filter.mp hz).2)
  have hem : ∀ a b, tree.run a b ↔ (a,b) ∈ E := by
    intro a b
    rw [ht]
    simp only [E, equalAt, mem_filter, mem_univ, true_and, eq]
    rfl
  simpa only [I, Fintype.card_prod, Fintype.card_bool] using OneSided.mass E dis tree hem

end FirstState

end UnitFirstState

-- ===== Overlap.lean =====
section UnitOverlap
/-!
Elementary combinatorial overlap lemma for a DISJ embedding into Match3 mod `2 * N`.

For `N ≥ 3`, every token value lies in `{1} ∪ [2, (N+1)/2] ∪ {2*N - 1 - t | t ∈ [2, (N+1)/2]}`.
At a target position with value `1`, a pair `(j, k)` (possibly with `j = k`) satisfies
`(1 + x j + x k) % (2 * N) = 0` if and only if some tag `t ∈ [2, (N+1)/2]` occurs together
with its complement `2 * N - 1 - t`. In particular, repeated indices (`j = k`) and the
sentinel `1` produce no spurious matches.
-/

namespace Overlap

/-- The tag interval `[2, (N + 1) / 2]`. -/
def InRange (N t : ℕ) : Prop :=
  2 ≤ t ∧ t ≤ (N + 1) / 2

/-- Admissible token values for modulus `M = 2 * N`: the sentinel `1`, a low tag `t`,
or its complementary high tag `2 * N - 1 - t` for `t ∈ [2, (N + 1) / 2]`. -/
def Valid (N v : ℕ) : Prop :=
  v = 1 ∨ (∃ t, InRange N t ∧ v = t) ∨ (∃ t, InRange N t ∧ v = 2 * N - 1 - t)

/-- A positive integer strictly below `2 * M` is divisible by `M` iff it equals `M`. -/
theorem mod_eq_zero_iff_eq {M s : ℕ} (hpos : 0 < s) (hlt : s < 2 * M) :
    s % M = 0 ↔ s = M := by
  constructor
  · intro hmod
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hdiv⟩
    have hq_ne_zero : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hdiv
      omega
    have hq_lt_two : q < 2 := by
      by_contra hge
      have h2 : 2 ≤ q := by omega
      have hmul : M * 2 ≤ M * q := Nat.mul_le_mul_left M h2
      omega
    have hq_eq_one : q = 1 := by omega
    rw [hq_eq_one, mul_one] at hdiv
    exact hdiv
  · intro heq
    rw [heq, Nat.mod_self]

/-- Every admissible value lies in `[1, 2 * N - 3]`. -/
theorem valid_bounds {N v : ℕ} (hN : 3 ≤ N) (hv : Valid N v) :
    1 ≤ v ∧ v ≤ 2 * N - 3 := by
  rcases hv with rfl | ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩ <;> omega

/-- Low tags and high tags are strictly separated, hence disjoint. -/
theorem low_lt_high {N t₁ t₂ : ℕ} (h₁ : InRange N t₁) (h₂ : InRange N t₂) :
    t₁ < 2 * N - 1 - t₂ := by
  rcases h₁ with ⟨_, _⟩
  rcases h₂ with ⟨_, _⟩
  omega

/-- Exact pair classification: for valid `a, b`, `(1 + a + b) % (2 * N) = 0` iff
`{a, b} = {t, 2 * N - 1 - t}` for some `t ∈ [2, (N + 1) / 2]`. -/
theorem pair_sum_mod_eq_zero_iff {N a b : ℕ} (hN : 3 ≤ N) (ha : Valid N a) (hb : Valid N b) :
    (1 + a + b) % (2 * N) = 0 ↔
      ∃ t, InRange N t ∧ ((a = t ∧ b = 2 * N - 1 - t) ∨ (a = 2 * N - 1 - t ∧ b = t)) := by
  have ⟨ha1, ha2⟩ := valid_bounds hN ha
  have ⟨hb1, hb2⟩ := valid_bounds hN hb
  rw [mod_eq_zero_iff_eq (by omega) (by omega)]
  constructor
  · intro hsum
    rcases ha with ha0 | ⟨t₁, ⟨h1a, h1b⟩, ha0⟩ | ⟨t₁, ⟨h1a, h1b⟩, ha0⟩ <;>
    rcases hb with hb0 | ⟨t₂, ⟨h2a, h2b⟩, hb0⟩ | ⟨t₂, ⟨h2a, h2b⟩, hb0⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inl ⟨ha0, by omega⟩⟩
    · omega
    · exact ⟨t₁, ⟨h1a, h1b⟩, Or.inr ⟨ha0, by omega⟩⟩
    · omega
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega

/-- No valid value matches itself (ruling out spurious matches from repeated indices). -/
theorem pair_sum_self_ne_zero {N a : ℕ} (hN : 3 ≤ N) (ha : Valid N a) :
    (1 + a + a) % (2 * N) ≠ 0 := by
  intro h
  rcases (pair_sum_mod_eq_zero_iff hN ha ha).mp h with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hlt := low_lt_high ht ht
    omega
  · have hlt := low_lt_high ht ht
    omega

/-- Main combinatorial equivalence: there exists a pair `j, k : Fin N` (possibly equal)
with `(1 + x j + x k) % (2 * N) = 0` iff some `t ∈ [2, (N + 1) / 2]` has both `t`
and `2 * N - 1 - t` occurring in `x`. -/
theorem exists_pair_mod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) :
    (∃ j k : Fin N, (1 + x j + x k) % (2 * N) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  constructor
  · rintro ⟨j, k, hjk⟩
    rcases (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mp hjk with
      ⟨t, ht, ⟨hj, hk⟩ | ⟨hj, hk⟩⟩
    · exact ⟨t, ht, ⟨j, hj⟩, ⟨k, hk⟩⟩
    · exact ⟨t, ht, ⟨k, hk⟩, ⟨j, hj⟩⟩
  · rintro ⟨t, ht, ⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨j, k, (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mpr ?_⟩
    exact ⟨t, ht, Or.inl ⟨hj, hk⟩⟩

/-- Target-position form: assuming `x i = 1`, `(x i + x j + x k) % (2 * N) = 0`
characterizes overlap of low and complementary high tags. -/
theorem exists_target_mod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i : Fin N) (hi : x i = 1) :
    (∃ j k : Fin N, (x i + x j + x k) % (2 * N) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  simpa only [hi] using exists_pair_mod_eq_zero_iff hN x hx

/-- `ZMod (2 * N)` form for direct use with `Match3`. -/
theorem exists_target_zmod_eq_zero_iff {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i : Fin N) (hi : x i = 1) :
    (∃ j k : Fin N,
        (x i : ZMod (2 * N)) + (x j : ZMod (2 * N)) + (x k : ZMod (2 * N)) = 0) ↔
      ∃ t, InRange N t ∧ (∃ j : Fin N, x j = t) ∧ (∃ k : Fin N, x k = 2 * N - 1 - t) := by
  rw [← exists_target_mod_eq_zero_iff hN x hx i hi]
  constructor <;> rintro ⟨j, k, h⟩ <;> refine ⟨j, k, ?_⟩
  · have hcast : ((x i + x j + x k : ℕ) : ZMod (2 * N)) = 0 := by
      push_cast
      exact h
    exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
  · have hcast : ((x i + x j + x k : ℕ) : ZMod (2 * N)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
    simpa [Nat.cast_add] using hcast

/-- Any matching pair `(j, k)` at a target position `i` with `x i = 1` automatically
has pairwise distinct indices `j ≠ k`, `j ≠ i`, and `k ≠ i`. -/
theorem match_indices_ne {N : ℕ} (hN : 3 ≤ N) (x : Fin N → ℕ)
    (hx : ∀ j, Valid N (x j)) (i j k : Fin N) (hi : x i = 1)
    (h : (x i + x j + x k) % (2 * N) = 0) :
    j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  rw [hi] at h
  rcases (pair_sum_mod_eq_zero_iff hN (hx j) (hx k)).mp h with
    ⟨t, ht, ⟨hj, hk⟩ | ⟨hj, hk⟩⟩
  · have hlt := low_lt_high ht ht
    rcases ht with ⟨_, _⟩
    refine ⟨fun heq => by rw [heq] at hj; omega,
            fun heq => by rw [heq, hi] at hj; omega,
            fun heq => by rw [heq, hi] at hk; omega⟩
  · have hlt := low_lt_high ht ht
    rcases ht with ⟨_, _⟩
    refine ⟨fun heq => by rw [heq] at hj; omega,
            fun heq => by rw [heq, hi] at hj; omega,
            fun heq => by rw [heq, hi] at hk; omega⟩

end Overlap

end UnitOverlap

-- ===== Encoding.lean =====
section UnitEncoding
/-!
Reduction from length-`k` bitstring intersection (DISJ) to Match3 modulo `2 * N`
at target index `0`, where `k = (N - 1) / 2`.

Positions `0..half N` depend only on `a` (index `0` is the target sentinel `1`,
and indices `1..half N` encode `a` with low tags `t = i + 2` or padding `1`).
Positions `half N + 1..N - 1` depend only on `b` (indices `half N + 1..2 * half N`
encode `b` with complementary high tags `2 * N - 1 - (i + 2)` or padding `1`,
and any leftover slot when `N` is even has padding `1`).
-/

namespace Encoding

/-- Number of bitstring positions encoded on each side for sequence length `N`. -/
def half (N : ℕ) := (N - 1) / 2

/-- Left-half encoding (target `1` at `0`, low tags `i + 2` for `a i = true`, else `1`). -/
def left (N : ℕ) (a : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if h : 0 < j.val ∧ j.val - 1 < half N then
    if a ⟨j.val - 1, h.2⟩ then j.val + 1 else 1
  else
    1

/-- Right-half encoding (high tags `2 * N - 1 - (i + 2)` for `b i = true`, else `1`). -/
def right (N : ℕ) (b : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if h : half N < j.val ∧ j.val - (half N + 1) < half N then
    if b ⟨j.val - (half N + 1), h.2⟩ then 2 * N - 1 - (j.val - (half N + 1) + 2) else 1
  else
    1

/-- Combined Match3 instance formed from left bitstring `a` and right bitstring `b`. -/
def encode (N : ℕ) (a b : Fin (half N) → Bool) (j : Fin N) : ℕ :=
  if j.val ≤ half N then left N a j else right N b j

/-- Target index `0` always carries sentinel value `1`. -/
theorem target {N : ℕ} [NeZero N] (a b : Fin (half N) → Bool) :
    encode N a b 0 = 1 := by
  simp [encode, left]

/-- Every encoded entry is an admissible `Overlap.Valid` token value. -/
theorem encode_valid {N : ℕ} (hN : 3 ≤ N) (a b : Fin (half N) → Bool) (j : Fin N) :
    Overlap.Valid N (encode N a b j) := by
  unfold encode
  split_ifs with hj
  · unfold left
    split_ifs with h1 h2
    · exact Or.inr (Or.inl ⟨j.val + 1, ⟨by omega, by unfold half at h1; omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
  · unfold right
    split_ifs with h1 h2
    · exact Or.inr (Or.inr ⟨j.val - (half N + 1) + 2,
        ⟨by omega, by unfold half at h1 ⊢; omega⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- Reduction correctness: `encode N a b` has a Match3 match at target index `0`
modulo `2 * N` iff `a` and `b` share a `true` coordinate. -/
theorem correct {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a b : Fin (half N) → Bool) :
    (∃ j k : Fin N,
      (encode N a b 0 : ZMod (2 * N)) +
      (encode N a b j : ZMod (2 * N)) +
      (encode N a b k : ZMod (2 * N)) = 0) ↔
    ∃ i, a i = true ∧ b i = true := by
  rw [Overlap.exists_target_zmod_eq_zero_iff hN (encode N a b) (encode_valid hN a b) 0 (target a b)]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    have hi : t - 2 < half N := by
      unfold half
      omega
    refine ⟨⟨t - 2, hi⟩, ?_, ?_⟩
    · unfold encode at hj
      split_ifs at hj with hle
      · unfold left at hj
        split_ifs at hj with h1 h2
        · have heq : (⟨j.val - 1, h1.2⟩ : Fin (half N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            omega
          rwa [← heq]
        · omega
        · omega
      · unfold right at hj
        split_ifs at hj with h1 h2
        · unfold half at h1 hj
          omega
        · omega
        · omega
    · unfold encode at hk
      split_ifs at hk with hle
      · unfold left at hk
        split_ifs at hk with h1 h2
        · unfold half at h1
          omega
        · omega
        · omega
      · unfold right at hk
        split_ifs at hk with h1 h2
        · have heq : (⟨k.val - (half N + 1), h1.2⟩ : Fin (half N)) = ⟨t - 2, hi⟩ := by
            apply Fin.ext
            dsimp
            unfold half at h1 hk ⊢
            omega
          rwa [← heq]
        · omega
        · omega
  · rintro ⟨i, ha, hb⟩
    have hi := i.isLt
    have hj_lt : i.val + 1 < N := by
      unfold half at hi
      omega
    have hk_lt : half N + 1 + i.val < N := by
      unfold half at hi ⊢
      omega
    refine ⟨i.val + 2, ⟨by omega, by unfold half at hi; omega⟩,
      ⟨⟨i.val + 1, hj_lt⟩, ?_⟩, ⟨⟨half N + 1 + i.val, hk_lt⟩, ?_⟩⟩
    · have hle : i.val + 1 ≤ half N := by omega
      have hcond : 0 < i.val + 1 ∧ i.val + 1 - 1 < half N := by omega
      simp [encode, left, hle, hcond, ha]
    · have hgt : ¬ (half N + 1 + i.val ≤ half N) := by omega
      have hcond : half N < half N + 1 + i.val ∧ half N + 1 + i.val - (half N + 1) < half N := by
        omega
      have hsub : half N + 1 + i.val - (half N + 1) = i.val := by omega
      simp [encode, right, hgt, hcond, hsub, hb]

end Encoding

end UnitEncoding

-- ===== Transcript.lean =====
section UnitTranscript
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

end UnitTranscript

-- ===== Message.lean =====
section UnitMessage
/-!
Elementary finite signed-grid encoding bounding the bit cost of an integer sum.
An integer `x` with `|x| ≤ N * 2^p` is shifted by `2^(p + Nat.clog 2 N + 1)`
into `Fin (2^(p + Nat.clog 2 N + 2))` and recovered exactly by `unpack`.
-/

namespace Message

/-- Offset shifting signed values in `[-N * 2^p, N * 2^p]` into the non-negative range. -/
def offset (N p : ℕ) : ℕ :=
  2 ^ (p + Nat.clog 2 N + 1)

/-- Encode an integer into `p + Nat.clog 2 N + 2` bits via offset and modular reduction. -/
def pack (N p : ℕ) (x : ℤ) : Fin (2 ^ (p + Nat.clog 2 N + 2)) :=
  ⟨(x + (offset N p : ℤ)).toNat % 2 ^ (p + Nat.clog 2 N + 2),
    Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩

/-- Decode a packed `p + Nat.clog 2 N + 2`-bit codeword back to `ℤ`. -/
def unpack (N p : ℕ) (x : Fin (2 ^ (p + Nat.clog 2 N + 2))) : ℤ :=
  (x.val : ℤ) - (offset N p : ℤ)

theorem unpack_small {N p : ℕ} (x : ℤ) (hx : |x| ≤ (N : ℤ) * 2 ^ p) :
    unpack N p (pack N p x) = x := by
  have hN : (N : ℤ) ≤ (2 : ℤ) ^ Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have hpow : (N : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    calc
      (N : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ Nat.clog 2 N * (2 : ℤ) ^ p :=
        mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (2 : ℤ) ^ (p + Nat.clog 2 N) := by
        rw [mul_comm, pow_add]
  have habs : |x| ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) := hx.trans hpow
  have hle : -(2 : ℤ) ^ (p + Nat.clog 2 N) ≤ x ∧ x ≤ (2 : ℤ) ^ (p + Nat.clog 2 N) :=
    abs_le.mp habs
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (p + Nat.clog 2 N) := by positivity
  have hoff : (offset N p : ℤ) = 2 * (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    unfold offset
    push_cast
    rw [pow_succ, mul_comm]
  have hbound : ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ) = 4 * (2 : ℤ) ^ (p + Nat.clog 2 N) := by
    push_cast
    rw [show p + Nat.clog 2 N + 2 = (p + Nat.clog 2 N) + 2 by omega, pow_add]
    ring
  have hnn : 0 ≤ x + (offset N p : ℤ) := by linarith
  have hlt_int : x + (offset N p : ℤ) < ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ) := by
    linarith
  have hlt : (x + (offset N p : ℤ)).toNat < 2 ^ (p + Nat.clog 2 N + 2) := by
    exact_mod_cast (by rwa [Int.toNat_of_nonneg hnn] :
      ((x + (offset N p : ℤ)).toNat : ℤ) < ((2 ^ (p + Nat.clog 2 N + 2) : ℕ) : ℤ))
  unfold unpack pack
  simp only [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  ring

theorem unpack_sum {N p : ℕ} (s : Finset (Fin N)) (f : Fin N → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ (2 : ℤ) ^ p) :
    unpack N p (pack N p (∑ i ∈ s, f i)) = ∑ i ∈ s, f i := by
  apply unpack_small
  have hcard : (s.card : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin N))
  calc
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, (2 : ℤ) ^ p := Finset.sum_le_sum hf
    _ = (s.card : ℤ) * (2 : ℤ) ^ p := by
      simp [Finset.sum_const]
    _ ≤ (N : ℤ) * (2 : ℤ) ^ p :=
      mul_le_mul_of_nonneg_right hcard (by positivity)

end Message

end UnitMessage

-- ===== OneLayer.lean =====
/-!
Separation for the exact same grid-rounded heads used by the construction.
The target address and token are fixed, so its score and each value can be
arbitrary functions of a source address and token. Even allowing the decoder
to see every head separately, an exact single-layer solver needs a long
transcript. The bounded words are the scaled, individual exponential
masses and weighted summands. Accumulation itself need not be rounded.
-/
noncomputable section UnitOneLayer
namespace OneLayer
open Finset Encoding Message Grid

abbrev Word (N p : ℕ) := Fin (2^(p + Nat.clog 2 N + 2))
abbrev Arg (N : ℕ) := Fin (half N) → Bool
abbrev Token (N : ℕ) := ZMod (2*N)
abbrev Local (N : ℕ) := Fin N → Token N → ℤ

variable {N p H m : ℕ}

def xs (N : ℕ) (a b : Arg N) (j : Fin N) : Token N := encode N a b j

def sendL (p : ℕ) (a : Arg N) (f : Local N) : Word N p :=
  pack N p (∑ j : Fin N with j.val ≤ half N, f j (left N a j))

def sendR (p : ℕ) (b : Arg N) (f : Local N) : Word N p :=
  pack N p (∑ j : Fin N with ¬ j.val ≤ half N, f j (right N b j))

def join (l r : Word N p) : ℤ := unpack N p l + unpack N p r

theorem split (a b : Arg N) (f : Local N) (hb : ∀ j, |f j (xs N a b j)| ≤ (2:ℤ)^p) :
    join (N:=N) (p:=p) (sendL p a f) (sendR p b f) = ∑ j, f j (xs N a b j) := by
  unfold join sendL sendR
  rw [unpack_sum, unpack_sum]
  · rw [← sum_filter_add_sum_filter_not univ (fun j : Fin N => j.val ≤ half N)
        (fun j => f j (xs N a b j))]
    congr 1
    · exact sum_congr rfl (fun j hj => by simp [xs, encode, (mem_filter.mp hj).2])
    · exact sum_congr rfl (fun j hj => by simp [xs, encode, (mem_filter.mp hj).2])
  · intro j hj
    simpa [xs, encode, (mem_filter.mp hj).2] using hb j
  · intro j hj
    simpa [xs, encode, (mem_filter.mp hj).2] using hb j

/-- An integer exponential weight measured in grid units. -/
def mass (R t : ℝ) : ℤ := ⌊Real.exp t * R^192⌋

/-- One contribution to the output, given the total mass in grid units. -/
def term (R t v : ℝ) (d : ℤ) : ℤ :=
  ⌊q R (q R (Real.exp t) / ((d:ℝ) / R^192)) * v * R^192⌋

theorem head_eq (R : ℝ) (t v : Fin N → ℝ) :
    FullHead.head R t v =
      ((∑ j, term R (t j) (v j) (∑ k, mass R (t k)) : ℤ) : ℝ) / R^192 := by
  unfold FullHead.head term mass
  simp only [Int.cast_sum, sum_div, q]

abbrev Scores (N H : ℕ) := Fin H → Fin N → Token N → ℝ
abbrev Values (N H m : ℕ) := Fin H → Fin m → Fin N → Token N → ℝ

def E (R : ℝ) (t : Scores N H) (h : Fin H) : Local N :=
  fun j a => mass R (t h j a)

def U (R : ℝ) (t : Scores N H) (v : Values N H m) (h : Fin H) (k : Fin m)
    (d : ℤ) : Local N := fun j a => term R (t h j a) (v h k j a) d

def denom (R : ℝ) (t : Scores N H) (x : Fin N → Token N) (h : Fin H) : ℤ :=
  ∑ j, E R t h j (x j)

def result (R : ℝ) (t : Scores N H) (v : Values N H m) (x : Fin N → Token N)
    (h : Fin H) (k : Fin m) : ℝ :=
  FullHead.head R (fun j => t h j (x j)) (fun j => v h k j (x j))

/-- A word bound must hold only on true inputs with the given target.
The value functions and score functions may depend on position. -/
theorem lower [NeZero N] (hN : 3 ≤ N) (R : ℝ) (t : Scores N H) (v : Values N H m)
    (out : (Fin H → Fin m → ℝ) → Prop)
    (massBound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h j,
      |E R t h j (x j)| ≤ (2:ℤ)^p)
    (termBound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h k j,
      |U R t v h k (denom R t x h) j (x j)| ≤ (2:ℤ)^p)
    (solves : ∀ x : Fin N → Token N, x 0 = 1 →
      (out (result R t v x) ↔ ∃ j k, x 0 + x j + x k = 0)) :
    half N ≤ 2 * H * (m+1) * (p + Nat.clog 2 N + 2) := by
  let dl := fun (a : Arg N) h => sendL p a (E R t h)
  let dr := fun (b : Arg N) h => sendR p b (E R t h)
  let sl := fun (a : Arg N) (l r : Fin H → Word N p) (h : Fin H) (k : Fin m) =>
    sendL p a (U R t v h k (join (N:=N) (p:=p) (l h) (r h)))
  let sr := fun (b : Arg N) (l r : Fin H → Word N p) (h : Fin H) (k : Fin m) =>
    sendR p b (U R t v h k (join (N:=N) (p:=p) (l h) (r h)))
  let read := fun (l r : Fin H → Fin m → Word N p) h k =>
    ((join (N:=N) (p:=p) (l h k) (r h k) : ℤ) : ℝ) / R^192
  let ans := fun (_ _ : Fin H → Word N p) l r => out (read l r)
  have sim (a b : Arg N) :
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
      Transcript.intersects a b := by
    have ht : xs N a b 0 = 1 := by simp [xs, target]
    have d (h : Fin H) : join (N:=N) (p:=p) (dl a h) (dr b h) = denom R t (xs N a b) h :=
      split a b (E R t h) (massBound _ ht h)
    have recovers : read (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) =
        result R t v (xs N a b) := by
      funext h k
      simp only [read, sl, sr, d]
      rw [split a b _ (termBound _ ht h k)]
      exact (head_eq R _ _).symm
    change out (read _ _) ↔ _
    rw [recovers, solves _ ht]
    exact Encoding.correct hN a b
  have hcard := Transcript.bound dl dr sl sr ans sim
  simp only [Fintype.card_fun, Word, Fintype.card_fin] at hcard
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  refine hcard.trans_eq ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

end OneLayer

end UnitOneLayer

-- ===== GridVisible.lean =====
/-! Split-input lower bound for fixed-grid attention. As in OneLayer,
the scale is public and the word bounds refer to the integer ticks of
the exponential masses and the weighted summands. -/
noncomputable section UnitGridVisible
namespace GridVisible
open Finset RealLower DisjointCounts OneLayer Message
variable {N H m n p : ℕ} {T : Type}

abbrev Term (N : ℕ) (T : Type) := Fin N → T → ℤ

def send (p : ℕ) (S : Finset (Fin N)) (y : Fin N → T) (f : Term N T) : Word N p :=
  pack N p (∑ j ∈ S, f j (y j))

theorem split (S : Finset (Fin N)) (l r : Bits n → Fin N → T) (a b : Bits n)
    (f : Term N T) (hb : ∀ j, |f j (assemble S l r a b j)| ≤ (2:ℤ)^p) :
    join (N:=N) (p:=p) (send p S (l a) f) (send p Sᶜ (r b) f) =
      ∑ j, f j (assemble S l r a b j) := by
  unfold join send
  rw [unpack_sum,unpack_sum]
  · rw [← Finset.sum_add_sum_compl S]
    congr 1
    · exact sum_congr rfl fun j hj => by simp [assemble,hj]
    · exact sum_congr rfl fun j hj => by simp [assemble,mem_compl.mp hj]
  · intro j hj
    simpa [assemble,mem_compl.mp hj] using hb j
  · intro j hj
    simpa [assemble,hj] using hb j

structure Layer (N H m : ℕ) (T : Type) where
  R : ℝ
  t : Fin H → Fin N → T → ℝ
  v : Fin H → Fin m → Fin N → T → ℝ
  out : (Fin H → Fin m → ℝ) → ℕ

def E (A : Layer N H m T) (h : Fin H) : Term N T :=
  fun j a => mass A.R (A.t h j a)

def U (A : Layer N H m T) (h : Fin H) (k : Fin m) (d : ℤ) : Term N T :=
  fun j a => term A.R (A.t h j a) (A.v h k j a) d

def sumE (A : Layer N H m T) (x : Fin N → T) (h : Fin H) : ℤ :=
  ∑ j, E A h j (x j)

def fits (p : ℕ) (A : Layer N H m T) (x : Fin N → T) :=
  (∀ h j, |E A h j (x j)| ≤ (2:ℤ)^p) ∧
    ∀ h k j, |U A h k (sumE A x h) j (x j)| ≤ (2:ℤ)^p

def result (A : Layer N H m T) (x : Fin N → T) (h : Fin H) (k : Fin m) :=
  FullHead.head A.R (fun j => A.t h j (x j)) (fun j => A.v h k j (x j))

private theorem fool {D V : Type} [Fintype D] [Fintype V]
    (l r : Bits n → D) (a b : Bits n → D → D → V)
    (ans : D → D → V → V → Prop) (F : Bits n → Bits n → Prop)
    (hdiag : ∀ i, ¬ F i i) (hcross : ∀ i j, ¬ F i j → ¬ F j i → i = j)
    (he : ∀ i j, ans (l i) (r j) (a i (l i) (r j)) (b j (l i) (r j)) ↔ F i j) :
    2^n ≤ (Fintype.card D)^2 * (Fintype.card V)^2 := by
  let f := fun i => (l i, r i, a i (l i) (r i), b i (l i) (r i))
  have cross (i j) (h : f i = f j) : ¬ F i j := by
    have hl : l i = l j := congrArg Prod.fst h
    have hr : r i = r j := congrArg (fun y => y.2.1) h
    have hb : b i (l i) (r i) = b j (l j) (r j) := congrArg (fun y => y.2.2.2) h
    have hh : b j (l i) (r j) = b i (l i) (r i) := by rw [← hb.symm,hl]
    rw [← he,hh,← hr,he]
    exact hdiag i
  have hi : Function.Injective f := fun i j h => hcross i j (cross i j h) (cross j i h.symm)
  simpa [DisjointCounts.card_bits, Fintype.card_prod,pow_two,mul_comm,mul_assoc,mul_left_comm]
    using Fintype.card_le_of_injective f hi

theorem diagonal (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (A : Layer N H m T) (readout : ℕ → Prop)
    (hb : ∀ a b, fits p A (assemble S l r a b))
    (F : Bits n → Bits n → Prop)
    (hdiag : ∀ i, ¬ F i i) (hcross : ∀ i j, ¬ F i j → ¬ F j i → i = j)
    (hs : ∀ a b, readout (A.out (result A (assemble S l r a b))) ↔ F a b) :
    n ≤ 2*H*(m+1)*(p + Nat.clog 2 N + 2) := by
  let dl := fun a h => send p S (l a) (E A h)
  let dr := fun b h => send p Sᶜ (r b) (E A h)
  let sl := fun a (u v : Fin H → Word N p) h k =>
    send p S (l a) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let sr := fun b (u v : Fin H → Word N p) h k =>
    send p Sᶜ (r b) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let read := fun (u v : Fin H → Fin m → Word N p) h k =>
    ((join (N:=N) (p:=p) (u h k) (v h k) : ℤ) : ℝ) / A.R^192
  let ans := fun (_ _ : Fin H → Word N p) u v => readout (A.out (read u v))
  have sim (a b : Bits n) :
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
        F a b := by
    have d (h : Fin H) : join (N:=N) (p:=p) (dl a h) (dr b h) = sumE A (assemble S l r a b) h :=
      split S l r a b (E A h) ((hb a b).1 h)
    have he : read (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) =
        result A (assemble S l r a b) := by
      funext h k
      simp only [read,sl,sr,d]
      rw [split S l r a b _ ((hb a b).2 h k)]
      exact (head_eq _ _ _).symm
    change readout (A.out (read _ _)) ↔ _
    rw [he]
    exact hs _ _
  have hcard := fool dl dr sl sr ans F hdiag hcross sim
  simp only [Fintype.card_fun,Word,Fintype.card_fin] at hcard
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  refine hcard.trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  congr 1
  ring

theorem lower (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (A : Layer N H m T) (readout : ℕ → Prop)
    (hb : ∀ a b, fits p A (assemble S l r a b))
    (hs : ∀ a b, readout (A.out (result A (assemble S l r a b))) ↔ meets a b) :
    n ≤ 2*H*(m+1)*(p + Nat.clog 2 N + 2) := by
  let neg := fun b : Bits n => fun i => !(b i)
  refine diagonal S l (r ∘ neg) A readout (fun a b => hb a (neg b))
    (fun a b => meets a (neg b)) ?_ ?_ (fun a b => hs a (neg b))
  · rintro i ⟨j,hj,hj'⟩
    simp [neg,hj] at hj'
  · intro a b h k
    funext i
    cases ha : a i <;> cases hb : b i
    · rfl
    · exact False.elim (k ⟨i,hb,by simp [neg,ha]⟩)
    · exact False.elim (h ⟨i,ha,by simp [neg,hb]⟩)
    · rfl

end GridVisible

end UnitGridVisible

-- ===== GridRare.lean =====
/-!
The grid analogue of the one-sided comparison bound.  A disjoint accepted
pair is identified by its message transcript and its bitwise union.
-/
noncomputable section UnitGridRare
namespace GridRare
open Finset DisjointCounts RealLower OneLayer GridVisible
open scoped Classical
variable {N H m n p : ℕ} {T : Type}

def accepts (F : Bits n → Bits n → Prop) :=
  univ.filter (fun z : Bits n × Bits n => F z.1 z.2)

private theorem encode {D V : Type} [Fintype D] [Fintype V]
    (l r : Bits n → D) (a b : Bits n → D → D → V)
    (ans : D → D → V → V → Prop) (F : Bits n → Bits n → Prop)
    (hs : ∀ i j, F i j → ¬meets i j)
    (he : ∀ i j, ans (l i) (r j) (a i (l i) (r j)) (b j (l i) (r j)) ↔ F i j) :
    #(accepts F) ≤ (Fintype.card D)^2 * (Fintype.card V)^2 * 2^n := by
  let f := fun i j => (l i, r j, a i (l i) (r j), b j (l i) (r j))
  have cross (i j k z) (h : f i j = f k z) (ht : F i j) : ¬meets i z := by
    apply hs
    have hr : r j = r z := congrArg (fun y => y.2.1) h
    have hl : l i = l k := congrArg Prod.fst h
    have hb : b j (l i) (r j) = b z (l k) (r z) := congrArg (fun y => y.2.2.2) h
    have hh : b z (l i) (r z) = b j (l i) (r j) := by rw [hb,hl]
    rw [← he,hh,← hr,he]
    exact ht
  let enc := fun t : ↥(accepts F) =>
    (f t.val.1 t.val.2, (fun k => t.val.1 k || t.val.2 k))
  have inj : Function.Injective enc := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,z⟩,hk⟩ e
    have ci : F i j := (mem_filter.mp hi).2
    have ck : F k z := (mem_filter.mp hk).2
    have heq : f i j = f k z := congrArg Prod.fst e
    have p1 := cross _ _ _ _ heq ci
    have p2 := cross _ _ _ _ heq.symm ck
    have p3 := hs _ _ ci
    have p4 := hs _ _ ck
    have pairs (w : Fin n) : i w = k w ∧ j w = z w := by
      have ew : (i w || j w) = (k w || z w) :=
        congrArg (fun x => x.2 w) e
      have a1 : ¬(i w = true ∧ z w = true) := fun h => p1 ⟨w,h⟩
      have a2 : ¬(k w = true ∧ j w = true) := fun h => p2 ⟨w,h⟩
      have a3 : ¬(i w = true ∧ j w = true) := fun h => p3 ⟨w,h⟩
      have a4 : ¬(k w = true ∧ z w = true) := fun h => p4 ⟨w,h⟩
      revert ew a1 a2 a3 a4
      cases i w <;> cases j w <;> cases k w <;> cases z w <;> decide
    exact Subtype.ext (Prod.ext (funext fun w => (pairs w).1) (funext fun w => (pairs w).2))
  have sz := Fintype.card_le_of_injective enc inj
  simpa [Fintype.card_prod, Fintype.card_fun, pow_two, mul_comm,mul_assoc,mul_left_comm]
    using sz

theorem bound (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (A : Layer N H m T)
    (hb : ∀ a b, fits p A (assemble S l r a b))
    (decision : (Fin H → Fin m → ℝ) → Prop)
    (F : Bits n → Bits n → Prop)
    (hs : ∀ i j, F i j → ¬meets i j)
    (heq : ∀ a b, decision (result A (assemble S l r a b)) ↔ F a b) :
    #(accepts F) ≤ 2^(2*H*(m+1)*(p + Nat.clog 2 N + 2)) * 2^n := by
  let dl := fun a h => send p S (l a) (E A h)
  let dr := fun b h => send p Sᶜ (r b) (E A h)
  let sl := fun a (u v : Fin H → Word N p) h k =>
    send p S (l a) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let sr := fun b (u v : Fin H → Word N p) h k =>
    send p Sᶜ (r b) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let read := fun (u v : Fin H → Fin m → Word N p) h k =>
    ((join (N:=N) (p:=p) (u h k) (v h k) : ℤ) : ℝ) / A.R^192
  let ans := fun (_ _ : Fin H → Word N p) u v => decision (read u v)
  have sim (a b : Bits n) :
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
        F a b := by
    have d (h : Fin H) : join (N:=N) (p:=p) (dl a h) (dr b h) = sumE A (assemble S l r a b) h :=
      GridVisible.split S l r a b (E A h) ((hb a b).1 h)
    have he : read (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) =
        result A (assemble S l r a b) := by
      funext h k
      simp only [read,sl,sr,d]
      rw [GridVisible.split S l r a b _ ((hb a b).2 h k)]
      exact (head_eq _ _ _).symm
    change decision (read _ _) ↔ _
    rw [he]
    exact heq _ _
  have hc := encode dl dr sl sr ans F hs sim
  simp only [Fintype.card_fun,Word,Fintype.card_fin] at hc
  refine hc.trans_eq ?_
  congr 1
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  congr 1
  ring

end GridRare

end UnitGridRare

-- ===== UnionBound.lean =====
/-!
A sufficient condition for simultaneously distinct states on one input.
The underlying finite sample may be partitioned differently for every
pair of probes, provided each section supports the indicated comparison test.
-/
noncomputable section UnitUnionBound
namespace FirstState
open Finset
open scoped Classical

variable {Ω Y : Type} [Fintype Ω] [Nonempty Ω] {n c N : ℕ}

theorem union_bound (hn : 0 < N) (states : Ω → Fin N → Y)
    (small : ∀ i j, i ≠ j →
      N^2 * #(univ.filter fun w => states w i = states w j) < Fintype.card Ω) :
    ∃ w, Function.Injective (states w) := by
  let B := fun z : Fin N × Fin N => univ.filter
    (fun w => z.1 ≠ z.2 ∧ states w z.1 = states w z.2)
  have per (z) : N^2 * #(B z) < Fintype.card Ω := by
    by_cases e : z.1 = z.2
    · simpa [B,e] using Fintype.card_pos (α := Ω)
    · simpa [B,e] using small z.1 z.2 e
  have step : N^2 * #(univ.biUnion B) < N^2 * Fintype.card Ω := calc
    _ ≤ N^2 * ∑ z, #(B z) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ z, N^2 * #(B z) := mul_sum _ _ _
    _ < ∑ _z : Fin N × Fin N, Fintype.card Ω := by
      letI : NeZero N := ⟨hn.ne'⟩
      exact sum_lt_sum_of_nonempty univ_nonempty fun z _ => per z
    _ = _ := by simp [Fintype.card_prod,pow_two]
  have proper : #(univ.biUnion B) < #(univ : Finset Ω) := by
    rw [card_univ]
    exact Nat.lt_of_mul_lt_mul_left step
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card proper
  refine ⟨w, fun i j eq => ?_⟩
  by_contra hij
  exact hw (mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨mem_univ _,hij,eq⟩⟩)

theorem sections {X : Type} [Fintype X] {r d : ℕ} (B : Finset Ω)
    (section_id : Ω → X) (size : Fintype.card Ω = Fintype.card X * 3^r)
    (test : ∀ x, (#(B.filter fun w => section_id w = x))^9 ≤ 16384^r * (100^9)^d)
    (margin : (N^2)^9 * (16384^r * (100^9)^d) < 19683^r) :
    N^2 * #B < Fintype.card Ω := by
  haveI : Nonempty X := ⟨section_id (Classical.arbitrary Ω)⟩
  have cnt : ∑ x, #(B.filter fun w => section_id w = x) = #B :=
    card_eq_sum_card_fiberwise (f := section_id) (fun _ _ => mem_univ _)
      |>.symm
  rw [← cnt,mul_sum,size]
  calc
    _ < ∑ _x : X, 3^r := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      apply (Nat.pow_lt_pow_iff_left (n:=9) (by decide)).mp
      rw [mul_pow, ← pow_mul (3 : ℕ) r 9, Nat.mul_comm r 9, pow_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (test x)) margin
    _ = _ := by simp

end FirstState

end UnitUnionBound

-- ===== GTCorruption.lean =====
section UnitGTCorruption
/-!
Rectangle-to-adaptive real comparison transfer for a generic signed matrix
`w : α → β → ℝ`.

If every combinatorial rectangle `A × B` satisfies
`∑ a ∈ A, ∑ b ∈ B, w a b ≤ L * (#A * #B)^(7/12)` with `L ≥ 0`, then for any
depth-`h` adaptive weak real comparison tree with `Bool` leaves, the sum of
`w` over accepted pairs in `A × B` is at most `100^h * L * (#A * #B)^(7/12)`.

The inductive core uses the equivalent 12th-power polynomial cap
`0 ≤ s → s^12 ≤ (100^12)^h * L^12 * (#A * #B)^7` with integer cardinalities,
handling signed weights, empty sides, singletons, and arbitrary ties.
-/
noncomputable section
namespace GTCorruption
open Finset QueryTree

variable {α β : Type} {h : ℕ}

/-- Sum of a signed matrix `w` over the combinatorial rectangle `A × B`. -/
def rectSum (w : α → β → ℝ) (A : Finset α) (B : Finset β) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, w a b

/-- Sum of `w` over pairs `(a, b) ∈ A × B` accepted (`true`) by `tree`. -/
def acceptSum (w : α → β → ℝ) (tree : Tree α β Bool h)
    (A : Finset α) (B : Finset β) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, if tree.run a b then w a b else 0

/-- 12th-power polynomial form of `s ≤ 100^h * L * (a * b)^(7/12)`. -/
def cap (L : ℝ) (h a b : ℕ) (s : ℝ) : Prop :=
  0 ≤ s → s ^ 12 ≤ (100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7

theorem acceptSum_eq_sum_filter (w : α → β → ℝ) (tree : Tree α β Bool h)
    (A : Finset α) (B : Finset β) :
    acceptSum w tree A B =
      ∑ z ∈ (A ×ˢ B).filter (fun z => tree.run z.1 z.2), w z.1 z.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  rfl

theorem cap_zero (L : ℝ) (h a b : ℕ) : cap L h a b 0 := by
  intro _
  have hrhs : (0 : ℝ) ≤ (100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7 := by positivity
  simpa using hrhs

theorem cap_mono {L : ℝ} {h₁ h₂ a₁ a₂ b₁ b₂ : ℕ} {s : ℝ}
    (hh : h₁ ≤ h₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : cap L h₁ a₁ b₁ s) :
    cap L h₂ a₂ b₂ s := by
  intro hs
  have hpow : (100 ^ 12 : ℝ) ^ h₁ ≤ (100 ^ 12 : ℝ) ^ h₂ :=
    pow_le_pow_right₀ (by norm_num) hh
  have hab : ((a₁ : ℝ) * b₁) ^ 7 ≤ ((a₂ : ℝ) * b₂) ^ 7 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 7
    exact mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hb) (by positivity) (by positivity)
  calc
    s ^ 12 ≤ (100 ^ 12 : ℝ) ^ h₁ * L ^ 12 * ((a₁ : ℝ) * b₁) ^ 7 := hc hs
    _ ≤ (100 ^ 12 : ℝ) ^ h₂ * L ^ 12 * ((a₁ : ℝ) * b₁) ^ 7 := by
      gcongr
    _ ≤ (100 ^ 12 : ℝ) ^ h₂ * L ^ 12 * ((a₂ : ℝ) * b₂) ^ 7 := by
      gcongr

theorem cap_iff_le {L : ℝ} (hL : 0 ≤ L) (h a b : ℕ) (s : ℝ) :
    cap L h a b s ↔ s ≤ (100 : ℝ) ^ h * L * ((a : ℝ) * b) ^ (7 / 12 : ℝ) := by
  set R : ℝ := (100 : ℝ) ^ h * L * ((a : ℝ) * b) ^ (7 / 12 : ℝ)
  have hR0 : 0 ≤ R := by positivity
  have hR12 : R ^ 12 = (100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7 := by
    have hab : (0 : ℝ) ≤ (a : ℝ) * b := by positivity
    have hrpow : (((a : ℝ) * b) ^ (7 / 12 : ℝ)) ^ (12 : ℕ) = ((a : ℝ) * b) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast (((a : ℝ) * b) ^ (7 / 12 : ℝ)) 12,
          ← Real.rpow_mul hab, show (7 / 12 : ℝ) * (12 : ℕ) = (7 : ℕ) by norm_num,
          Real.rpow_natCast]
    have h100 : ((100 : ℝ) ^ h) ^ 12 = (100 ^ 12 : ℝ) ^ h := by
      rw [← pow_mul, mul_comm h 12, pow_mul]
    simp only [R, mul_pow, hrpow, h100]
  constructor
  · intro hc
    by_cases hs : 0 ≤ s
    · exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) hR0 (by rw [hR12]; exact hc hs)
    · linarith
  · intro hle hs
    rw [← hR12]
    exact pow_le_pow_left₀ hs hle 12

private theorem cap_cross {L : ℝ} {h a b i j : ℕ} {s e : ℝ}
    (bad : ¬ cap L (h + 1) a b s) (child : cap L h i j e)
    (ia : i ≤ a) (jb : j ≤ b) : 100 * e < s := by
  simp only [cap, Classical.not_imp, not_le] at bad
  obtain ⟨hs0, hsgt⟩ := bad
  have hrhs0 : (0 : ℝ) ≤ (100 ^ 12 : ℝ) ^ (h + 1) * L ^ 12 * ((a : ℝ) * b) ^ 7 := by positivity
  have hspos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with rfl | hlt
    · simp at hsgt
      linarith
    · exact hlt
  by_cases he : 0 ≤ e
  · have hchild := child he
    have hij : ((i : ℝ) * j) ^ 7 ≤ ((a : ℝ) * b) ^ 7 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 7
      exact mul_le_mul (by exact_mod_cast ia) (by exact_mod_cast jb) (by positivity) (by positivity)
    have hpow : (100 * e) ^ 12 < s ^ 12 := by
      calc
        (100 * e) ^ 12 = (100 ^ 12 : ℝ) * e ^ 12 := by ring
        _ ≤ (100 ^ 12 : ℝ) * ((100 ^ 12 : ℝ) ^ h * L ^ 12 * ((i : ℝ) * j) ^ 7) := by
          gcongr
        _ = (100 ^ 12 : ℝ) ^ (h + 1) * L ^ 12 * ((i : ℝ) * j) ^ 7 := by
          rw [pow_succ]; ring
        _ ≤ (100 ^ 12 : ℝ) ^ (h + 1) * L ^ 12 * ((a : ℝ) * b) ^ 7 := by
          gcongr
        _ < s ^ 12 := hsgt
    by_contra! hge
    have hge_pow : s ^ 12 ≤ (100 * e) ^ 12 := pow_le_pow_left₀ hs0 hge 12
    linarith
  · linarith

private theorem cap_same {L : ℝ} {h a b i j : ℕ} {s e : ℝ}
    (bad : ¬ cap L h a b s) (child : cap L h i j e)
    (ia : 3 * i ≤ 2 * a) (jb : j ≤ b) :
    100 * e * ((a : ℝ) * b) ≤ 49 * s * ((i : ℝ) * b + a * j) := by
  simp only [cap, Classical.not_imp, not_le] at bad
  obtain ⟨hs0, hsgt⟩ := bad
  by_cases he : 0 ≤ e
  · have hchild := child he
    have hrel : e ^ 12 * ((a : ℝ) * b) ^ 7 ≤ s ^ 12 * ((i : ℝ) * j) ^ 7 := by
      calc
        e ^ 12 * ((a : ℝ) * b) ^ 7
          ≤ ((100 ^ 12 : ℝ) ^ h * L ^ 12 * ((i : ℝ) * j) ^ 7) * ((a : ℝ) * b) ^ 7 :=
            mul_le_mul_of_nonneg_right hchild (by positivity)
        _ = ((100 ^ 12 : ℝ) ^ h * L ^ 12 * ((a : ℝ) * b) ^ 7) * ((i : ℝ) * j) ^ 7 := by ring
        _ ≤ s ^ 12 * ((i : ℝ) * j) ^ 7 :=
            mul_le_mul_of_nonneg_right hsgt.le (by positivity)
    have hia : (3 : ℝ) * i ≤ 2 * a := by exact_mod_cast ia
    have hjb : (j : ℝ) ≤ b := by exact_mod_cast jb
    have harea : 3 * ((i : ℝ) * j) ≤ 2 * ((a : ℝ) * b) := by nlinarith
    have hamgm : 4 * ((i : ℝ) * j) * ((a : ℝ) * b) ≤ ((i : ℝ) * b + a * j) ^ 2 := by
      nlinarith [sq_nonneg ((i : ℝ) * b - a * j)]
    have hconst : (100 : ℝ) ^ 24 * 2 ^ 2 ≤ 3 ^ 2 * 49 ^ 24 * 4 ^ 12 := by norm_num
    apply le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3 ^ 2)
    calc
      (3 : ℝ) ^ 2 * (100 * e * ((a : ℝ) * b)) ^ 24
        = 3 ^ 2 * 100 ^ 24 * ((a : ℝ) * b) ^ 10 * (e ^ 12 * ((a : ℝ) * b) ^ 7) ^ 2 := by ring
      _ ≤ 3 ^ 2 * 100 ^ 24 * ((a : ℝ) * b) ^ 10 * (s ^ 12 * ((i : ℝ) * j) ^ 7) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrel 2) (by positivity)
      _ = 100 ^ 24 * s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 10 * (3 * ((i : ℝ) * j)) ^ 2 := by ring
      _ ≤ 100 ^ 24 * s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 10 * (2 * ((a : ℝ) * b)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harea 2) (by positivity)
      _ = (100 ^ 24 * 2 ^ 2) * (s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 12) := by ring
      _ ≤ (3 ^ 2 * 49 ^ 24 * 4 ^ 12) * (s ^ 24 * ((i : ℝ) * j) ^ 12 * ((a : ℝ) * b) ^ 12) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 3 ^ 2 * 49 ^ 24 * s ^ 24 * (4 * ((i : ℝ) * j) * ((a : ℝ) * b)) ^ 12 := by ring
      _ ≤ 3 ^ 2 * 49 ^ 24 * s ^ 24 * (((i : ℝ) * b + a * j) ^ 2) ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hamgm 12) (by positivity)
      _ = 3 ^ 2 * (49 * s * ((i : ℝ) * b + a * j)) ^ 24 := by ring
  · have h1 : 100 * e * ((a : ℝ) * b) ≤ 0 := by nlinarith [show (0 : ℝ) ≤ (a : ℝ) * b by positivity]
    have h2 : 0 ≤ 49 * s * ((i : ℝ) * b + a * j) := by positivity
    linarith

theorem cap_combine {L : ℝ} {h a b a₀ a₁ b₀ b₁ : ℕ} {u v w z s : ℝ}
    (ha : a₀ + a₁ = a) (hb : b₀ + b₁ = b)
    (hpos : 0 < a * b) (h0 : 3 * a₀ ≤ 2 * a) (h1 : 3 * a₁ ≤ 2 * a)
    (hs : u + v + w + z = s)
    (hu : cap L (h + 1) a₀ b₀ u) (hv : cap L h a₀ b₁ v)
    (hw : cap L h a₁ b₀ w) (hz : cap L (h + 1) a₁ b₁ z) :
    cap L (h + 1) a b s := by
  by_contra bad
  have hlow := cap_same bad hu h0 (by omega)
  have hhigh := cap_same bad hz h1 (by omega)
  have hv' := cap_cross bad hv (by omega) (by omega)
  have hw' := cap_cross bad hw (by omega) (by omega)
  have haR : (a₀ : ℝ) + a₁ = a := by exact_mod_cast ha
  have hbR : (b₀ : ℝ) + b₁ = b := by exact_mod_cast hb
  have hab_pos : (0 : ℝ) < (a : ℝ) * b := by
    have : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by exact_mod_cast hpos
    simpa [Nat.cast_mul] using this
  have hdiag_mul : 100 * (u + z) * ((a : ℝ) * b) ≤ 98 * s * ((a : ℝ) * b) := by
    calc
      100 * (u + z) * ((a : ℝ) * b)
        = 100 * u * ((a : ℝ) * b) + 100 * z * ((a : ℝ) * b) := by ring
      _ ≤ 49 * s * ((a₀ : ℝ) * b + a * b₀) + 49 * s * ((a₁ : ℝ) * b + a * b₁) :=
          add_le_add hlow hhigh
      _ = 49 * s * (((a₀ : ℝ) + a₁) * b + a * ((b₀ : ℝ) + b₁)) := by ring
      _ = 98 * s * ((a : ℝ) * b) := by rw [haR, hbR]; ring
  have hdiag : 100 * (u + z) ≤ 98 * s := le_of_mul_le_mul_right hdiag_mul hab_pos
  linarith

private theorem acceptSum_parts [DecidableEq α] [DecidableEq β]
    (w : α → β → ℝ) (tree : Tree α β Bool h)
    {A A₀ A₁ : Finset α} {B B₀ B₁ : Finset β}
    (da : Disjoint A₀ A₁) (ua : A₀ ∪ A₁ = A)
    (db : Disjoint B₀ B₁) (ub : B₀ ∪ B₁ = B) :
    acceptSum w tree A₀ B₀ + acceptSum w tree A₀ B₁ +
      acceptSum w tree A₁ B₀ + acceptSum w tree A₁ B₁ =
      acceptSum w tree A B := by
  unfold acceptSum
  rw [← ua, ← ub, Finset.sum_union da]
  simp only [Finset.sum_union db, Finset.sum_add_distrib]
  ring

private theorem acceptSum_leaf (w : α → β → ℝ) {L : ℝ}
    (hrect : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B))
    (res : Bool) (A : Finset α) (B : Finset β) :
    cap L 0 #A #B (acceptSum w (Tree.leaf res) A B) := by
  cases res
  · simp only [acceptSum, Tree.run, Bool.false_eq_true, ↓reduceIte, sum_const_zero]
    exact cap_zero L 0 #A #B
  · simpa only [acceptSum, rectSum, Tree.run, ↓reduceIte] using hrect A B

private theorem acceptSum_singleton (w : α → β → ℝ) {L : ℝ}
    (hrect : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B))
    (tree : Tree α β Bool h) (a₀ : α) (B : Finset β) :
    cap L h #({a₀} : Finset α) #B (acceptSum w tree {a₀} B) := by
  let B' := B.filter (fun b => tree.run a₀ b)
  have hsum : acceptSum w tree {a₀} B = rectSum w {a₀} B' := by
    simp [acceptSum, rectSum, B', Finset.sum_filter]
  rw [hsum]
  exact cap_mono (Nat.zero_le h) le_rfl (card_filter_le _ _) (hrect {a₀} B')

/-- Main 12th-power cap transfer from rectangles to depth-`h` adaptive weak real comparison trees. -/
theorem acceptSum_cap (w : α → β → ℝ) {L : ℝ}
    (hrect : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B))
    (tree : Tree α β Bool h) (A : Finset α) (B : Finset β) :
    cap L h #A #B (acceptSum w tree A B) := by
  classical
  induction tree generalizing A B with
  | leaf res => exact acceptSum_leaf w hrect res A B
  | @ask h f g yes no hy hn =>
    generalize hsize : #A = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m ih =>
      subst m
      by_cases hB : B = ∅
      · subst hB
        simp only [acceptSum, sum_empty, sum_const_zero]
        exact cap_zero L (h + 1) #A 0
      by_cases hA : 2 ≤ #A
      · obtain ⟨A₀, A₁, cut, da, ua, h0, h1, low, high⟩ := MedianSplit.split A f hA
        let B₀ := B.filter (fun b => g b ≤ cut)
        let B₁ := B \ B₀
        have db : Disjoint B₀ B₁ := disjoint_sdiff
        have ub : B₀ ∪ B₁ = B := union_sdiff_of_subset (filter_subset _ _)
        have ca : #A₀ + #A₁ = #A := (card_union_of_disjoint da).symm.trans (congrArg card ua)
        have cb : #B₀ + #B₁ = #B := (card_union_of_disjoint db).symm.trans (congrArg card ub)
        have hpos : 0 < #A * #B := Nat.mul_pos (by omega) (card_pos.mpr (nonempty_iff_ne_empty.mpr hB))
        have hno : acceptSum w (Tree.ask f g yes no) A₀ B₁ = acceptSum w no A₀ B₁ := by
          unfold acceptSum
          refine sum_congr rfl fun a haa => sum_congr rfl fun b hbb => ?_
          have ht : ¬ g b ≤ f a := fun hba =>
            (mem_sdiff.mp hbb).2 (mem_filter.mpr ⟨sdiff_subset hbb, hba.trans (low a haa)⟩)
          simp only [Tree.run, if_neg ht]
        have hyes : acceptSum w (Tree.ask f g yes no) A₁ B₀ = acceptSum w yes A₁ B₀ := by
          unfold acceptSum
          refine sum_congr rfl fun a haa => sum_congr rfl fun b hbb => ?_
          have ht : g b ≤ f a := (mem_filter.mp hbb).2.trans (high a haa)
          simp only [Tree.run, if_pos ht]
        exact cap_combine ca cb hpos h0 h1 (acceptSum_parts w _ da ua db ub)
          (ih #A₀ (by omega) A₀ B₀ rfl)
          (hno ▸ hn A₀ B₁)
          (hyes ▸ hy A₁ B₀)
          (ih #A₁ (by omega) A₁ B₁ rfl)
      · have hle1 : #A = 0 ∨ #A = 1 := by omega
        rcases hle1 with hA0 | hA1
        · have hAe : A = ∅ := card_eq_zero.mp hA0
          subst hAe
          simp only [acceptSum, sum_empty]
          exact cap_zero L (h + 1) 0 #B
        · obtain ⟨a₀, rfl⟩ := card_eq_one.mp hA1
          exact acceptSum_singleton w hrect (Tree.ask f g yes no) a₀ B

/-- Main `(7/12 : ℝ)` rectangle-to-comparison-tree bound with integer cardinalities. -/
theorem acceptSum_le (w : α → β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hrect : ∀ A : Finset α, ∀ B : Finset β,
      rectSum w A B ≤ L * ((#A : ℝ) * #B) ^ (7 / 12 : ℝ))
    (tree : Tree α β Bool h) (A : Finset α) (B : Finset β) :
    acceptSum w tree A B ≤ (100 : ℝ) ^ h * L * ((#A : ℝ) * #B) ^ (7 / 12 : ℝ) := by
  have hrect_cap : ∀ A : Finset α, ∀ B : Finset β, cap L 0 #A #B (rectSum w A B) := by
    intro A B
    rw [cap_iff_le hL]
    simpa only [pow_zero, one_mul] using hrect A B
  exact (cap_iff_le hL h #A #B _).mp (acceptSum_cap w hrect_cap tree A B)

/-- Marginal-density form over finite nonempty types. -/
theorem acceptSum_density_le [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (w : α → β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hrect : ∀ A : Finset α, ∀ B : Finset β,
      rectSum w A B ≤ L * (((#A : ℝ) / Fintype.card α) * ((#B : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ))
    (tree : Tree α β Bool h) (A : Finset α) (B : Finset β) :
    acceptSum w tree A B ≤
      (100 : ℝ) ^ h * L * (((#A : ℝ) / Fintype.card α) * ((#B : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ) := by
  set D : ℝ := ((Fintype.card α : ℝ) * Fintype.card β) ^ (7 / 12 : ℝ)
  have hDpos : 0 < D := by
    have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
    have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos (α := β)
    exact Real.rpow_pos_of_pos (mul_pos hα hβ) _
  have hrewrite : ∀ (X : Finset α) (Y : Finset β),
      (((X.card : ℝ) / Fintype.card α) * ((Y.card : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ) =
        ((X.card : ℝ) * Y.card) ^ (7 / 12 : ℝ) / D := by
    intro X Y
    have heq : ((X.card : ℝ) / Fintype.card α) * ((Y.card : ℝ) / Fintype.card β) =
        ((X.card : ℝ) * Y.card) / ((Fintype.card α : ℝ) * Fintype.card β) := by ring
    rw [heq, Real.div_rpow (by positivity) (by positivity)]
  have hL' : 0 ≤ L / D := div_nonneg hL hDpos.le
  have hrect' : ∀ X : Finset α, ∀ Y : Finset β,
      rectSum w X Y ≤ (L / D) * ((#X : ℝ) * #Y) ^ (7 / 12 : ℝ) := by
    intro X Y
    have h1 := hrect X Y
    rw [hrewrite X Y] at h1
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using h1
  have hres := acceptSum_le w hL' hrect' tree A B
  rw [hrewrite A B]
  calc
    acceptSum w tree A B ≤ (100 : ℝ) ^ h * (L / D) * ((#A : ℝ) * #B) ^ (7 / 12 : ℝ) := hres
    _ = (100 : ℝ) ^ h * L * (((#A : ℝ) * #B) ^ (7 / 12 : ℝ) / D) := by ring

/-- Full-matrix (`univ × univ`) specialization of `acceptSum_density_le`. -/
theorem acceptSum_univ_le [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (w : α → β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hrect : ∀ A : Finset α, ∀ B : Finset β,
      rectSum w A B ≤ L * (((#A : ℝ) / Fintype.card α) * ((#B : ℝ) / Fintype.card β)) ^ (7 / 12 : ℝ))
    (tree : Tree α β Bool h) :
    acceptSum w tree univ univ ≤ (100 : ℝ) ^ h * L := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := α)
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := β)
  have h := acceptSum_density_le w hL hrect tree univ univ
  simpa only [card_univ, div_self hα, div_self hβ, mul_one, Real.one_rpow] using h

end GTCorruption
end

end UnitGTCorruption

-- ===== MarkPacking.lean =====
/-!
# Packing the marks: deterministic infrequent-workers lemma

Given finite sets of bits `I`, queries `Q` (`|Q| ≤ 2 r²`), and workers `W` (`|W| ≤ 4 r²`)
with `r ≥ 1`, and a marking relation `E : I → Q → W → Prop` satisfying the capacity bound
that every pair of subsets `(T, Z)` marks at most `a * (|T| + |Z|)` bits `i`, the number of
pairs `(i, t)` incident to some worker `z` of degree at most `r` in graph `i` is at most
`24 * a * r ^ 3`.

The proof samples independent uniform colorings `(f, g) : (Q → Fin r) × (W → Fin r)`,
selecting cells mapped to `0 : Fin r`, and establishes exact natural-number moment bounds
and Cauchy–Schwarz without division or real-valued probability spaces.
-/

noncomputable section UnitMarkPacking

namespace MarkPacking

open Finset
open scoped Classical

section Counting

variable {α : Type*} [Fintype α]

/-- Every value `c : Fin r` occurs equally often as `f x` over all functions `f : α → Fin r`. -/
private lemma card_filter_eval_eq (x : α) {r : ℕ} (c₀ c : Fin r) :
    #(univ.filter fun f : α → Fin r => f x = c) =
      #(univ.filter fun f : α → Fin r => f x = c₀) := by
  refine Finset.card_bij (fun f _ => fun a => Equiv.swap c c₀ (f a)) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rw [hf, Equiv.swap_apply_left]
  · intro f₁ _ f₂ _ h
    funext a
    exact (Equiv.swap c c₀).injective (congrFun h a)
  · intro g hg
    refine ⟨fun a => Equiv.swap c c₀ (g a), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [hg, Equiv.swap_apply_right]
    · funext a
      exact Equiv.swap_apply_self c c₀ (g a)

/-- Exact single-coordinate counting over `α → Fin r`. -/
lemma mul_card_filter_eval_eq (x : α) {r : ℕ} (c₀ : Fin r) :
    r * #(univ.filter fun f : α → Fin r => f x = c₀) = Fintype.card (α → Fin r) := by
  have hfib :=
    Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (α → Fin r)))
      (t := (univ : Finset (Fin r))) (f := fun f => f x) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [hfib]
  trans ∑ _c : Fin r, #(univ.filter fun f : α → Fin r => f x = c₀)
  · simp [Finset.sum_const]
  · refine Finset.sum_congr rfl fun c _ => ?_
    exact (card_filter_eval_eq x c₀ c).symm

/-- Every pair `(c₁, c₂) : Fin r × Fin r` occurs equally often as `(f x, f y)` when `x ≠ y`. -/
private lemma card_filter_eval_pair_eq {x y : α} (hxy : x ≠ y) {r : ℕ}
    (c₀ c₁ c₂ : Fin r) :
    #(univ.filter fun f : α → Fin r => f x = c₁ ∧ f y = c₂) =
      #(univ.filter fun f : α → Fin r => f x = c₀ ∧ f y = c₀) := by
  let φ : (α → Fin r) → (α → Fin r) := fun f a =>
    if a = x then Equiv.swap c₁ c₀ (f a)
    else if a = y then Equiv.swap c₂ c₀ (f a)
    else f a
  have hinv : ∀ f, φ (φ f) = f := by
    intro f
    funext a
    by_cases hax : a = x
    · simp [φ, hax]
    · by_cases hay : a = y
      · simp [φ, hay, hxy.symm]
      · simp [φ, hax, hay]
  refine Finset.card_bij (fun f _ => φ f) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨?_, ?_⟩
    · simp [φ, hf.1]
    · simp [φ, hxy.symm, hf.2]
  · intro f₁ _ f₂ _ h
    dsimp only at h
    calc
      f₁ = φ (φ f₁) := (hinv f₁).symm
      _ = φ (φ f₂) := by rw [h]
      _ = f₂ := hinv f₂
  · intro g hg
    refine ⟨φ g, ?_, hinv g⟩
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    refine ⟨?_, ?_⟩
    · simp [φ, hg.1]
    · simp [φ, hxy.symm, hg.2]

/-- Exact two-coordinate counting over `α → Fin r` for distinct `x ≠ y`. -/
lemma sq_mul_card_filter_eval_pair_eq {x y : α} (hxy : x ≠ y) {r : ℕ} (c₀ : Fin r) :
    r ^ 2 * #(univ.filter fun f : α → Fin r => f x = c₀ ∧ f y = c₀) =
      Fintype.card (α → Fin r) := by
  have hfib :=
    Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (α → Fin r)))
      (t := (univ : Finset (Fin r × Fin r))) (f := fun f => (f x, f y))
      (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at hfib
  rw [hfib]
  trans ∑ _p : Fin r × Fin r, #(univ.filter fun f : α → Fin r => f x = c₀ ∧ f y = c₀)
  · simp [Finset.sum_const, sq]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have heq :
        (univ.filter fun f : α → Fin r => (f x, f y) = p) =
          (univ.filter fun f : α → Fin r => f x = p.1 ∧ f y = p.2) := by
      ext f
      simp [Prod.ext_iff]
    rw [heq]
    exact (card_filter_eval_pair_eq hxy c₀ p.1 p.2).symm

end Counting

section Core

variable {I Q W : Type*} [Fintype I] [Fintype Q] [Fintype W]

/-- Degree of worker `z` in the marking graph for bit `i`. -/
def workerDeg (E : I → Q → W → Prop) (i : I) (z : W) : ℕ :=
  #(univ.filter fun t : Q => E i t z)

/-- Set of bit indices `i` with an edge internal to `(T, Z)`. -/
def markedIndices (E : I → Q → W → Prop) (T : Finset Q) (Z : Finset W) : Finset I :=
  univ.filter fun i : I => ∃ t ∈ T, ∃ z ∈ Z, E i t z

/-- Capacity property: every `(T, Z)` marks at most `a * (#T + #Z)` bits `i`. -/
def HasCapacity (E : I → Q → W → Prop) (a : ℕ) : Prop :=
  ∀ (T : Finset Q) (Z : Finset W), #(markedIndices E T Z) ≤ a * (#T + #Z)

/-- Queries `t` incident to some worker of degree `≤ r` in graph `i`. -/
def infrequentQueries (E : I → Q → W → Prop) (r : ℕ) (i : I) : Finset Q :=
  univ.filter fun t : Q => ∃ z : W, E i t z ∧ workerDeg E i z ≤ r

/-- Pairs `(i, t)` incident to some worker of degree `≤ r` in graph `i`. -/
def infrequentPairs (E : I → Q → W → Prop) (r : ℕ) : Finset (I × Q) :=
  univ.filter fun p : I × Q => ∃ z : W, E p.1 p.2 z ∧ workerDeg E p.1 z ≤ r

private abbrev Sample (Q W : Type*) (r : ℕ) := (Q → Fin r) × (W → Fin r)

private lemma card_sample_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < Fintype.card (Sample Q W r) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Fintype.card_pos

private lemma card_filter_sample_prod {r : ℕ}
    (P : (Q → Fin r) → Prop) (R : (W → Fin r) → Prop)
    [DecidablePred P] [DecidablePred R] [DecidablePred fun ω : Sample Q W r => P ω.1 ∧ R ω.2] :
    #(univ.filter fun ω : Sample Q W r => P ω.1 ∧ R ω.2) =
      #(univ.filter P) * #(univ.filter R) := by
  have h :
      (univ.filter fun ω : Sample Q W r => P ω.1 ∧ R ω.2) =
        (univ.filter P) ×ˢ (univ.filter R) := by
    ext ⟨f, g⟩
    simp
  rw [h, Finset.card_product]

private lemma mul_card_sample_fst {r : ℕ} (c₀ : Fin r) (t : Q) :
    r * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀) =
      Fintype.card (Sample Q W r) := by
  have h :
      #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀) =
        #(univ.filter fun f : Q → Fin r => f t = c₀) * Fintype.card (W → Fin r) := by
    have h1 := card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun f => f t = c₀) (fun _ => True)
    convert h1 using 1
    · congr 1; ext ω; simp
    · simp [Finset.card_univ]
  rw [h, ← mul_assoc, mul_card_filter_eval_eq t c₀, Fintype.card_prod]

private lemma mul_card_sample_snd {r : ℕ} (c₀ : Fin r) (z : W) :
    r * #(univ.filter fun ω : Sample Q W r => ω.2 z = c₀) =
      Fintype.card (Sample Q W r) := by
  have h :
      #(univ.filter fun ω : Sample Q W r => ω.2 z = c₀) =
        Fintype.card (Q → Fin r) * #(univ.filter fun g : W → Fin r => g z = c₀) := by
    have h1 := card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun _ => True) (fun g => g z = c₀)
    convert h1 using 1
    · congr 1; ext ω; simp
    · simp [Finset.card_univ]
  rw [h, mul_left_comm, mul_card_filter_eval_eq z c₀, Fintype.card_prod]

private lemma sq_mul_card_sample_edge {r : ℕ} (c₀ : Fin r) (t : Q) (z : W) :
    r ^ 2 * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 z = c₀) =
      Fintype.card (Sample Q W r) := by
  have hprod :
      #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 z = c₀) =
        #(univ.filter fun f : Q → Fin r => f t = c₀) *
          #(univ.filter fun g : W → Fin r => g z = c₀) := by
    convert card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun f => f t = c₀) (fun g => g z = c₀)
  rw [hprod]
  calc
    r ^ 2 * (#(univ.filter fun f : Q → Fin r => f t = c₀) *
        #(univ.filter fun g : W → Fin r => g z = c₀))
      = (r * #(univ.filter fun f : Q → Fin r => f t = c₀)) *
        (r * #(univ.filter fun g : W → Fin r => g z = c₀)) := by ring
    _ = Fintype.card (Q → Fin r) * Fintype.card (W → Fin r) := by
        rw [mul_card_filter_eval_eq t c₀, mul_card_filter_eval_eq z c₀]
    _ = Fintype.card (Sample Q W r) := (Fintype.card_prod _ _).symm

private lemma pow4_mul_card_sample_pair_le {r : ℕ} (c₀ : Fin r)
    (w : Q → W) (t₁ t₂ : Q) :
    r ^ 4 *
      #(univ.filter fun ω : Sample Q W r =>
        ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀) ≤
      (if t₁ = t₂ then r ^ 2 * Fintype.card (Sample Q W r) else 0) +
      (if w t₂ = w t₁ then r * Fintype.card (Sample Q W r) else 0) +
      Fintype.card (Sample Q W r) := by
  set M := Fintype.card (Sample Q W r)
  have hprod :
      #(univ.filter fun ω : Sample Q W r =>
          ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀) =
        #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
          #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀) := by
    convert card_filter_sample_prod (Q := Q) (W := W) (r := r)
      (fun f => f t₁ = c₀ ∧ f t₂ = c₀)
      (fun g => g (w t₁) = c₀ ∧ g (w t₂) = c₀) using 1
    congr 1; ext ω; simp [and_assoc]
  rw [hprod]
  by_cases ht : t₁ = t₂
  · subst ht
    have hq :
        #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₁ = c₀) =
          #(univ.filter fun f : Q → Fin r => f t₁ = c₀) := by
      congr 1; ext f; simp
    have hw :
        #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₁) = c₀) =
          #(univ.filter fun g : W → Fin r => g (w t₁) = c₀) := by
      congr 1; ext g; simp
    rw [hq, hw]
    have heq :
        r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀) *
            #(univ.filter fun g : W → Fin r => g (w t₁) = c₀)) = r ^ 2 * M := by
      calc
        r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀) *
            #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))
          = r ^ 2 * ((r * #(univ.filter fun f : Q → Fin r => f t₁ = c₀)) *
              (r * #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))) := by ring
        _ = r ^ 2 * (Fintype.card (Q → Fin r) * Fintype.card (W → Fin r)) := by
            rw [mul_card_filter_eval_eq t₁ c₀, mul_card_filter_eval_eq (w t₁) c₀]
        _ = r ^ 2 * M := by rw [← Fintype.card_prod]
    rw [heq]
    simp only [↓reduceIte]
    omega
  · by_cases hw : w t₂ = w t₁
    · have hw' :
          #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀) =
            #(univ.filter fun g : W → Fin r => g (w t₁) = c₀) := by
        congr 1; ext g; simp [hw]
      rw [hw']
      have heq :
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀)) = r * M := by
        calc
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))
            = r * ((r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀)) *
                (r * #(univ.filter fun g : W → Fin r => g (w t₁) = c₀))) := by ring
          _ = r * (Fintype.card (Q → Fin r) * Fintype.card (W → Fin r)) := by
              rw [sq_mul_card_filter_eval_pair_eq ht c₀, mul_card_filter_eval_eq (w t₁) c₀]
          _ = r * M := by rw [← Fintype.card_prod]
      rw [heq]
      simp only [ht, hw, ↓reduceIte, zero_add]
      omega
    · have hwne : w t₁ ≠ w t₂ := Ne.symm hw
      have heq :
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀)) = M := by
        calc
          r ^ 4 * (#(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) *
              #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀))
            = (r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀)) *
              (r ^ 2 * #(univ.filter fun g : W → Fin r => g (w t₁) = c₀ ∧ g (w t₂) = c₀)) := by
                ring
          _ = Fintype.card (Q → Fin r) * Fintype.card (W → Fin r) := by
              rw [sq_mul_card_filter_eval_pair_eq ht c₀,
                sq_mul_card_filter_eval_pair_eq hwne c₀]
          _ = M := (Fintype.card_prod _ _).symm
      rw [heq]
      simp only [ht, hw, ↓reduceIte, zero_add, le_refl]

/-- Single-bit Paley–Zygmund lower bound on the number of samples seeing a kept edge. -/
private lemma single_bit_hit_bound {r : ℕ} (hr : 1 ≤ r) (S : Finset Q) (w : Q → W)
    (hdeg : ∀ z : W, #(S.filter fun t => w t = z) ≤ r) :
    let c₀ : Fin r := ⟨0, hr⟩
    let U : Sample Q W r → ℕ := fun ω => #(S.filter fun t => ω.1 t = c₀ ∧ ω.2 (w t) = c₀)
    #S * Fintype.card (Sample Q W r) ≤
      (2 * r ^ 2 + Fintype.card Q) * #(univ.filter fun ω : Sample Q W r => 0 < U ω) := by
  intro c₀ U
  set M := Fintype.card (Sample Q W r)
  set A := univ.filter fun ω : Sample Q W r => 0 < U ω
  by_cases hS0 : #S = 0
  · simp [hS0]
  have hSpos : 0 < #S := Nat.pos_of_ne_zero hS0
  have hMpos : 0 < M := card_sample_pos (Q := Q) (W := W) hr
  -- First moment: r² * ∑ U = #S * M
  have hfirst : r ^ 2 * ∑ ω : Sample Q W r, U ω = #S * M := by
    have hsum : ∑ ω : Sample Q W r, U ω =
        ∑ t ∈ S, #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 (w t) = c₀) := by
      simp_rw [U, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsum, Finset.mul_sum]
    calc
      ∑ t ∈ S, r ^ 2 * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀ ∧ ω.2 (w t) = c₀)
        = ∑ _t ∈ S, M := Finset.sum_congr rfl fun t _ => sq_mul_card_sample_edge c₀ t (w t)
      _ = #S * M := by simp [Finset.sum_const]
  -- Second moment: r⁴ * ∑ U² ≤ #S * (2r² + |Q|) * M
  have hsecond : r ^ 4 * ∑ ω : Sample Q W r, (U ω) ^ 2 ≤ #S * (2 * r ^ 2 + Fintype.card Q) * M := by
    have hsq_exp : ∀ ω : Sample Q W r,
        (U ω) ^ 2 = ∑ t₁ ∈ S, ∑ t₂ ∈ S,
          if ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀ then 1 else 0 := by
      intro ω
      dsimp only [U]
      rw [sq, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      by_cases h1 : ω.1 t₁ = c₀ <;> by_cases h2 : ω.1 t₂ = c₀ <;>
        by_cases h3 : ω.2 (w t₁) = c₀ <;> by_cases h4 : ω.2 (w t₂) = c₀ <;>
        simp [h1, h2, h3, h4]
    have hswap : ∑ ω : Sample Q W r, (U ω) ^ 2 =
        ∑ t₁ ∈ S, ∑ t₂ ∈ S,
          #(univ.filter fun ω : Sample Q W r =>
            ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀) := by
      simp_rw [hsq_exp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc
      ∑ t₁ ∈ S, ∑ t₂ ∈ S,
          r ^ 4 * #(univ.filter fun ω : Sample Q W r =>
            ω.1 t₁ = c₀ ∧ ω.1 t₂ = c₀ ∧ ω.2 (w t₁) = c₀ ∧ ω.2 (w t₂) = c₀)
        ≤ ∑ t₁ ∈ S, ∑ t₂ ∈ S,
            ((if t₁ = t₂ then r ^ 2 * M else 0) +
             (if w t₂ = w t₁ then r * M else 0) + M) := by
          refine Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => ?_
          exact pow4_mul_card_sample_pair_le c₀ w t₁ t₂
      _ = (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ = t₂ then r ^ 2 * M else 0) +
          (∑ t₁ ∈ S, ∑ t₂ ∈ S, if w t₂ = w t₁ then r * M else 0) +
          (∑ t₁ ∈ S, ∑ t₂ ∈ S, M) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ #S * (r ^ 2 * M) + #S * (r ^ 2 * M) + #S * (Fintype.card Q * M) := by
          have h1 : (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ = t₂ then r ^ 2 * M else 0) = #S * (r ^ 2 * M) := by
            have inner : ∀ t₁ ∈ S, (∑ t₂ ∈ S, if t₁ = t₂ then r ^ 2 * M else 0) = r ^ 2 * M := by
              intro t₁ ht₁
              rw [Finset.sum_ite_eq S t₁]
              simp [ht₁]
            rw [Finset.sum_congr rfl inner]
            simp [Finset.sum_const]
          have h2 : (∑ t₁ ∈ S, ∑ t₂ ∈ S, if w t₂ = w t₁ then r * M else 0) ≤ #S * (r ^ 2 * M) := by
            calc
              ∑ t₁ ∈ S, ∑ t₂ ∈ S, (if w t₂ = w t₁ then r * M else 0)
                = ∑ t₁ ∈ S, #(S.filter fun t₂ => w t₂ = w t₁) * (r * M) := by
                  refine Finset.sum_congr rfl fun t₁ _ => ?_
                  rw [← Finset.sum_filter]
                  simp [Finset.sum_const]
              _ ≤ ∑ _t₁ ∈ S, r * (r * M) := by
                  refine Finset.sum_le_sum fun t₁ _ => ?_
                  exact Nat.mul_le_mul_right _ (hdeg (w t₁))
              _ = #S * (r ^ 2 * M) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; ring
          have h3 : (∑ t₁ ∈ S, ∑ t₂ ∈ S, M) ≤ #S * (Fintype.card Q * M) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_univ S))
          omega
      _ = #S * (2 * r ^ 2 + Fintype.card Q) * M := by ring
  -- Cauchy–Schwarz on the support A = {ω | 0 < U ω}
  have hsum_supp : ∑ ω : Sample Q W r, U ω = ∑ ω ∈ A, U ω := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hω => ?_
    simp only [A, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hω
    exact hω
  have hcs : (∑ ω : Sample Q W r, U ω) ^ 2 ≤ #A * ∑ ω : Sample Q W r, (U ω) ^ 2 := by
    rw [hsum_supp]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) U
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (Nat.mul_le_mul_left #A
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
  -- Combine moments and cancel #S * M > 0
  have hkey : (#S * M) * (#S * M) ≤ ((2 * r ^ 2 + Fintype.card Q) * #A) * (#S * M) := by
    calc
      (#S * M) * (#S * M)
        = (r ^ 2 * ∑ ω : Sample Q W r, U ω) ^ 2 := by rw [hfirst, sq]
      _ = r ^ 4 * (∑ ω : Sample Q W r, U ω) ^ 2 := by ring
      _ ≤ r ^ 4 * (#A * ∑ ω : Sample Q W r, (U ω) ^ 2) := Nat.mul_le_mul_left _ hcs
      _ = #A * (r ^ 4 * ∑ ω : Sample Q W r, (U ω) ^ 2) := by ring
      _ ≤ #A * (#S * (2 * r ^ 2 + Fintype.card Q) * M) := Nat.mul_le_mul_left _ hsecond
      _ = ((2 * r ^ 2 + Fintype.card Q) * #A) * (#S * M) := by ring
  exact Nat.le_of_mul_le_mul_right hkey (Nat.mul_pos hSpos hMpos)

/-- Bound for preselected edges `(t, w i t)` (`t ∈ S i`) where each worker has kept degree `≤ r`. -/
theorem preselected_mul_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasCapacity E a) (S : I → Finset Q) (w : I → Q → W)
    (hE : ∀ i, ∀ t ∈ S i, E i t (w i t))
    (hdeg : ∀ i z, #((S i).filter fun t => w i t = z) ≤ r) :
    r * ∑ i : I, #(S i) ≤
      a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W) := by
  let c₀ : Fin r := ⟨0, hr⟩
  set M := Fintype.card (Sample Q W r)
  have hMpos : 0 < M := card_sample_pos (Q := Q) (W := W) hr
  let U : I → Sample Q W r → ℕ := fun i ω =>
    #((S i).filter fun t => ω.1 t = c₀ ∧ ω.2 (w i t) = c₀)
  let A : I → Finset (Sample Q W r) := fun i =>
    univ.filter fun ω : Sample Q W r => 0 < U i ω
  have hsum_bits :
      (∑ i : I, #(S i)) * M ≤ (2 * r ^ 2 + Fintype.card Q) * ∑ i : I, #(A i) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => single_bit_hit_bound hr (S i) (w i) (hdeg i)
  have hcap_sum :
      r * ∑ i : I, #(A i) ≤ a * (Fintype.card Q + Fintype.card W) * M := by
    have hswap :
        ∑ i : I, #(A i) =
          ∑ ω : Sample Q W r, #(univ.filter fun i : I => 0 < U i ω) := by
      simp_rw [A, Finset.card_filter]
      rw [Finset.sum_comm]
    have hpoint : ∀ ω : Sample Q W r,
        #(univ.filter fun i : I => 0 < U i ω) ≤
          a * (#(univ.filter fun t : Q => ω.1 t = c₀) +
               #(univ.filter fun z : W => ω.2 z = c₀)) := by
      intro ω
      let T : Finset Q := univ.filter fun t : Q => ω.1 t = c₀
      let Z : Finset W := univ.filter fun z : W => ω.2 z = c₀
      have hsub : (univ.filter fun i : I => 0 < U i ω) ⊆ markedIndices E T Z := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        obtain ⟨t, ht⟩ := Finset.card_pos.mp hi
        simp only [mem_filter] at ht
        simp only [markedIndices, mem_filter, mem_univ, true_and]
        exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht.2.1⟩,
          w i t, mem_filter.mpr ⟨mem_univ _, ht.2.2⟩, hE i t ht.1⟩
      exact (Finset.card_le_card hsub).trans (hcap T Z)
    have hQsum :
        r * ∑ ω : Sample Q W r, #(univ.filter fun t : Q => ω.1 t = c₀) =
          Fintype.card Q * M := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        ∑ t : Q, r * ∑ ω : Sample Q W r, (if ω.1 t = c₀ then 1 else 0)
          = ∑ t : Q, r * #(univ.filter fun ω : Sample Q W r => ω.1 t = c₀) := by
            simp_rw [Finset.card_filter]
        _ = ∑ _t : Q, M := Finset.sum_congr rfl fun t _ => mul_card_sample_fst c₀ t
        _ = Fintype.card Q * M := by simp [Finset.sum_const]
    have hWsum :
        r * ∑ ω : Sample Q W r, #(univ.filter fun z : W => ω.2 z = c₀) =
          Fintype.card W * M := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        ∑ z : W, r * ∑ ω : Sample Q W r, (if ω.2 z = c₀ then 1 else 0)
          = ∑ z : W, r * #(univ.filter fun ω : Sample Q W r => ω.2 z = c₀) := by
            simp_rw [Finset.card_filter]
        _ = ∑ _z : W, M := Finset.sum_congr rfl fun z _ => mul_card_sample_snd c₀ z
        _ = Fintype.card W * M := by simp [Finset.sum_const]
    calc
      r * ∑ i : I, #(A i)
        = r * ∑ ω : Sample Q W r, #(univ.filter fun i : I => 0 < U i ω) := by rw [hswap]
      _ ≤ r * ∑ ω : Sample Q W r,
            a * (#(univ.filter fun t : Q => ω.1 t = c₀) +
                 #(univ.filter fun z : W => ω.2 z = c₀)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun ω _ => hpoint ω)
      _ = a * (r * ∑ ω : Sample Q W r, #(univ.filter fun t : Q => ω.1 t = c₀) +
               r * ∑ ω : Sample Q W r, #(univ.filter fun z : W => ω.2 z = c₀)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ = a * (Fintype.card Q * M + Fintype.card W * M) := by rw [hQsum, hWsum]
      _ = a * (Fintype.card Q + Fintype.card W) * M := by ring
  have hmul :
      (r * ∑ i : I, #(S i)) * M ≤
        (a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W)) * M := by
    calc
      (r * ∑ i : I, #(S i)) * M
        = r * ((∑ i : I, #(S i)) * M) := by ring
      _ ≤ r * ((2 * r ^ 2 + Fintype.card Q) * ∑ i : I, #(A i)) :=
          Nat.mul_le_mul_left _ hsum_bits
      _ = (2 * r ^ 2 + Fintype.card Q) * (r * ∑ i : I, #(A i)) := by ring
      _ ≤ (2 * r ^ 2 + Fintype.card Q) * (a * (Fintype.card Q + Fintype.card W) * M) :=
          Nat.mul_le_mul_left _ hcap_sum
      _ = (a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W)) * M := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

/-- Exact `ℕ` infrequent-workers bound for arbitrary finite types `I, Q, W` and `r ≥ 1`. -/
theorem infrequent_pairs_mul_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasCapacity E a) :
    r * #(infrequentPairs E r) ≤
      a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W) := by
  have hcard : #(infrequentPairs E r) = ∑ i : I, #(infrequentQueries E r i) := by
    simp only [infrequentPairs, infrequentQueries, Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [hcard]
  by_cases hW : Nonempty W
  · let w₀ : W := Classical.arbitrary W
    let w : I → Q → W := fun i t =>
      if h : ∃ z : W, E i t z ∧ workerDeg E i z ≤ r then Classical.choose h else w₀
    have hE : ∀ i, ∀ t ∈ infrequentQueries E r i, E i t (w i t) := by
      intro i t ht
      have h : ∃ z : W, E i t z ∧ workerDeg E i z ≤ r := by
        simpa [infrequentQueries] using ht
      simp only [w, dif_pos h]
      exact (Classical.choose_spec h).1
    have hdeg : ∀ i z, #((infrequentQueries E r i).filter fun t => w i t = z) ≤ r := by
      intro i z
      set F := (infrequentQueries E r i).filter fun t => w i t = z
      by_cases hF : F.Nonempty
      · obtain ⟨t₀, ht₀⟩ := hF
        have ht₀_mem : t₀ ∈ infrequentQueries E r i := (mem_filter.mp ht₀).1
        have ht₀_eq : w i t₀ = z := (mem_filter.mp ht₀).2
        have h₀ : ∃ z' : W, E i t₀ z' ∧ workerDeg E i z' ≤ r := by
          simpa [infrequentQueries] using ht₀_mem
        have hzdeg : workerDeg E i z ≤ r := by
          rw [← ht₀_eq]
          simp only [w, dif_pos h₀]
          exact (Classical.choose_spec h₀).2
        have hsub : F ⊆ univ.filter fun t : Q => E i t z := by
          intro t ht
          have ht_mem := (mem_filter.mp ht).1
          have ht_eq := (mem_filter.mp ht).2
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [← ht_eq]
          exact hE i t ht_mem
        exact (Finset.card_le_card hsub).trans hzdeg
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
        exact Nat.zero_le r
    exact preselected_mul_le E hr hcap (infrequentQueries E r) w hE hdeg
  · have hzero : ∀ i : I, #(infrequentQueries E r i) = 0 := by
      intro i
      rw [Finset.card_eq_zero, infrequentQueries, Finset.filter_eq_empty_iff]
      intro t _ ⟨z, _⟩
      exact hW ⟨z⟩
    simp [hzero]

/-- Core deterministic infrequent-workers lemma (`Fintype` form, explicit constant `24`). -/
theorem infrequent_pairs_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hcap : HasCapacity E a) :
    #(infrequentPairs E r) ≤ 24 * a * r ^ 3 := by
  have hbase := infrequent_pairs_mul_le E hr hcap
  have h1 : 2 * r ^ 2 + Fintype.card Q ≤ 4 * r ^ 2 := by omega
  have h2 : Fintype.card Q + Fintype.card W ≤ 6 * r ^ 2 := by omega
  have hmul : r * #(infrequentPairs E r) ≤ r * (24 * a * r ^ 3) := by
    calc
      r * #(infrequentPairs E r)
        ≤ a * (2 * r ^ 2 + Fintype.card Q) * (Fintype.card Q + Fintype.card W) := hbase
      _ ≤ a * (4 * r ^ 2) * (6 * r ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = r * (24 * a * r ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hr

end Core

section FinsetVersion

variable {I Q W : Type*}

/-- Degree of worker `z` in graph `i` restricted to `queries`. -/
def finsetWorkerDeg (queries : Finset Q) (E : I → Q → W → Prop) (i : I) (z : W) : ℕ :=
  #(queries.filter fun t => E i t z)

/-- Bits in `bits` with an edge internal to `(T, Z)`. -/
def finsetMarkedIndices (bits : Finset I) (E : I → Q → W → Prop)
    (T : Finset Q) (Z : Finset W) : Finset I :=
  bits.filter fun i => ∃ t ∈ T, ∃ z ∈ Z, E i t z

/-- Capacity property on arbitrary finite sets `bits`, `queries`, `workers`. -/
def HasFinsetCapacity (bits : Finset I) (queries : Finset Q) (workers : Finset W)
    (E : I → Q → W → Prop) (a : ℕ) : Prop :=
  ∀ T ⊆ queries, ∀ Z ⊆ workers, #(finsetMarkedIndices bits E T Z) ≤ a * (#T + #Z)

/-- Pairs `(i, t) ∈ bits ×ˢ queries` incident to a worker in `workers` of degree `≤ r`. -/
def finsetInfrequentPairs (bits : Finset I) (queries : Finset Q) (workers : Finset W)
    (E : I → Q → W → Prop) (r : ℕ) : Finset (I × Q) :=
  (bits ×ˢ queries).filter fun p =>
    ∃ z ∈ workers, E p.1 p.2 z ∧ finsetWorkerDeg queries E p.1 z ≤ r

/-- Exact `ℕ` infrequent-workers bound on arbitrary `Finset`s. -/
theorem finset_infrequent_pairs_mul_le (bits : Finset I) (queries : Finset Q)
    (workers : Finset W) (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasFinsetCapacity bits queries workers E a) :
    r * #(finsetInfrequentPairs bits queries workers E r) ≤
      a * (2 * r ^ 2 + #queries) * (#queries + #workers) := by
  let E' : ↥bits → ↥queries → ↥workers → Prop := fun i t z => E i.1 t.1 z.1
  have hdeg_eq : ∀ (i : ↥bits) (z : ↥workers),
      workerDeg E' i z = finsetWorkerDeg queries E i.1 z.1 := by
    intro i z
    refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      exact mem_filter.mpr ⟨t.2, ht⟩
    · intro t₁ _ t₂ _ h
      exact Subtype.ext h
    · intro t ht
      obtain ⟨htq, hEt⟩ := mem_filter.mp ht
      exact ⟨⟨t, htq⟩, mem_filter.mpr ⟨mem_univ _, hEt⟩, rfl⟩
  have hcap' : HasCapacity E' a := by
    intro T' Z'
    let T : Finset Q := T'.map (Function.Embedding.subtype _)
    let Z : Finset W := Z'.map (Function.Embedding.subtype _)
    have hTsub : T ⊆ queries := by
      intro t ht
      rcases Finset.mem_map.mp ht with ⟨⟨t', ht'⟩, _, rfl⟩
      exact ht'
    have hZsub : Z ⊆ workers := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨⟨z', hz'⟩, _, rfl⟩
      exact hz'
    have hcard_mark :
        #(markedIndices E' T' Z') = #(finsetMarkedIndices bits E T Z) := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [markedIndices, mem_filter, mem_univ, true_and] at hi
        rcases hi with ⟨t, ht, z, hz, hEtz⟩
        refine mem_filter.mpr ⟨i.2, t.1, ?_, z.1, ?_, hEtz⟩
        · exact Finset.mem_map.mpr ⟨t, ht, rfl⟩
        · exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
      · intro i₁ _ i₂ _ h
        exact Subtype.ext h
      · intro i hi
        obtain ⟨hib, t, ht, z, hz, hEtz⟩ := mem_filter.mp hi
        rcases Finset.mem_map.mp ht with ⟨t', ht', rfl⟩
        rcases Finset.mem_map.mp hz with ⟨z', hz', rfl⟩
        exact ⟨⟨i, hib⟩, mem_filter.mpr ⟨mem_univ _, t', ht', z', hz', hEtz⟩, rfl⟩
    rw [hcard_mark]
    simpa [T, Z] using hcap T hTsub Z hZsub
  have hcard_pairs :
      #(infrequentPairs E' r) = #(finsetInfrequentPairs bits queries workers E r) := by
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [infrequentPairs, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨z, hE', hdz⟩
      rw [hdeg_eq] at hdz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.2, p.2.2⟩, z.1, z.2, hE', hdz⟩
    · intro p₁ _ p₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro p hp
      obtain ⟨hp_mem, z, hzw, hEp, hdz⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp_mem
      refine ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), ?_, rfl⟩
      simp only [infrequentPairs, mem_filter, mem_univ, true_and]
      refine ⟨⟨z, hzw⟩, hEp, ?_⟩
      rw [hdeg_eq]
      exact hdz
  have hmain := infrequent_pairs_mul_le E' hr hcap'
  simpa [hcard_pairs, Fintype.card_coe] using hmain

/-- Core deterministic infrequent-workers lemma (`Finset` form, explicit constant `24`). -/
theorem finset_infrequent_pairs_le (bits : Finset I) (queries : Finset Q)
    (workers : Finset W) (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : #queries ≤ 2 * r ^ 2) (hW : #workers ≤ 4 * r ^ 2)
    (hcap : HasFinsetCapacity bits queries workers E a) :
    #(finsetInfrequentPairs bits queries workers E r) ≤ 24 * a * r ^ 3 := by
  have hbase := finset_infrequent_pairs_mul_le bits queries workers E hr hcap
  have h1 : 2 * r ^ 2 + #queries ≤ 4 * r ^ 2 := by omega
  have h2 : #queries + #workers ≤ 6 * r ^ 2 := by omega
  have hmul : r * #(finsetInfrequentPairs bits queries workers E r) ≤ r * (24 * a * r ^ 3) := by
    calc
      r * #(finsetInfrequentPairs bits queries workers E r)
        ≤ a * (2 * r ^ 2 + #queries) * (#queries + #workers) := hbase
      _ ≤ a * (4 * r ^ 2) * (6 * r ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = r * (24 * a * r ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hr

end FinsetVersion

end MarkPacking

end UnitMarkPacking

-- ===== MarkPopular.lean =====
/-!
# Packing the marks: deterministic popular-workers lemma

Given finite sets of bits `I`, queries `Q` (`|Q| ≤ 2 r²`), and workers `W` with `r ≥ 1`,
and a marking relation `E : I → Q → W → Prop` satisfying `HasCapacity E a`, define for each
worker `z` the set `popular E r z` of bit indices `i` where `z` has degree at least `r`.

1. Sampling a uniform coloring `f : Q → Fin r` and applying exact natural-number first/second
   moments with Cauchy–Schwarz shows that every popular index is hit with probability at least
   `1 / 2`, yielding the exact union bound
   `r * #(Z.biUnion (popular E r)) ≤ 2 * a * (Fintype.card Q + r * #Z)`
   and hence `#(Z.biUnion (popular E r)) ≤ 2 * a * (#Z + 2 * r)` when `|Q| ≤ 2 r²`.
2. Maximizing the integer score `#(Z.biUnion (popular E r)) - 4 * a * #Z` over `Z : Finset W`
   produces a deterministic cover `U = popularCover E a r` with `#U ≤ 8 * a * r` (generated by
   at most `2 * r` workers) such that `#(popular E r z \ U) ≤ 4 * a` for every `z : W`.
-/

noncomputable section UnitMarkPopular

namespace MarkPopular

open Finset MarkPacking
open scoped Classical

section PopularUnion

variable {I Q W : Type*} [Fintype I] [Fintype Q]

/-- Bit indices `i` at which worker `z` has degree at least `r`. -/
def popular (E : I → Q → W → Prop) (r : ℕ) (z : W) : Finset I :=
  univ.filter fun i : I => r ≤ workerDeg E i z

private lemma card_query_coloring_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < Fintype.card (Q → Fin r) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Fintype.card_pos

private lemma sq_mul_card_filter_eval_pair_le {r : ℕ} (c₀ : Fin r) (t₁ t₂ : Q) :
    r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) ≤
      (if t₁ = t₂ then r * Fintype.card (Q → Fin r) else 0) + Fintype.card (Q → Fin r) := by
  set M := Fintype.card (Q → Fin r)
  by_cases ht : t₁ = t₂
  · subst ht
    have heq :
        #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₁ = c₀) =
          #(univ.filter fun f : Q → Fin r => f t₁ = c₀) := by
      congr 1; ext f; simp
    rw [heq]
    have hmul : r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀) = r * M := by
      calc
        r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀)
          = r * (r * #(univ.filter fun f : Q → Fin r => f t₁ = c₀)) := by ring
        _ = r * M := by rw [mul_card_filter_eval_eq t₁ c₀]
    rw [hmul]
    simp only [↓reduceIte]
    omega
  · have hmul : r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) = M :=
      sq_mul_card_filter_eval_pair_eq ht c₀
    rw [hmul]
    simp only [ht, ↓reduceIte, zero_add, le_refl]

/-- Single-bit Paley–Zygmund lower bound: any set `S` of at least `r` queries is hit by at least
half of all uniform colorings `f : Q → Fin r`. -/
private lemma single_bit_query_hit_bound {r : ℕ} (hr : 1 ≤ r) (S : Finset Q) (hS : r ≤ #S) :
    let c₀ : Fin r := ⟨0, hr⟩
    Fintype.card (Q → Fin r) ≤
      2 * #(univ.filter fun f : Q → Fin r => ∃ t ∈ S, f t = c₀) := by
  intro c₀
  set M := Fintype.card (Q → Fin r)
  let N : (Q → Fin r) → ℕ := fun f => #(S.filter fun t => f t = c₀)
  set A := univ.filter fun f : Q → Fin r => ∃ t ∈ S, f t = c₀
  have hSpos : 0 < #S := by omega
  have hMpos : 0 < M := card_query_coloring_pos (Q := Q) hr
  -- First moment: r * ∑ N = #S * M
  have hfirst : r * ∑ f : Q → Fin r, N f = #S * M := by
    have hsum : ∑ f : Q → Fin r, N f =
        ∑ t ∈ S, #(univ.filter fun f : Q → Fin r => f t = c₀) := by
      simp_rw [N, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsum, Finset.mul_sum]
    calc
      ∑ t ∈ S, r * #(univ.filter fun f : Q → Fin r => f t = c₀)
        = ∑ _t ∈ S, M := Finset.sum_congr rfl fun t _ => mul_card_filter_eval_eq t c₀
      _ = #S * M := by simp [Finset.sum_const]
  -- Second moment: r² * ∑ N² ≤ #S * (#S + r) * M
  have hsecond : r ^ 2 * ∑ f : Q → Fin r, (N f) ^ 2 ≤ #S * (#S + r) * M := by
    have hsq_exp : ∀ f : Q → Fin r,
        (N f) ^ 2 = ∑ t₁ ∈ S, ∑ t₂ ∈ S, if f t₁ = c₀ ∧ f t₂ = c₀ then 1 else 0 := by
      intro f
      dsimp only [N]
      rw [sq, Finset.card_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      by_cases h1 : f t₁ = c₀ <;> by_cases h2 : f t₂ = c₀ <;> simp [h1, h2]
    have hswap : ∑ f : Q → Fin r, (N f) ^ 2 =
        ∑ t₁ ∈ S, ∑ t₂ ∈ S, #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀) := by
      simp_rw [hsq_exp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    calc
      ∑ t₁ ∈ S, ∑ t₂ ∈ S, r ^ 2 * #(univ.filter fun f : Q → Fin r => f t₁ = c₀ ∧ f t₂ = c₀)
        ≤ ∑ t₁ ∈ S, ∑ t₂ ∈ S, ((if t₁ = t₂ then r * M else 0) + M) := by
          refine Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ => ?_
          exact sq_mul_card_filter_eval_pair_le c₀ t₁ t₂
      _ = (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ = t₂ then r * M else 0) +
          (∑ t₁ ∈ S, ∑ t₂ ∈ S, M) := by
          simp_rw [Finset.sum_add_distrib]
      _ = #S * (r * M) + #S * (#S * M) := by
          have hdiag : (∑ t₁ ∈ S, ∑ t₂ ∈ S, if t₁ = t₂ then r * M else 0) = #S * (r * M) := by
            have inner : ∀ t₁ ∈ S, (∑ t₂ ∈ S, if t₁ = t₂ then r * M else 0) = r * M := by
              intro t₁ ht₁
              rw [Finset.sum_ite_eq S t₁]
              simp [ht₁]
            rw [Finset.sum_congr rfl inner]
            simp [Finset.sum_const]
          rw [hdiag]
          simp [Finset.sum_const]
      _ = #S * (#S + r) * M := by ring
  -- Cauchy–Schwarz on the hit event A
  have hsum_supp : ∑ f : Q → Fin r, N f = ∑ f ∈ A, N f := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [A, mem_filter, mem_univ, true_and, not_exists, not_and] at hf
    dsimp only [N]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hf
  have hcs : (∑ f : Q → Fin r, N f) ^ 2 ≤ #A * ∑ f : Q → Fin r, (N f) ^ 2 := by
    rw [hsum_supp]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) N
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (Nat.mul_le_mul_left #A
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
  -- Combine moments using #S + r ≤ 2 * #S and cancel #S * #S * M > 0
  have hkey : M * (#S * #S * M) ≤ (2 * #A) * (#S * #S * M) := by
    calc
      M * (#S * #S * M)
        = (#S * M) ^ 2 := by ring
      _ = (r * ∑ f : Q → Fin r, N f) ^ 2 := by rw [hfirst]
      _ = r ^ 2 * (∑ f : Q → Fin r, N f) ^ 2 := by ring
      _ ≤ r ^ 2 * (#A * ∑ f : Q → Fin r, (N f) ^ 2) := Nat.mul_le_mul_left _ hcs
      _ = #A * (r ^ 2 * ∑ f : Q → Fin r, (N f) ^ 2) := by ring
      _ ≤ #A * (#S * (#S + r) * M) := Nat.mul_le_mul_left _ hsecond
      _ ≤ #A * (#S * (2 * #S) * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ = (2 * #A) * (#S * #S * M) := by ring
  exact Nat.le_of_mul_le_mul_right hkey (Nat.mul_pos (Nat.mul_pos hSpos hSpos) hMpos)

/-- Exact `ℕ` union bound for popular indices of any worker subset `Z`. -/
theorem popular_biUnion_card_mul_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasCapacity E a) (Z : Finset W) :
    r * #(Z.biUnion (popular E r)) ≤ 2 * a * (Fintype.card Q + r * #Z) := by
  let c₀ : Fin r := ⟨0, hr⟩
  set M := Fintype.card (Q → Fin r)
  have hMpos : 0 < M := card_query_coloring_pos (Q := Q) hr
  set B := Z.biUnion (popular E r)
  let T : (Q → Fin r) → Finset Q := fun f => univ.filter fun t : Q => f t = c₀
  let A : I → Finset (Q → Fin r) := fun i =>
    univ.filter fun f : Q → Fin r => i ∈ markedIndices E (T f) Z
  have hhit : ∀ i ∈ B, M ≤ 2 * #(A i) := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨z, hzZ, hiz⟩
    have hdeg : r ≤ workerDeg E i z := (mem_filter.mp hiz).2
    let S : Finset Q := univ.filter fun t : Q => E i t z
    have hbound := single_bit_query_hit_bound (Q := Q) hr S hdeg
    have hsub : (univ.filter fun f : Q → Fin r => ∃ t ∈ S, f t = c₀) ⊆ A i := by
      intro f hf
      rcases (mem_filter.mp hf).2 with ⟨t, htS, hft⟩
      have hEtz : E i t z := (mem_filter.mp htS).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      refine mem_filter.mpr ⟨mem_univ _, t, mem_filter.mpr ⟨mem_univ _, hft⟩, z, hzZ, hEtz⟩
    exact hbound.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have hsum_bits : #B * M ≤ 2 * ∑ i ∈ B, #(A i) := by
    calc
      #B * M = ∑ _i ∈ B, M := by simp [Finset.sum_const]
      _ ≤ ∑ i ∈ B, 2 * #(A i) := Finset.sum_le_sum hhit
      _ = 2 * ∑ i ∈ B, #(A i) := (Finset.mul_sum _ _ _).symm
  have hQsum : r * ∑ f : Q → Fin r, #(T f) = Fintype.card Q * M := by
    simp_rw [T, Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      ∑ t : Q, r * ∑ f : Q → Fin r, (if f t = c₀ then 1 else 0)
        = ∑ t : Q, r * #(univ.filter fun f : Q → Fin r => f t = c₀) := by
          simp_rw [Finset.card_filter]
      _ = ∑ _t : Q, M := Finset.sum_congr rfl fun t _ => mul_card_filter_eval_eq t c₀
      _ = Fintype.card Q * M := by simp [Finset.sum_const]
  have hcap_sum : r * ∑ i ∈ B, #(A i) ≤ a * (Fintype.card Q + r * #Z) * M := by
    have hswap :
        ∑ i ∈ B, #(A i) =
          ∑ f : Q → Fin r, #(B.filter fun i : I => i ∈ markedIndices E (T f) Z) := by
      simp_rw [A, Finset.card_filter]
      rw [Finset.sum_comm]
    have hpoint : ∀ f : Q → Fin r,
        #(B.filter fun i : I => i ∈ markedIndices E (T f) Z) ≤ a * (#(T f) + #Z) := by
      intro f
      have hsub : (B.filter fun i : I => i ∈ markedIndices E (T f) Z) ⊆ markedIndices E (T f) Z := by
        intro i hi
        exact (mem_filter.mp hi).2
      exact (Finset.card_le_card hsub).trans (hcap (T f) Z)
    calc
      r * ∑ i ∈ B, #(A i)
        = r * ∑ f : Q → Fin r, #(B.filter fun i : I => i ∈ markedIndices E (T f) Z) := by
          rw [hswap]
      _ ≤ r * ∑ f : Q → Fin r, a * (#(T f) + #Z) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun f _ => hpoint f)
      _ = a * (r * ∑ f : Q → Fin r, #(T f) + r * ∑ _f : Q → Fin r, #Z) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ = a * (Fintype.card Q * M + r * (M * #Z)) := by
          rw [hQsum]; simp [Finset.sum_const, M]
      _ = a * (Fintype.card Q + r * #Z) * M := by ring
  have hmul : (r * #B) * M ≤ (2 * a * (Fintype.card Q + r * #Z)) * M := by
    calc
      (r * #B) * M = r * (#B * M) := by ring
      _ ≤ r * (2 * ∑ i ∈ B, #(A i)) := Nat.mul_le_mul_left _ hsum_bits
      _ = 2 * (r * ∑ i ∈ B, #(A i)) := by ring
      _ ≤ 2 * (a * (Fintype.card Q + r * #Z) * M) := Nat.mul_le_mul_left _ hcap_sum
      _ = (2 * a * (Fintype.card Q + r * #Z)) * M := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

/-- Union bound on popular indices under `|Q| ≤ 2 r²`:
`#(Z.biUnion (popular E r)) ≤ 2 * a * (#Z + 2 * r)`. -/
theorem popular_biUnion_card_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hcap : HasCapacity E a) (Z : Finset W) :
    #(Z.biUnion (popular E r)) ≤ 2 * a * (#Z + 2 * r) := by
  have hbase := popular_biUnion_card_mul_le E hr hcap Z
  have hmul : r * #(Z.biUnion (popular E r)) ≤ r * (2 * a * (#Z + 2 * r)) := by
    calc
      r * #(Z.biUnion (popular E r))
        ≤ 2 * a * (Fintype.card Q + r * #Z) := hbase
      _ ≤ 2 * a * (2 * r ^ 2 + r * #Z) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hQ _)
      _ = r * (2 * a * (#Z + 2 * r)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hr

end PopularUnion

section PopularCover

variable {I Q W : Type*} [Fintype I] [Fintype Q] [Fintype W]

/-- Integer score maximized over worker subsets `Z` to extract the popular cover. -/
def popularScore (E : I → Q → W → Prop) (a r : ℕ) (Z : Finset W) : ℤ :=
  (#(Z.biUnion (popular E r)) : ℤ) - (4 * a : ℤ) * (#Z : ℤ)

private lemma exists_max_popularScore (E : I → Q → W → Prop) (a r : ℕ) :
    ∃ Z ∈ (univ : Finset W).powerset,
      ∀ Z' ∈ (univ : Finset W).powerset, popularScore E a r Z' ≤ popularScore E a r Z :=
  Finset.exists_max_image (univ : Finset W).powerset (popularScore E a r)
    ⟨∅, Finset.empty_mem_powerset _⟩

/-- Deterministic maximizer `Z : Finset W` of `popularScore E a r` (empty when `a = 0`). -/
def popularWorkers (E : I → Q → W → Prop) (a r : ℕ) : Finset W :=
  if a = 0 then ∅ else Classical.choose (exists_max_popularScore E a r)

/-- Deterministic popular cover `U = (popularWorkers E a r).biUnion (popular E r)`. -/
def popularCover (E : I → Q → W → Prop) (a r : ℕ) : Finset I :=
  (popularWorkers E a r).biUnion (popular E r)

private lemma popularScore_le_popularWorkers (E : I → Q → W → Prop) {a r : ℕ} (ha : a ≠ 0)
    (Z' : Finset W) :
    popularScore E a r Z' ≤ popularScore E a r (popularWorkers E a r) := by
  have hspec := Classical.choose_spec (exists_max_popularScore E a r)
  simp only [popularWorkers, ha, ↓reduceIte]
  exact hspec.2 Z' (Finset.mem_powerset.mpr (Finset.subset_univ _))

private lemma four_mul_card_popularWorkers_le_cover (E : I → Q → W → Prop) (a r : ℕ) :
    4 * a * #(popularWorkers E a r) ≤ #(popularCover E a r) := by
  by_cases ha : a = 0
  · simp [ha]
  · have h0 := popularScore_le_popularWorkers E (r := r) ha ∅
    have hscore0 : popularScore E a r ∅ = 0 := by simp [popularScore]
    rw [hscore0] at h0
    dsimp only [popularScore, popularCover] at h0
    have hle : (4 * a : ℤ) * (#(popularWorkers E a r) : ℤ) ≤
        (#((popularWorkers E a r).biUnion (popular E r)) : ℤ) := by
      omega
    exact_mod_cast hle

/-- At most `2 * r` workers are chosen in `popularWorkers E a r`. -/
theorem card_popularWorkers_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hcap : HasCapacity E a) :
    #(popularWorkers E a r) ≤ 2 * r := by
  by_cases ha : a = 0
  · simp [popularWorkers, ha]
  · have hlow := four_mul_card_popularWorkers_le_cover E a r
    have hhigh : #(popularCover E a r) ≤ 2 * a * #(popularWorkers E a r) + 4 * a * r := by
      calc
        #(popularCover E a r)
          ≤ 2 * a * (#(popularWorkers E a r) + 2 * r) :=
            popular_biUnion_card_le E hr hQ hcap (popularWorkers E a r)
        _ = 2 * a * #(popularWorkers E a r) + 4 * a * r := by ring
    have h4 : 4 * a * #(popularWorkers E a r) = 2 * (2 * a * #(popularWorkers E a r)) := by ring
    have h2 : 2 * a * #(popularWorkers E a r) ≤ 2 * a * (2 * r) := by
      have htmp : 2 * a * #(popularWorkers E a r) ≤ 4 * a * r := by omega
      calc
        2 * a * #(popularWorkers E a r) ≤ 4 * a * r := htmp
        _ = 2 * a * (2 * r) := by ring
    have hpos : 0 < 2 * a := by omega
    exact Nat.le_of_mul_le_mul_left h2 hpos

/-- Size bound on the deterministic popular cover: `#(popularCover E a r) ≤ 8 * a * r`. -/
theorem card_popularCover_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hcap : HasCapacity E a) :
    #(popularCover E a r) ≤ 8 * a * r := by
  have hlow := four_mul_card_popularWorkers_le_cover E a r
  have hhigh : #(popularCover E a r) ≤ 2 * a * #(popularWorkers E a r) + 4 * a * r := by
    calc
      #(popularCover E a r)
        ≤ 2 * a * (#(popularWorkers E a r) + 2 * r) :=
          popular_biUnion_card_le E hr hQ hcap (popularWorkers E a r)
      _ = 2 * a * #(popularWorkers E a r) + 4 * a * r := by ring
  have h4 : 4 * a * #(popularWorkers E a r) = 2 * (2 * a * #(popularWorkers E a r)) := by ring
  have h8 : 8 * a * r = 2 * (4 * a * r) := by ring
  omega

/-- Residual bound outside `popularCover E a r`: every worker has at most `4 * a` uncovered
popular indices. -/
theorem card_popular_sdiff_popularCover_le (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hcap : HasCapacity E a) (z : W) :
    #(popular E r z \ popularCover E a r) ≤ 4 * a := by
  by_cases ha : a = 0
  · subst ha
    have hsingle := popular_biUnion_card_le E hr hQ hcap {z}
    rw [Finset.singleton_biUnion] at hsingle
    simp only [mul_zero, zero_mul, Nat.le_zero] at hsingle
    have hsub : popular E r z \ popularCover E 0 r ⊆ popular E r z := Finset.sdiff_subset
    have hle : #(popular E r z \ popularCover E 0 r) ≤ 0 :=
      (Finset.card_le_card hsub).trans (le_of_eq hsingle)
    omega
  · set Z := popularWorkers E a r
    set U := popularCover E a r
    by_cases hz : z ∈ Z
    · have hsub : popular E r z ⊆ U := Finset.subset_biUnion_of_mem (popular E r) hz
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]
      exact Nat.zero_le _
    · have hmax := popularScore_le_popularWorkers E (r := r) ha (insert z Z)
      have hcardZ : #(insert z Z) = #Z + 1 := Finset.card_insert_of_notMem hz
      have hcardU : #((insert z Z).biUnion (popular E r)) = #(popular E r z \ U) + #U := by
        rw [Finset.biUnion_insert]
        change #(popular E r z ∪ U) = #(popular E r z \ U) + #U
        rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
      dsimp only [popularScore] at hmax
      rw [hcardZ, hcardU] at hmax
      change ((#(popular E r z \ U) + #U : ℕ) : ℤ) - (4 * a : ℤ) * ((#Z + 1 : ℕ) : ℤ) ≤
        (#U : ℤ) - (4 * a : ℤ) * (#Z : ℤ) at hmax
      have hstep : (4 * a : ℤ) * ((#Z + 1 : ℕ) : ℤ) = (4 * a : ℤ) * (#Z : ℤ) + (4 * a : ℤ) := by
        push_cast; ring
      have hadd : ((#(popular E r z \ U) + #U : ℕ) : ℤ) =
          (#(popular E r z \ U) : ℤ) + (#U : ℤ) := by
        push_cast; ring
      rw [hstep, hadd] at hmax
      have hint : (#(popular E r z \ U) : ℤ) ≤ (4 * a : ℤ) := by omega
      exact_mod_cast hint

/-- Core deterministic popular-workers lemma (`Fintype` form, constants `8` and `4`). -/
theorem exists_popular_cover (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hcap : HasCapacity E a) :
    ∃ U : Finset I, #U ≤ 8 * a * r ∧ ∀ z : W, #(popular E r z \ U) ≤ 4 * a :=
  ⟨popularCover E a r, card_popularCover_le E hr hQ hcap,
    card_popular_sdiff_popularCover_le E hr hQ hcap⟩

end PopularCover

section FinsetVersion

variable {I Q W : Type*}

/-- Bit indices in `bits` at which worker `z` has degree at least `r` inside `queries`. -/
def finsetPopular (bits : Finset I) (queries : Finset Q) (E : I → Q → W → Prop)
    (r : ℕ) (z : W) : Finset I :=
  bits.filter fun i => r ≤ finsetWorkerDeg queries E i z

private lemma finset_hasCapacity_coe (bits : Finset I) (queries : Finset Q) (workers : Finset W)
    (E : I → Q → W → Prop) {a : ℕ}
    (hcap : HasFinsetCapacity bits queries workers E a) :
    HasCapacity (fun (i : ↥bits) (t : ↥queries) (z : ↥workers) => E i.1 t.1 z.1) a := by
  let E' : ↥bits → ↥queries → ↥workers → Prop := fun i t z => E i.1 t.1 z.1
  intro T' Z'
  let T : Finset Q := T'.map (Function.Embedding.subtype _)
  let Z : Finset W := Z'.map (Function.Embedding.subtype _)
  have hTsub : T ⊆ queries := by
    intro t ht
    rcases Finset.mem_map.mp ht with ⟨⟨t', ht'⟩, _, rfl⟩
    exact ht'
  have hZsub : Z ⊆ workers := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨⟨z', hz'⟩, _, rfl⟩
    exact hz'
  have hcard_mark :
      #(markedIndices E' T' Z') = #(finsetMarkedIndices bits E T Z) := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [markedIndices, mem_filter, mem_univ, true_and] at hi
      rcases hi with ⟨t, ht, z, hz, hEtz⟩
      refine mem_filter.mpr ⟨i.2, t.1, ?_, z.1, ?_, hEtz⟩
      · exact Finset.mem_map.mpr ⟨t, ht, rfl⟩
      · exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
    · intro i₁ _ i₂ _ h
      exact Subtype.ext h
    · intro i hi
      obtain ⟨hib, t, ht, z, hz, hEtz⟩ := mem_filter.mp hi
      rcases Finset.mem_map.mp ht with ⟨t', ht', rfl⟩
      rcases Finset.mem_map.mp hz with ⟨z', hz', rfl⟩
      exact ⟨⟨i, hib⟩, mem_filter.mpr ⟨mem_univ _, t', ht', z', hz', hEtz⟩, rfl⟩
  rw [hcard_mark]
  simpa [T, Z] using hcap T hTsub Z hZsub

private lemma finset_workerDeg_coe (bits : Finset I) (queries : Finset Q) (workers : Finset W)
    (E : I → Q → W → Prop) (i : ↥bits) (z : ↥workers) :
    workerDeg (fun (i : ↥bits) (t : ↥queries) (z : ↥workers) => E i.1 t.1 z.1) i z =
      finsetWorkerDeg queries E i.1 z.1 := by
  refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    exact mem_filter.mpr ⟨t.2, ht⟩
  · intro t₁ _ t₂ _ h
    exact Subtype.ext h
  · intro t ht
    obtain ⟨htq, hEt⟩ := mem_filter.mp ht
    exact ⟨⟨t, htq⟩, mem_filter.mpr ⟨mem_univ _, hEt⟩, rfl⟩

/-- Exact `ℕ` union bound for popular indices on arbitrary `Finset`s. -/
theorem finset_popular_biUnion_card_mul_le (bits : Finset I) (queries : Finset Q)
    (workers : Finset W) (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hcap : HasFinsetCapacity bits queries workers E a)
    {Z : Finset W} (hZ : Z ⊆ workers) :
    r * #(Z.biUnion (finsetPopular bits queries E r)) ≤ 2 * a * (#queries + r * #Z) := by
  let E' : ↥bits → ↥queries → ↥workers → Prop := fun i t z => E i.1 t.1 z.1
  have hcap' := finset_hasCapacity_coe bits queries workers E hcap
  let Z' : Finset ↥workers := univ.filter fun z : ↥workers => z.1 ∈ Z
  have hcardZ : #Z' = #Z := by
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      exact (mem_filter.mp hz).2
    · intro z₁ _ z₂ _ h
      exact Subtype.ext h
    · intro z hz
      exact ⟨⟨z, hZ hz⟩, mem_filter.mpr ⟨mem_univ _, hz⟩, rfl⟩
  have hcardU : #(Z'.biUnion (popular E' r)) = #(Z.biUnion (finsetPopular bits queries E r)) := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨z, hz, hiz⟩
      have hzZ : z.1 ∈ Z := (mem_filter.mp hz).2
      have hdeg : r ≤ workerDeg E' i z := (mem_filter.mp hiz).2
      rw [finset_workerDeg_coe] at hdeg
      exact Finset.mem_biUnion.mpr ⟨z.1, hzZ, mem_filter.mpr ⟨i.2, hdeg⟩⟩
    · intro i₁ _ i₂ _ h
      exact Subtype.ext h
    · intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨z, hzZ, hiz⟩
      obtain ⟨hib, hdeg⟩ := mem_filter.mp hiz
      refine ⟨⟨i, hib⟩, Finset.mem_biUnion.mpr ⟨⟨z, hZ hzZ⟩,
        mem_filter.mpr ⟨mem_univ _, hzZ⟩, ?_⟩, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [finset_workerDeg_coe]
      exact hdeg
  have hmain := popular_biUnion_card_mul_le E' hr hcap' Z'
  rw [Fintype.card_coe, hcardZ] at hmain
  rw [← hcardU]
  convert hmain using 2
  congr 1
  ext x
  simp

/-- Union bound on popular indices on arbitrary `Finset`s under `#queries ≤ 2 * r ^ 2`. -/
theorem finset_popular_biUnion_card_le (bits : Finset I) (queries : Finset Q)
    (workers : Finset W) (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : #queries ≤ 2 * r ^ 2)
    (hcap : HasFinsetCapacity bits queries workers E a)
    {Z : Finset W} (hZ : Z ⊆ workers) :
    #(Z.biUnion (finsetPopular bits queries E r)) ≤ 2 * a * (#Z + 2 * r) := by
  have hbase := finset_popular_biUnion_card_mul_le bits queries workers E hr hcap hZ
  have hmul : r * #(Z.biUnion (finsetPopular bits queries E r)) ≤ r * (2 * a * (#Z + 2 * r)) := by
    calc
      r * #(Z.biUnion (finsetPopular bits queries E r))
        ≤ 2 * a * (#queries + r * #Z) := hbase
      _ ≤ 2 * a * (2 * r ^ 2 + r * #Z) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hQ _)
      _ = r * (2 * a * (#Z + 2 * r)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hr

/-- Core deterministic popular-workers lemma (`Finset` form, constants `8` and `4`). -/
theorem finset_exists_popular_cover (bits : Finset I) (queries : Finset Q)
    (workers : Finset W) (E : I → Q → W → Prop) {a r : ℕ} (hr : 1 ≤ r)
    (hQ : #queries ≤ 2 * r ^ 2)
    (hcap : HasFinsetCapacity bits queries workers E a) :
    ∃ U ⊆ bits, #U ≤ 8 * a * r ∧
      ∀ z ∈ workers, #(finsetPopular bits queries E r z \ U) ≤ 4 * a := by
  let E' : ↥bits → ↥queries → ↥workers → Prop := fun i t z => E i.1 t.1 z.1
  have hcap' := finset_hasCapacity_coe bits queries workers E hcap
  have hQ' : Fintype.card ↥queries ≤ 2 * r ^ 2 := by simpa [Fintype.card_coe] using hQ
  obtain ⟨U', hU'card, hU'res⟩ := exists_popular_cover E' hr hQ' hcap'
  let U : Finset I := U'.map (Function.Embedding.subtype _)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨⟨i', hi'⟩, _, rfl⟩
    exact hi'
  · simpa [U] using hU'card
  · intro z hz
    have hcard_eq :
        #(finsetPopular bits queries E r z \ U) = #(popular E' r ⟨z, hz⟩ \ U') := by
      refine Finset.card_bij (fun i hi => ⟨i, (mem_filter.mp (mem_sdiff.mp hi).1).1⟩) ?_ ?_ ?_
      · intro i hi
        obtain ⟨hipop, hiU⟩ := mem_sdiff.mp hi
        obtain ⟨hib, hdeg⟩ := mem_filter.mp hipop
        refine mem_sdiff.mpr ⟨?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [finset_workerDeg_coe]
          exact hdeg
        · intro hiU'
          exact hiU (Finset.mem_map.mpr ⟨⟨i, hib⟩, hiU', rfl⟩)
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · intro i' hi'
        obtain ⟨hipop', hiU'⟩ := mem_sdiff.mp hi'
        have hdeg : r ≤ workerDeg E' i' ⟨z, hz⟩ := (mem_filter.mp hipop').2
        rw [finset_workerDeg_coe] at hdeg
        refine ⟨i'.1, mem_sdiff.mpr ⟨mem_filter.mpr ⟨i'.2, hdeg⟩, ?_⟩, Subtype.ext rfl⟩
        intro hiU
        rcases Finset.mem_map.mp hiU with ⟨j, hjU', hjeq⟩
        have : j = i' := Subtype.ext hjeq
        exact hiU' (this ▸ hjU')
    rw [hcard_eq]
    convert hU'res ⟨z, hz⟩ using 2
    ext x
    simp

end FinsetVersion

end MarkPopular

end UnitMarkPopular

-- ===== MarkPairs.lean =====
/-!
# When a query and a worker both mark the required indices

The first theorem applies separately to each party's own realization.
The second and third apply when the same two realized marking relations
are used across the whole set of queries. Changing the input distribution
with the query requires the separate probability argument in paired_cells.md.
-/

noncomputable section UnitMarkPairs
namespace MarkPairs
open Finset MarkPacking MarkPopular
open scoped Classical

variable {I J Q W : Type*} [Fintype I] [Fintype J] [Fintype Q] [Fintype W]
  {a r : ℕ}

/-- Apart from a small set of bit-query pairs, each worker needs only a short list. -/
theorem decompose (E : I → Q → W → Prop) (hr : 1 ≤ r)
    (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hc : HasCapacity E a) :
    ∃ (bad : Finset (I × Q)) (res : W → Finset I), #bad ≤ 40 * a * r ^ 3 ∧
      (∀ z, #(res z) ≤ 4 * a) ∧
      ∀ i t z, E i t z → (i,t) ∈ bad ∨ i ∈ res z := by
  obtain ⟨U,hU,hz⟩ := exists_popular_cover E hr hQ hc
  refine ⟨infrequentPairs E r ∪ (U ×ˢ univ), fun z => popular E r z \ U, ?_, hz, ?_⟩
  · apply (card_union_le _ _).trans
    rw [card_product, card_univ]
    exact (Nat.add_le_add (infrequent_pairs_le E hr hQ hW hc) (Nat.mul_le_mul hU hQ)).trans
      (by exact le_of_eq (by ring))
  · intro i t z hit
    by_cases hi : i ∈ U
    · exact Or.inl (mem_union_right _ (mem_product.mpr ⟨hi,mem_univ _⟩))
    by_cases hl : workerDeg E i z ≤ r
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z,hit,hl⟩))
    exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (Nat.le_of_not_ge hl)⟩,hi⟩)

def paired (q : I → J → Q) (E : I → Q → W → Prop) (F : J → Q → W → Prop) :
    Finset (I × J) :=
  univ.filter fun x => ∃ z, E x.1 (q x.1 x.2) z ∧ F x.2 (q x.1 x.2) z

/-- No decoding or linearity restrictions on the markings beyond the two capacities. -/
theorem paired_bound (q : I → J → Q)
    (hl : ∀ j, Function.Injective fun i => q i j)
    (hright : ∀ i, Function.Injective (q i))
    (E : I → Q → W → Prop) (F : J → Q → W → Prop)
    (hr : 1 ≤ r) (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hE : HasCapacity E a) (hF : HasCapacity F a) :
    #(paired q E F) ≤ 80 * a * r ^ 3 + 64 * a ^ 2 * r ^ 2 := by
  obtain ⟨X,A,cX,cA,AX⟩ := decompose E hr hQ hW hE
  obtain ⟨Y,B,cY,cB,BY⟩ := decompose F hr hQ hW hF
  let L := univ.filter fun x : I × J => (x.1,q x.1 x.2) ∈ X
  let R := univ.filter fun x : I × J => (x.2,q x.1 x.2) ∈ Y
  let Z := univ.biUnion fun z => (A z) ×ˢ (B z)
  have cL : #L ≤ #X := by
    refine card_le_card_of_injOn (fun x => (x.1,q x.1 x.2))
      (fun _ hx => (mem_filter.mp hx).2) ?_
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    obtain ⟨rfl,hjl⟩ := Prod.mk.inj h
    exact Prod.ext rfl (hright i hjl)
  have cR : #R ≤ #Y := by
    refine card_le_card_of_injOn (fun x => (x.2,q x.1 x.2))
      (fun _ hx => (mem_filter.mp hx).2) ?_
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    obtain ⟨rfl,hik⟩ := Prod.mk.inj h
    exact Prod.ext (hl j hik) rfl
  have cZ : #Z ≤ 64 * a ^ 2 * r ^ 2 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z : W, ((4*a) * (4*a)) := by
        apply sum_le_sum
        intro z _
        rw [card_product]
        exact Nat.mul_le_mul (cA z) (cB z)
      _ = Fintype.card W * ((4*a) * (4*a)) := by simp
      _ ≤ 4*r^2 * ((4*a) * (4*a)) := Nat.mul_le_mul_right _ hW
      _ = _ := by ring
  have hs : paired q E F ⊆ (L ∪ R) ∪ Z := by
    intro x hx
    obtain ⟨z,he,hf⟩ := (mem_filter.mp hx).2
    rcases AX _ _ _ he with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    rcases BY _ _ _ hf with g | g
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_product.mpr ⟨h,g⟩⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ cZ
  exact (card_union_le _ _).trans ((Nat.add_le_add (cL.trans cX) (cR.trans cY)).trans
    (le_of_eq (by ring)))

theorem capacity_needed (q : I → J → Q)
    (hl : ∀ j, Function.Injective fun i => q i j)
    (hright : ∀ i, Function.Injective (q i))
    (E : I → Q → W → Prop) (F : J → Q → W → Prop)
    (hr : 1 ≤ r) (hQ : Fintype.card Q ≤ 2 * r ^ 2) (hW : Fintype.card W ≤ 4 * r ^ 2)
    (hE : HasCapacity E a) (hF : HasCapacity F a)
    (h : r ^ 4 ≤ #(paired q E F)) : r ≤ 144 * a := by
  by_cases ha : a ≤ r
  · have ht := h.trans (paired_bound q hl hright E F hr hQ hW hE hF)
    have hu := Nat.mul_le_mul_left (64*a*r^2) ha
    apply Nat.le_of_mul_le_mul_left (c := r^3) _ (Nat.pow_pos (show r > 0 from hr))
    calc
      _ = r ^ 4 := by ring
      _ ≤ _ := ht
      _ = 80*a*r^3 + (64*a*r^2)*a := by ring
      _ ≤ 80*a*r^3 + (64*a*r^2)*r := Nat.add_le_add_left hu _
      _ = _ := by ring
  · omega

end MarkPairs

end UnitMarkPairs

-- ===== CheckerEnergy.lean =====
/-!
Finite algebraic and combinatorial core of `sprint/checkerboard.md` (2)–(3):

1. **Cancellation charging** (`cancellation_charging_sharp`, `cancellation_charging`):
   From partition cancellation `∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0`, nonnegative masses
   (zero allowed), bounded parities `|u ℓ|, |v ℓ| ≤ 1`, and `passing → bias ≥ 1/2`
   at positive mass `a ℓ * b ℓ > 0`, we prove the sharp bound `S ≤ 10 * ∑ W` (tight on
   two leaves) and hence the paper's bound `S ≤ 25 * ∑ W`.

2. **Factorial deletion** (`factorial_deletion_orders`, `factorial_deletion`,
   `factorial_deletion_proper`):
   Via strong induction on `J.card`, explicitly counting the `Finset` of deletion
   orders `deletionOrders (J \ T)` (with cardinality `(J \ T).card!`), we prove
   `b J ≤ ∑ T ⊆ J, 2^(|J| - |T|) * (|J| - |T|)! * b T * 1_{passes b T}`.

3. **Passing ⇒ bias ≥ 1/2** (`evenOneZero_prob_le_quarter`, `passing_implies_bias`):
   For a nonnegative Boolean-cube weight `g : Finset α → ℝ`, passing the deletion test
   at positive mass forces the conditional probability of even one zero in `T` to be
   at most `1/4`, hence the conditional parity mean on `T` is at least `1/2`.
-/

noncomputable section UnitCheckerEnergy
open Finset
open scoped Classical

namespace CheckerEnergy

/-! ### Part 1: Cancellation charging (equation (2)) -/

/-- Leaf energy `a b (u^2 + v^2)`. -/
def leafEnergy {ι : Type*} (a b u v : ι → ℝ) (ℓ : ι) : ℝ :=
  a ℓ * b ℓ * (u ℓ ^ 2 + v ℓ ^ 2)

/-- Charged leaf energy `a b (u^2 1_{¬pB} + v^2 1_{¬pA})`. -/
def leafCharge {ι : Type*} (a b u v : ι → ℝ) (pA pB : ι → Prop) (ℓ : ι) : ℝ :=
  a ℓ * b ℓ * ((if pB ℓ then 0 else u ℓ ^ 2) + (if pA ℓ then 0 else v ℓ ^ 2))

lemma leafCharge_nonneg {ι : Type*} (a b u v : ι → ℝ) (pA pB : ι → Prop) {ℓ : ι}
    (ha : 0 ≤ a ℓ) (hb : 0 ≤ b ℓ) :
    0 ≤ leafCharge a b u v pA pB ℓ := by
  unfold leafCharge
  apply mul_nonneg (mul_nonneg ha hb)
  apply add_nonneg <;> split_ifs <;> positivity

/-- Pointwise cancellation-charging inequality at a single leaf, allowing zero mass. -/
lemma leaf_charging_pointwise {a b u v : ℝ} {pA pB : Prop}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hpassA : pA → 0 < a * b → (1 / 2 : ℝ) ≤ u)
    (hpassB : pB → 0 < a * b → (1 / 2 : ℝ) ≤ v) :
    a * b * (u ^ 2 + v ^ 2) ≤
      10 * (a * b * ((if pB then 0 else u ^ 2) + (if pA then 0 else v ^ 2))) +
        (5 / 2) * (a * b * u * v) := by
  have hm : 0 ≤ a * b := mul_nonneg ha hb
  rcases eq_or_lt_of_le hm with h0 | hpos
  · rw [← h0]; simp
  · have hu1 : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu
    have hv1 : -1 ≤ v ∧ v ≤ 1 := abs_le.mp hv
    have hcore : u ^ 2 + v ^ 2 ≤
        10 * ((if pB then 0 else u ^ 2) + (if pA then 0 else v ^ 2)) + (5 / 2) * (u * v) := by
      by_cases hpA : pA <;> by_cases hpB : pB
      · have hA : (1 / 2 : ℝ) ≤ u := hpassA hpA hpos
        have hB : (1 / 2 : ℝ) ≤ v := hpassB hpB hpos
        simp only [hpA, hpB, ↓reduceIte, add_zero, mul_zero, zero_add]
        nlinarith [mul_nonneg (show 0 ≤ 2 * u - v by linarith) (show 0 ≤ 2 * v - u by linarith)]
      · have hA : (1 / 2 : ℝ) ≤ u := hpassA hpA hpos
        simp only [hpA, hpB, ↓reduceIte, add_zero]
        nlinarith [mul_nonneg (show 0 ≤ 2 * u + v by linarith) (show 0 ≤ 9 * u - 2 * v by linarith)]
      · have hB : (1 / 2 : ℝ) ≤ v := hpassB hpB hpos
        simp only [hpA, hpB, ↓reduceIte, zero_add]
        nlinarith [mul_nonneg (show 0 ≤ 2 * v + u by linarith) (show 0 ≤ 9 * v - 2 * u by linarith)]
      · simp only [hpA, hpB, ↓reduceIte]
        nlinarith [sq_nonneg (u + v)]
    have hmul := mul_le_mul_of_nonneg_left hcore hm
    linarith

/-- Sharp cancellation-charging inequality over a `Finset`: `S ≤ 10 * ∑ W`. -/
theorem cancellation_charging_sharp {ι : Type*} (s : Finset ι)
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ ∈ s, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ ∈ s, 0 ≤ a ℓ) (hb : ∀ ℓ ∈ s, 0 ≤ b ℓ)
    (hu : ∀ ℓ ∈ s, |u ℓ| ≤ 1) (hv : ∀ ℓ ∈ s, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ ∈ s, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ ∈ s, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ ∈ s, leafEnergy a b u v ℓ ≤ 10 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ := by
  calc
    ∑ ℓ ∈ s, leafEnergy a b u v ℓ
        ≤ ∑ ℓ ∈ s, (10 * leafCharge a b u v pA pB ℓ + (5 / 2) * (a ℓ * b ℓ * u ℓ * v ℓ)) := by
          refine sum_le_sum fun ℓ hℓ => ?_
          exact leaf_charging_pointwise (ha ℓ hℓ) (hb ℓ hℓ) (hu ℓ hℓ) (hv ℓ hℓ)
            (hpassA ℓ hℓ) (hpassB ℓ hℓ)
    _ = 10 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ +
          (5 / 2) * ∑ ℓ ∈ s, a ℓ * b ℓ * u ℓ * v ℓ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 10 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ := by
          rw [hcancel, mul_zero, add_zero]

/-- Paper's cancellation-charging inequality over a `Finset`: `S ≤ 25 * ∑ W`. -/
theorem cancellation_charging {ι : Type*} (s : Finset ι)
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ ∈ s, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ ∈ s, 0 ≤ a ℓ) (hb : ∀ ℓ ∈ s, 0 ≤ b ℓ)
    (hu : ∀ ℓ ∈ s, |u ℓ| ≤ 1) (hv : ∀ ℓ ∈ s, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ ∈ s, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ ∈ s, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ ∈ s, leafEnergy a b u v ℓ ≤ 25 * ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ := by
  have h10 := cancellation_charging_sharp s a b u v pA pB hcancel ha hb hu hv hpassA hpassB
  have hW : 0 ≤ ∑ ℓ ∈ s, leafCharge a b u v pA pB ℓ :=
    sum_nonneg fun ℓ hℓ => leafCharge_nonneg a b u v pA pB (ha ℓ hℓ) (hb ℓ hℓ)
  linarith

/-- Sharp cancellation-charging inequality over a `Fintype`: `S ≤ 10 * ∑ W`. -/
theorem cancellation_charging_sharp_fintype {ι : Type*} [Fintype ι]
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hu : ∀ ℓ, |u ℓ| ≤ 1) (hv : ∀ ℓ, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ, leafEnergy a b u v ℓ ≤ 10 * ∑ ℓ, leafCharge a b u v pA pB ℓ :=
  cancellation_charging_sharp univ a b u v pA pB hcancel
    (fun ℓ _ => ha ℓ) (fun ℓ _ => hb ℓ) (fun ℓ _ => hu ℓ) (fun ℓ _ => hv ℓ)
    (fun ℓ _ => hpassA ℓ) (fun ℓ _ => hpassB ℓ)

/-- Paper's cancellation-charging inequality over a `Fintype`: `S ≤ 25 * ∑ W`. -/
theorem cancellation_charging_fintype {ι : Type*} [Fintype ι]
    (a b u v : ι → ℝ) (pA pB : ι → Prop)
    (hcancel : ∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0)
    (ha : ∀ ℓ, 0 ≤ a ℓ) (hb : ∀ ℓ, 0 ≤ b ℓ)
    (hu : ∀ ℓ, |u ℓ| ≤ 1) (hv : ∀ ℓ, |v ℓ| ≤ 1)
    (hpassA : ∀ ℓ, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ)
    (hpassB : ∀ ℓ, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) :
    ∑ ℓ, leafEnergy a b u v ℓ ≤ 25 * ∑ ℓ, leafCharge a b u v pA pB ℓ :=
  cancellation_charging univ a b u v pA pB hcancel
    (fun ℓ _ => ha ℓ) (fun ℓ _ => hb ℓ) (fun ℓ _ => hu ℓ) (fun ℓ _ => hv ℓ)
    (fun ℓ _ => hpassA ℓ) (fun ℓ _ => hpassB ℓ)

/-- Tightness witness: the constant `10` in `cancellation_charging_sharp` is exact. -/
theorem cancellation_charging_sharp_tight :
    ∃ (a b u v : Bool → ℝ) (pA pB : Bool → Prop),
      (∑ ℓ, a ℓ * b ℓ * u ℓ * v ℓ = 0) ∧
      (∀ ℓ, 0 ≤ a ℓ) ∧ (∀ ℓ, 0 ≤ b ℓ) ∧
      (∀ ℓ, |u ℓ| ≤ 1) ∧ (∀ ℓ, |v ℓ| ≤ 1) ∧
      (∀ ℓ, pA ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ u ℓ) ∧
      (∀ ℓ, pB ℓ → 0 < a ℓ * b ℓ → (1 / 2 : ℝ) ≤ v ℓ) ∧
      0 < ∑ ℓ, leafCharge a b u v pA pB ℓ ∧
      ∑ ℓ, leafEnergy a b u v ℓ = 10 * ∑ ℓ, leafCharge a b u v pA pB ℓ := by
  have huniv : (univ : Finset Bool) = {true, false} := by decide
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1 / 2, fun i => if i then 1 else -1,
    fun _ => True, fun i => i = true, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [huniv]; simp
  · intro _; norm_num
  · intro _; norm_num
  · intro _; norm_num
  · intro i; cases i <;> norm_num
  · intro _ _ _; norm_num
  · intro i hi _; subst hi; norm_num
  · rw [huniv]; simp [leafCharge]
  · rw [huniv]; simp [leafEnergy, leafCharge]; norm_num

/-! ### Part 2: Factorial deletion (equation (3)) with explicit deletion orders -/

/-- Deletion-test predicate `D(T)`: `2 * ∑_{i ∈ T} b(T \ {i}) ≤ b(T)`. -/
def passes {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (T : Finset α) : Prop :=
  2 * ∑ i ∈ T, b (T.erase i) ≤ b T

/-- The empty set always passes when `b ∅ ≥ 0`. -/
lemma passes_empty {α : Type*} [DecidableEq α] {b : Finset α → ℝ} (h0 : 0 ≤ b ∅) :
    passes b ∅ := by
  simpa [passes] using h0

/-- The explicit `Finset` of all deletion orders of a finite set `S`:
    sequences deleting elements of `S` one by one until empty. -/
def deletionOrders {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  if S = ∅ then {[]}
  else S.attach.biUnion fun x =>
    (deletionOrders (S.erase x.1)).image (List.cons x.1)
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem x.2

lemma deletionOrders_empty {α : Type*} [DecidableEq α] :
    deletionOrders (∅ : Finset α) = {[]} := by
  rw [deletionOrders]
  simp

lemma deletionOrders_nonempty {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty) :
    deletionOrders S = S.biUnion fun i => (deletionOrders (S.erase i)).image (List.cons i) := by
  rw [deletionOrders, if_neg hS.ne_empty]
  ext l
  simp

/-- `deletionOrders S` consists precisely of duplicate-free lists with element set `S`. -/
theorem mem_deletionOrders {α : Type*} [DecidableEq α] {S : Finset α} {l : List α} :
    l ∈ deletionOrders S ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S l with
  | h n ih =>
    by_cases hS : S = ∅
    · subst hS
      rw [deletionOrders_empty, mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨_, hmem⟩
        cases l with
        | nil => rfl
        | cons a tl =>
          exfalso
          have := (hmem a).mp (by simp)
          simp at this
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hS
      rw [deletionOrders_nonempty hne, mem_biUnion]
      constructor
      · rintro ⟨i, hi, hl⟩
        rw [mem_image] at hl
        rcases hl with ⟨tl, htl, rfl⟩
        have hlt : (S.erase i).card < n := by
          rw [← hn]
          exact card_erase_lt_of_mem hi
        obtain ⟨hnodup, hmem⟩ := (ih _ hlt rfl).mp htl
        refine ⟨List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
        · intro hmemi
          have := (hmem i).mp hmemi
          exact (notMem_erase i S) this
        · intro x
          rw [List.mem_cons, hmem x, mem_erase]
          constructor
          · rintro (rfl | ⟨_, hx⟩)
            · exact hi
            · exact hx
          · intro hx
            by_cases hxi : x = i
            · exact Or.inl hxi
            · exact Or.inr ⟨hxi, hx⟩
      · rintro ⟨hnodup, hmem⟩
        cases l with
        | nil =>
          rcases hne with ⟨a, ha⟩
          exfalso
          have := (hmem a).mpr ha
          simp at this
        | cons i tl =>
          have hi : i ∈ S := (hmem i).mp (by simp)
          rw [List.nodup_cons] at hnodup
          refine ⟨i, hi, mem_image.mpr ⟨tl, ?_, rfl⟩⟩
          have hlt : (S.erase i).card < n := by
            rw [← hn]
            exact card_erase_lt_of_mem hi
          apply (ih _ hlt rfl).mpr
          refine ⟨hnodup.2, ?_⟩
          intro x
          rw [mem_erase]
          constructor
          · intro hxtl
            refine ⟨?_, (hmem x).mp (List.mem_cons_of_mem i hxtl)⟩
            rintro rfl
            exact hnodup.1 hxtl
          · rintro ⟨hxi, hxS⟩
            have := (hmem x).mpr hxS
            rw [List.mem_cons] at this
            exact this.resolve_left hxi

/-- Counting deletion orders by first deleted element. -/
lemma card_deletionOrders_eq_sum {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.Nonempty) :
    (deletionOrders S).card = ∑ i ∈ S, (deletionOrders (S.erase i)).card := by
  rw [deletionOrders_nonempty hS, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    exact card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    rw [mem_image] at hl1 hl2
    rcases hl1 with ⟨tl1, _, rfl⟩
    rcases hl2 with ⟨tl2, _, hEq⟩
    exact hij (List.cons.inj hEq).1.symm

/-- The number of deletion orders of `S` is `|S|!`. -/
theorem card_deletionOrders {α : Type*} [DecidableEq α] (S : Finset α) :
    (deletionOrders S).card = S.card.factorial := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hS : S = ∅
    · subst hS
      simp [← hn, deletionOrders_empty]
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hS
      rw [card_deletionOrders_eq_sum hne]
      have hterm : ∀ i ∈ S, (deletionOrders (S.erase i)).card = (S.card - 1).factorial := by
        intro i hi
        have hlt : (S.erase i).card < n := by
          rw [← hn]
          exact card_erase_lt_of_mem hi
        rw [ih _ hlt (S.erase i) rfl, card_erase_of_mem hi]
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul,
        Nat.mul_factorial_pred (card_pos.mpr hne).ne', hn]

private lemma powerset_erase_eq_filter {α : Type*} [DecidableEq α] {J : Finset α} {i : α}
    (hi : i ∈ J) :
    (J.erase i).powerset = J.powerset.filter (fun T => i ∈ J \ T) := by
  ext T
  simp only [mem_powerset, mem_filter, mem_sdiff]
  constructor
  · intro hT
    refine ⟨hT.trans (erase_subset i J), hi, ?_⟩
    intro hiT
    exact notMem_erase i J (hT hiT)
  · rintro ⟨hTJ, _, hiT⟩ x hx
    exact mem_erase.mpr ⟨fun h => hiT (h ▸ hx), hTJ hx⟩

private lemma erase_sdiff_eq_sdiff_erase {α : Type*} [DecidableEq α] (J T : Finset α) (i : α) :
    (J.erase i) \ T = (J \ T).erase i := by
  ext x
  simp only [mem_sdiff, mem_erase]
  tauto

/-- Factorial deletion inequality proved via strong induction, counting deletion orders explicitly. -/
theorem factorial_deletion_orders {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (J : Finset α)
    (hb : ∀ T ⊆ J, 0 ≤ b T) :
    b J ≤ ∑ T ∈ J.powerset,
      (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) *
        (if passes b T then b T else 0) := by
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | h n ih =>
    let f : Finset α → ℝ := fun T => if passes b T then b T else 0
    have hf_nonneg : ∀ T ⊆ J, 0 ≤ f T := by
      intro T hT
      dsimp only [f]
      split_ifs
      · exact hb T hT
      · exact le_rfl
    change b J ≤ ∑ T ∈ J.powerset,
      (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T
    by_cases hpass : passes b J
    · have hself : b J =
          (2 : ℝ) ^ (J \ J).card * ((deletionOrders (J \ J)).card : ℝ) * f J := by
        simp [f, hpass, deletionOrders_empty]
      rw [hself]
      refine single_le_sum (f := fun T =>
        (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T) ?_
        (mem_powerset.mpr Subset.rfl)
      intro T hT
      have hTJ : T ⊆ J := mem_powerset.mp hT
      exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (hf_nonneg T hTJ)
    · have hbJ : b J ≤ 2 * ∑ i ∈ J, b (J.erase i) := by
        unfold passes at hpass
        linarith
      have hstep :
          2 * ∑ i ∈ J, b (J.erase i) ≤
            2 * ∑ i ∈ J, ∑ T ∈ (J.erase i).powerset,
              (2 : ℝ) ^ ((J.erase i) \ T).card *
                ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
        have hlt : (J.erase i).card < n := by
          rw [← hn]
          exact card_erase_lt_of_mem hi
        exact ih _ hlt (J.erase i) (fun T hT => hb T (hT.trans (erase_subset i J))) rfl
      have hrearr :
          2 * ∑ i ∈ J, ∑ T ∈ (J.erase i).powerset,
            (2 : ℝ) ^ ((J.erase i) \ T).card *
              ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T =
          ∑ T ∈ J.powerset, ∑ i ∈ J \ T,
            (2 : ℝ) ^ (J \ T).card *
              ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := by
        rw [mul_sum]
        have hinner :
            ∀ i ∈ J,
              2 * ∑ T ∈ (J.erase i).powerset,
                (2 : ℝ) ^ ((J.erase i) \ T).card *
                  ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T =
              ∑ T ∈ J.powerset,
                if i ∈ J \ T then
                  (2 : ℝ) ^ (J \ T).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T
                else 0 := by
          intro i hi
          rw [powerset_erase_eq_filter hi, mul_sum, sum_filter]
          refine sum_congr rfl fun T _ => ?_
          split_ifs with hiJT
          · rw [erase_sdiff_eq_sdiff_erase]
            have hpow : (2 : ℝ) * (2 : ℝ) ^ ((J \ T).erase i).card = (2 : ℝ) ^ (J \ T).card := by
              rw [← pow_succ', card_erase_add_one hiJT]
            calc
              2 * ((2 : ℝ) ^ ((J \ T).erase i).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T)
                  = (2 * (2 : ℝ) ^ ((J \ T).erase i).card) *
                      ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := by ring
              _ = (2 : ℝ) ^ (J \ T).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := by rw [hpow]
          · ring
        rw [sum_congr rfl hinner, sum_comm]
        refine sum_congr rfl fun T hT => ?_
        have hfilt : J.filter (fun i => i ∈ J \ T) = J \ T := by
          ext i
          simp only [mem_filter, mem_sdiff]
          tauto
        rw [← sum_filter, hfilt]
      calc
        b J ≤ 2 * ∑ i ∈ J, b (J.erase i) := hbJ
        _ ≤ 2 * ∑ i ∈ J, ∑ T ∈ (J.erase i).powerset,
              (2 : ℝ) ^ ((J.erase i) \ T).card *
                ((deletionOrders ((J.erase i) \ T)).card : ℝ) * f T := hstep
        _ = ∑ T ∈ J.powerset, ∑ i ∈ J \ T,
              (2 : ℝ) ^ (J \ T).card *
                ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T := hrearr
        _ ≤ ∑ T ∈ J.powerset,
              (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T := by
          refine sum_le_sum fun T hT => ?_
          by_cases hne : (J \ T).Nonempty
          · apply le_of_eq
            have hsum_cast :
                ∑ i ∈ J \ T, ((deletionOrders ((J \ T).erase i)).card : ℝ) =
                  ((deletionOrders (J \ T)).card : ℝ) := by
              rw [← Nat.cast_sum, card_deletionOrders_eq_sum hne]
            calc
              ∑ i ∈ J \ T,
                  (2 : ℝ) ^ (J \ T).card *
                    ((deletionOrders ((J \ T).erase i)).card : ℝ) * f T
                  = (2 : ℝ) ^ (J \ T).card *
                      (∑ i ∈ J \ T, ((deletionOrders ((J \ T).erase i)).card : ℝ)) * f T := by
                    rw [mul_sum, sum_mul]
              _ = (2 : ℝ) ^ (J \ T).card * ((deletionOrders (J \ T)).card : ℝ) * f T := by
                    rw [hsum_cast]
          · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
            exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
              (hf_nonneg T (mem_powerset.mp hT))

/-- Factorial deletion inequality (equation (3)) over `J.powerset`. -/
theorem factorial_deletion {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (J : Finset α)
    (hb : ∀ T ⊆ J, 0 ≤ b T) :
    b J ≤ ∑ T ∈ J.powerset,
      (2 : ℝ) ^ (J.card - T.card) * ((J.card - T.card).factorial : ℝ) *
        (if passes b T then b T else 0) := by
  have h := factorial_deletion_orders b J hb
  refine h.trans_eq (sum_congr rfl fun T hT => ?_)
  have hTJ : T ⊆ J := mem_powerset.mp hT
  rw [card_deletionOrders, card_sdiff, inter_eq_left.mpr hTJ]

private lemma powerset_eq_insert_ssubsets {α : Type*} [DecidableEq α] (J : Finset α) :
    J.powerset = insert J J.ssubsets := by
  ext T
  simp only [mem_powerset, mem_insert, mem_ssubsets, Finset.ssubset_iff_subset_ne]
  constructor
  · intro hTJ
    by_cases hEq : T = J
    · exact Or.inl hEq
    · exact Or.inr ⟨hTJ, hEq⟩
  · rintro (rfl | ⟨hTJ, _⟩)
    · exact Subset.rfl
    · exact hTJ

/-- When `J` fails `passes b J`, only proper subsets `T ∈ J.ssubsets` contribute in (3). -/
theorem factorial_deletion_proper {α : Type*} [DecidableEq α] (b : Finset α → ℝ) (J : Finset α)
    (hb : ∀ T ⊆ J, 0 ≤ b T) (hfail : ¬ passes b J) :
    b J ≤ ∑ T ∈ J.ssubsets,
      (2 : ℝ) ^ (J.card - T.card) * ((J.card - T.card).factorial : ℝ) *
        (if passes b T then b T else 0) := by
  have h := factorial_deletion b J hb
  rw [powerset_eq_insert_ssubsets, sum_insert (by rw [mem_ssubsets]; exact ssubset_irrefl J)] at h
  simpa [hfail] using h

/-! ### Part 3: Passing ⇒ bias ≥ 1/2 from the even-one-zero bound -/

/-- Mass `b_T = 2^{-|T|} ∑_{S ⊆ T} g(S)` where `S ⊆ T` is the set of 1-bits inside `T`
    (with bits outside `T` fixed to 0). -/
def subsetMass {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ T.card * ∑ S ∈ T.powerset, g S

/-- Mass of assignments on `T` with at least one zero bit (`S ⊂ T`). -/
def evenOneZeroMass {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ T.card * ∑ S ∈ T.ssubsets, g S

/-- Parity character `∏_{i ∈ T} (2 y_i - 1)` for 1-bit support `S`. -/
def parity {α : Type*} [DecidableEq α] (T S : Finset α) : ℝ :=
  ∏ i ∈ T, if i ∈ S then (1 : ℝ) else -1

/-- Signed parity mass `2^{-|T|} ∑_{S ⊆ T} χ_T(S) g(S)`. -/
def parityMass {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ T.card * ∑ S ∈ T.powerset, parity T S * g S

/-- Conditional parity mean on `T` (defined as `0` on a null set `b_T = 0`). -/
def condParityMean {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  if subsetMass g T = 0 then 0 else parityMass g T / subsetMass g T

lemma subsetMass_nonneg {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S) :
    0 ≤ subsetMass g T := by
  unfold subsetMass
  exact mul_nonneg (by positivity) (sum_nonneg fun S hS => hg S (mem_powerset.mp hS))

lemma parity_self {α : Type*} [DecidableEq α] (T : Finset α) :
    parity T T = 1 := by
  unfold parity
  exact prod_eq_one fun i hi => by simp [hi]

lemma abs_parity {α : Type*} [DecidableEq α] (T S : Finset α) :
    |parity T S| = 1 := by
  unfold parity
  induction T using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, abs_mul, ih, mul_one]
    split_ifs <;> norm_num

lemma neg_one_le_parity {α : Type*} [DecidableEq α] (T S : Finset α) :
    -1 ≤ parity T S :=
  (abs_le.mp (le_of_eq (abs_parity T S))).1

lemma abs_condParityMean_le_one {α : Type*} [DecidableEq α] (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S) :
    |condParityMean g T| ≤ 1 := by
  unfold condParityMean
  split_ifs with h0
  · norm_num
  · have hpos : 0 < subsetMass g T :=
      lt_of_le_of_ne (subsetMass_nonneg g T hg) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    unfold parityMass subsetMass
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ S ∈ T.powerset, parity T S * g S|
          ≤ ∑ S ∈ T.powerset, |parity T S * g S| := abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ T.powerset, g S := by
          refine sum_congr rfl fun S hS => ?_
          rw [abs_mul, abs_parity, one_mul, abs_of_nonneg (hg S (mem_powerset.mp hS))]

/-- Union bound: the mass of having even one zero in `T` is at most `(∑_{i ∈ T} b_{T \ {i}}) / 2`. -/
theorem evenOneZeroMass_le_half_sum_erase {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α) (hg : ∀ S ⊆ T, 0 ≤ g S) :
    evenOneZeroMass g T ≤ (∑ i ∈ T, subsetMass g (T.erase i)) / 2 := by
  have hrhs :
      (∑ i ∈ T, subsetMass g (T.erase i)) / 2 =
        (2 : ℝ)⁻¹ ^ T.card * ∑ i ∈ T, ∑ S ∈ (T.erase i).powerset, g S := by
    rw [div_eq_mul_inv, mul_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold subsetMass
    rw [← mul_assoc, ← pow_succ', card_erase_add_one hi]
  rw [hrhs]
  unfold evenOneZeroMass
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hfilt :
      ∀ i ∈ T,
        ∑ S ∈ (T.erase i).powerset, g S =
          ∑ S ∈ T.ssubsets, if i ∉ S then g S else 0 := by
    intro i hi
    have hset : (T.erase i).powerset = T.ssubsets.filter (fun S => i ∉ S) := by
      ext S
      simp only [mem_powerset, mem_filter, mem_ssubsets, ssubset_iff_subset_ne]
      constructor
      · intro hS
        have hST : S ⊆ T := hS.trans (erase_subset i T)
        have hiS : i ∉ S := fun h => notMem_erase i T (hS h)
        exact ⟨⟨hST, fun hEq => hiS (hEq ▸ hi)⟩, hiS⟩
      · rintro ⟨⟨hST, _⟩, hiS⟩ x hx
        exact mem_erase.mpr ⟨fun h => hiS (h ▸ hx), hST hx⟩
    rw [hset, sum_filter]
  rw [sum_congr rfl hfilt, sum_comm]
  refine sum_le_sum fun S hS => ?_
  have hSsub : S ⊂ T := mem_ssubsets.mp hS
  have hne : (T \ S).Nonempty := by
    rw [sdiff_nonempty]
    exact fun hTS => hSsub.2 hTS
  have hsum : (∑ i ∈ T, if i ∉ S then g S else 0) = ((T \ S).card : ℝ) * g S := by
    rw [← sum_filter]
    have hTf : T.filter (fun i => i ∉ S) = T \ S := by
      ext i; simp [mem_sdiff]
    rw [hTf, sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard : (1 : ℝ) ≤ ((T \ S).card : ℝ) := by
    exact_mod_cast (card_pos.mpr hne)
  have hgS : 0 ≤ g S := hg S hSsub.1
  nlinarith

/-- Passing `D(T)` at positive mass forces the conditional probability of even one zero in `T`
    to be at most `1 / 4`. -/
theorem evenOneZero_prob_le_quarter {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S)
    (hpass : passes (subsetMass g) T)
    (hpos : 0 < subsetMass g T) :
    evenOneZeroMass g T / subsetMass g T ≤ 1 / 4 := by
  have h1 := evenOneZeroMass_le_half_sum_erase g T hg
  unfold passes at hpass
  have h2 : evenOneZeroMass g T ≤ subsetMass g T / 4 := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- Conditional parity mean lower bound in terms of the even-one-zero conditional probability:
    `v_T ≥ 1 - 2 * Pr[even one zero in T]`. -/
theorem condParityMean_ge_one_sub_two_zeroProb {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S)
    (hpos : 0 < subsetMass g T) :
    1 - 2 * (evenOneZeroMass g T / subsetMass g T) ≤ condParityMean g T := by
  have hne : subsetMass g T ≠ 0 := ne_of_gt hpos
  unfold condParityMean
  rw [if_neg hne]
  have hnotmem : T ∉ T.ssubsets := by
    rw [mem_ssubsets]
    exact ssubset_irrefl T
  have hsub : subsetMass g T = (2 : ℝ)⁻¹ ^ T.card * g T + evenOneZeroMass g T := by
    unfold subsetMass evenOneZeroMass
    rw [powerset_eq_insert_ssubsets, sum_insert hnotmem, mul_add]
  have hpar :
      (2 : ℝ)⁻¹ ^ T.card * g T - evenOneZeroMass g T ≤ parityMass g T := by
    unfold parityMass evenOneZeroMass
    rw [powerset_eq_insert_ssubsets, sum_insert hnotmem, parity_self, one_mul,
      mul_add, sub_eq_add_neg, ← mul_neg]
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    rw [← sum_neg_distrib]
    refine sum_le_sum fun S hS => ?_
    have hST : S ⊆ T := (mem_ssubsets.mp hS).1
    have hgS : 0 ≤ g S := hg S hST
    have hp : -1 ≤ parity T S := neg_one_le_parity T S
    nlinarith
  have hmass : subsetMass g T - 2 * evenOneZeroMass g T ≤ parityMass g T := by linarith
  rw [le_div_iff₀ hpos]
  have hmul : (1 - 2 * (evenOneZeroMass g T / subsetMass g T)) * subsetMass g T =
      subsetMass g T - 2 * evenOneZeroMass g T := by
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hne]
  linarith

/-- Passing `D(T)` at positive mass implies conditional parity bias at least `1 / 2`. -/
theorem passing_implies_bias {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (T : Finset α)
    (hg : ∀ S ⊆ T, 0 ≤ g S)
    (hpass : passes (subsetMass g) T)
    (hpos : 0 < subsetMass g T) :
    (1 / 2 : ℝ) ≤ condParityMean g T := by
  have hq := evenOneZero_prob_le_quarter g T hg hpass hpos
  have hb := condParityMean_ge_one_sub_two_zeroProb g T hg hpos
  linarith

end CheckerEnergy

end UnitCheckerEnergy

-- ===== SignedColumns.lean =====
section UnitSignedColumns
/-!
# Dissociated Column Subsets and Signed Profile Transfer

Certifies the core dissociated-set argument from `sprint/signed_profiles.md`:
given `0/1`-valued column vectors `v : Y → R → ℕ` on a finite coordinate type `R`
and a finite set `S : Finset Y`, there is a dissociated subset `B ⊆ S` with
`2 ^ #B ≤ (#B + 1) ^ Fintype.card R` such that every `y ∈ S \ B` admits disjoint
`P, Q ⊆ B` satisfying `v y + ∑ x ∈ Q, v x = ∑ x ∈ P, v x`.

When a constant-`1` coordinate is present, the signed coefficients sum to `1`
(`1 + #Q = #P`). Moreover, the same disjoint pair `(P, Q)` transfers the signed
combination simultaneously to every function `x ↦ ∑ r, v x r • c r` with
coefficients `c : R → G` in any abelian group `G`.
-/

namespace SignedColumns
open Finset

/-- A finite set `B` is dissociated for `v : Y → R → ℕ` if distinct subsets of `B`
have distinct coordinatewise sums. -/
def Dissociated {Y R : Type*} (v : Y → R → ℕ) (B : Finset Y) : Prop :=
  ∀ ⦃T₁ T₂ : Finset Y⦄, T₁ ⊆ B → T₂ ⊆ B →
    (∀ r, ∑ x ∈ T₁, v x r = ∑ x ∈ T₂, v x r) → T₁ = T₂

/-- The `{-1, 0, 1}`-valued sign indicator supported on `P` (`+1`) and `Q` (`-1`). -/
def sign {Y : Type*} [DecidableEq Y] (P Q : Finset Y) (x : Y) : ℤ :=
  if x ∈ P then 1 else if x ∈ Q then -1 else 0

/-- Evaluation of a leaf-coefficient function `c : R → G` on column `x` via `v x`. -/
def leafEval {Y R G : Type*} [Fintype R] [AddCommMonoid G]
    (v : Y → R → ℕ) (c : R → G) (x : Y) : G :=
  ∑ r : R, v x r • c r

theorem dissociated_empty {Y R : Type*} (v : Y → R → ℕ) : Dissociated v (∅ : Finset Y) := by
  intro T₁ T₂ h₁ h₂ _
  rw [subset_empty.mp h₁, subset_empty.mp h₂]

private lemma sum_le_card_of_le_one {Y : Type*} {T : Finset Y} {f : Y → ℕ}
    (hf : ∀ x ∈ T, f x ≤ 1) : ∑ x ∈ T, f x ≤ #T := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have h₁ : f a ≤ 1 := hf a (mem_insert_self a s)
    have h₂ : ∑ x ∈ s, f x ≤ #s := ih fun x hx => hf x (mem_insert_of_mem hx)
    omega

private lemma sum_nsmul_right {Y G : Type*} [AddCommMonoid G]
    (T : Finset Y) (f : Y → ℕ) (a : G) :
    (∑ x ∈ T, f x) • a = ∑ x ∈ T, f x • a := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, add_nsmul, ih]

/-- Counting bound for a dissociated set of `0/1` vectors: `2 ^ #B ≤ (#B + 1) ^ |R|`. -/
theorem card_bound {Y R : Type*} [Fintype R]
    {v : Y → R → ℕ} {B : Finset Y}
    (hv : ∀ y ∈ B, ∀ r, v y r ≤ 1) (hd : Dissociated v B) :
    2 ^ #B ≤ (#B + 1) ^ Fintype.card R := by
  classical
  let φ : {T : Finset Y // T ∈ B.powerset} → (R → Fin (#B + 1)) := fun T r =>
    ⟨∑ x ∈ T.1, v x r, Nat.lt_succ_of_le (by
      have hsub : T.1 ⊆ B := mem_powerset.mp T.2
      exact (sum_le_card_of_le_one fun x hx => hv x (hsub hx) r).trans (card_le_card hsub))⟩
  have hφ : Function.Injective φ := by
    intro T₁ T₂ h
    apply Subtype.ext
    apply hd (mem_powerset.mp T₁.2) (mem_powerset.mp T₂.2)
    intro r
    exact congrArg Fin.val (congrFun h r)
  have hle := Fintype.card_le_of_injective φ hφ
  simpa [Fintype.card_coe, card_powerset, Fintype.card_fun, Fintype.card_fin] using hle

private lemma disjoint_relation_of_eq {Y R : Type*} [DecidableEq Y]
    {v : Y → R → ℕ} {B A C : Finset Y} {y : Y}
    (hA : A ⊆ B) (hC : C ⊆ B)
    (heq : ∀ r, v y r + ∑ x ∈ A, v x r = ∑ x ∈ C, v x r) :
    ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
      ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r := by
  refine ⟨C \ A, A \ C, sdiff_subset.trans hC, sdiff_subset.trans hA, ?_, ?_⟩
  · rw [disjoint_left]
    intro x hx₁ hx₂
    exact (mem_sdiff.mp hx₁).2 (mem_sdiff.mp hx₂).1
  · intro r
    have h₁ : ∑ x ∈ A, v x r = ∑ x ∈ A \ C, v x r + ∑ x ∈ A ∩ C, v x r := by
      rw [← sum_union (disjoint_sdiff_inter A C), sdiff_union_inter]
    have h₂ : ∑ x ∈ C, v x r = ∑ x ∈ C \ A, v x r + ∑ x ∈ A ∩ C, v x r := by
      rw [inter_comm A C, ← sum_union (disjoint_sdiff_inter C A), sdiff_union_inter]
    have h₃ := heq r
    rw [h₁, h₂, ← Nat.add_assoc] at h₃
    exact Nat.add_right_cancel h₃

/-- If `B` is dissociated and adjoining `y` breaks dissociation, then `v y` is a
disjoint signed sum of vectors in `B`. -/
theorem relation_of_not_dissociated {Y R : Type*} [DecidableEq Y]
    {v : Y → R → ℕ} {B : Finset Y} {y : Y}
    (hd : Dissociated v B) (hnd : ¬ Dissociated v (insert y B)) :
    ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
      ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r := by
  unfold Dissociated at hnd
  push_neg at hnd
  obtain ⟨T₁, T₂, hT₁, hT₂, hsum, hne⟩ := hnd
  have sub_erase : ∀ {T : Finset Y}, T ⊆ insert y B → T.erase y ⊆ B := by
    intro T hT x hx
    rcases mem_insert.mp (hT (mem_of_mem_erase hx)) with rfl | hxB
    · exact absurd hx (notMem_erase _ _)
    · exact hxB
  have sub_of_notMem : ∀ {T : Finset Y}, T ⊆ insert y B → y ∉ T → T ⊆ B := by
    intro T hT hyT x hx
    rcases mem_insert.mp (hT hx) with rfl | hxB
    · exact absurd hx hyT
    · exact hxB
  by_cases hy₁ : y ∈ T₁ <;> by_cases hy₂ : y ∈ T₂
  · exfalso
    have hsum' : ∀ r, ∑ x ∈ T₁.erase y, v x r = ∑ x ∈ T₂.erase y, v x r := by
      intro r
      have h₁ := add_sum_erase T₁ (fun x => v x r) hy₁
      have h₂ := add_sum_erase T₂ (fun x => v x r) hy₂
      exact Nat.add_left_cancel (by rw [h₁, h₂, hsum r])
    have heq := hd (sub_erase hT₁) (sub_erase hT₂) hsum'
    apply hne
    rw [← insert_erase hy₁, ← insert_erase hy₂, heq]
  · refine disjoint_relation_of_eq (sub_erase hT₁) (sub_of_notMem hT₂ hy₂) fun r => ?_
    rw [add_sum_erase T₁ (fun x => v x r) hy₁, hsum r]
  · refine disjoint_relation_of_eq (sub_erase hT₂) (sub_of_notMem hT₁ hy₁) fun r => ?_
    rw [add_sum_erase T₂ (fun x => v x r) hy₂, ← hsum r]
  · exact absurd (hd (sub_of_notMem hT₁ hy₁) (sub_of_notMem hT₂ hy₂) hsum) hne

/-- Core theorem: every `S : Finset Y` with `0/1` profiles `v : Y → R → ℕ` contains a
dissociated subset `B ⊆ S` with `2 ^ #B ≤ (#B + 1) ^ |R|` such that every `y ∈ S \ B`
has disjoint `P, Q ⊆ B` with `v y + ∑_Q v = ∑_P v`. -/
theorem exists_dissociated {Y R : Type*} [Fintype R]
    (v : Y → R → ℕ) (S : Finset Y) (hv : ∀ y ∈ S, ∀ r, v y r ≤ 1) :
    ∃ B ⊆ S, Dissociated v B ∧
      2 ^ #B ≤ (#B + 1) ^ Fintype.card R ∧
      ∀ y ∈ S, y ∉ B → ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
        ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r := by
  classical
  let ℱ : Finset (Finset Y) := S.powerset.filter (Dissociated v)
  have hne : ℱ.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S), dissociated_empty v⟩⟩
  obtain ⟨B, hBℱ, hmax⟩ := exists_max_image ℱ Finset.card hne
  have hBS : B ⊆ S := mem_powerset.mp (mem_filter.mp hBℱ).1
  have hBd : Dissociated v B := (mem_filter.mp hBℱ).2
  refine ⟨B, hBS, hBd, card_bound (fun y hy => hv y (hBS hy)) hBd, ?_⟩
  intro y hyS hyB
  have hnd : ¬ Dissociated v (insert y B) := by
    intro hd'
    have hmem : insert y B ∈ ℱ :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hyS, hBS⟩), hd'⟩
    have hle := hmax (insert y B) hmem
    rw [card_insert_of_notMem hyB] at hle
    exact Nat.not_succ_le_self #B hle
  exact relation_of_not_dissociated hBd hnd

/-- Constant-`1` coordinate forces `1 + #Q = #P`. -/
theorem card_pos_eq_succ_neg {Y R : Type*}
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y} {r₀ : R}
    (hy : v y r₀ = 1) (hP : ∀ x ∈ P, v x r₀ = 1) (hQ : ∀ x ∈ Q, v x r₀ = 1)
    (hrel : v y r₀ + ∑ x ∈ Q, v x r₀ = ∑ x ∈ P, v x r₀) :
    1 + #Q = #P := by
  have hsumP : ∑ x ∈ P, v x r₀ = #P := by
    rw [sum_congr rfl fun x hx => hP x hx]
    simp
  have hsumQ : ∑ x ∈ Q, v x r₀ = #Q := by
    rw [sum_congr rfl fun x hx => hQ x hx]
    simp
  rw [hy, hsumQ, hsumP] at hrel
  exact hrel

theorem sign_mem_union {Y : Type*} [DecidableEq Y] {P Q : Finset Y}
    (hdisj : Disjoint P Q) {x : Y} (hx : x ∈ P ∪ Q) :
    sign P Q x = 1 ∨ sign P Q x = -1 := by
  rcases mem_union.mp hx with hxP | hxQ
  · left
    simp [sign, hxP]
  · right
    have hxP : x ∉ P := disjoint_right.mp hdisj hxQ
    simp [sign, hxP, hxQ]

theorem sum_sign_union {Y : Type*} [DecidableEq Y] {P Q : Finset Y}
    (hdisj : Disjoint P Q) :
    ∑ x ∈ P ∪ Q, sign P Q x = (#P : ℤ) - #Q := by
  rw [sum_union hdisj]
  have hP : ∑ x ∈ P, sign P Q x = (#P : ℤ) := by
    calc
      ∑ x ∈ P, sign P Q x = ∑ _x ∈ P, (1 : ℤ) :=
        sum_congr rfl fun x hx => by simp [sign, hx]
      _ = (#P : ℤ) := by simp
  have hQ : ∑ x ∈ Q, sign P Q x = -(#Q : ℤ) := by
    calc
      ∑ x ∈ Q, sign P Q x = ∑ _x ∈ Q, (-1 : ℤ) :=
        sum_congr rfl fun x hx => by simp [sign, disjoint_right.mp hdisj hx, hx]
      _ = -(#Q : ℤ) := by simp
  rw [hP, hQ, sub_eq_add_neg]

theorem sum_sign_superset {Y : Type*} [DecidableEq Y] {B P Q : Finset Y}
    (hP : P ⊆ B) (hQ : Q ⊆ B) :
    ∑ x ∈ B, sign P Q x = ∑ x ∈ P ∪ Q, sign P Q x := by
  symm
  apply sum_subset (union_subset hP hQ)
  intro x _ hx
  have hxP : x ∉ P := fun h => hx (mem_union_left Q h)
  have hxQ : x ∉ Q := fun h => hx (mem_union_right P h)
  simp [sign, hxP, hxQ]

/-- Sum of signs equals `1` in `ℤ` whenever a constant-`1` coordinate is present. -/
theorem sum_sign_eq_one {Y R : Type*} [DecidableEq Y]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y} {r₀ : R}
    (hdisj : Disjoint P Q)
    (hy : v y r₀ = 1) (hP : ∀ x ∈ P, v x r₀ = 1) (hQ : ∀ x ∈ Q, v x r₀ = 1)
    (hrel : v y r₀ + ∑ x ∈ Q, v x r₀ = ∑ x ∈ P, v x r₀) :
    ∑ x ∈ P ∪ Q, sign P Q x = 1 := by
  rw [sum_sign_union hdisj]
  have hcard := card_pos_eq_succ_neg hy hP hQ hrel
  have hz : (1 : ℤ) + (#Q : ℤ) = (#P : ℤ) := by exact_mod_cast hcard
  exact sub_eq_iff_eq_add.mpr (by rw [← hz, add_comm])

/-- For `0/1` indicators `v x r ≤ 1`, `leafEval v c x` matches the conditional sum over active leaves. -/
theorem leafEval_eq_sum_ite {Y R G : Type*} [Fintype R] [AddCommMonoid G]
    {v : Y → R → ℕ} {x : Y} (hv : ∀ r, v x r ≤ 1) (c : R → G) :
    leafEval v c x = ∑ r : R, if v x r = 1 then c r else 0 := by
  unfold leafEval
  apply sum_congr rfl
  intro r _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hv r) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Additive transfer of the column relation to `leafEval v c` in any `AddCommMonoid`. -/
theorem leafEval_relation {Y R G : Type*} [Fintype R] [AddCommMonoid G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) :
    leafEval v c y + ∑ x ∈ Q, leafEval v c x = ∑ x ∈ P, leafEval v c x := by
  unfold leafEval
  rw [sum_comm (s := Q) (t := univ), ← sum_add_distrib]
  calc
    ∑ r : R, (v y r • c r + ∑ x ∈ Q, v x r • c r)
        = ∑ r : R, (v y r + ∑ x ∈ Q, v x r) • c r := by
            apply sum_congr rfl
            intro r _
            rw [add_nsmul, sum_nsmul_right]
    _ = ∑ r : R, (∑ x ∈ P, v x r) • c r := by
            apply sum_congr rfl
            intro r _
            rw [hrel r]
    _ = ∑ r : R, ∑ x ∈ P, v x r • c r := by
            apply sum_congr rfl
            intro r _
            rw [sum_nsmul_right]
    _ = ∑ x ∈ P, ∑ r : R, v x r • c r := sum_comm

/-- Difference transfer in any abelian group `G`. -/
theorem leafEval_eq_sub {Y R G : Type*} [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) :
    leafEval v c y = (∑ x ∈ P, leafEval v c x) - ∑ x ∈ Q, leafEval v c x :=
  eq_sub_of_add_eq (leafEval_relation hrel c)

theorem sum_sign_zsmul {Y G : Type*} [DecidableEq Y] [AddCommGroup G]
    {P Q : Finset Y} (hdisj : Disjoint P Q) (f : Y → G) :
    ∑ x ∈ P ∪ Q, sign P Q x • f x = (∑ x ∈ P, f x) - ∑ x ∈ Q, f x := by
  rw [sum_union hdisj]
  have hP : ∑ x ∈ P, sign P Q x • f x = ∑ x ∈ P, f x :=
    sum_congr rfl fun x hx => by simp [sign, hx]
  have hQ : ∑ x ∈ Q, sign P Q x • f x = -∑ x ∈ Q, f x := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => by simp [sign, disjoint_right.mp hdisj hx, hx]
  rw [hP, hQ, sub_eq_add_neg]

/-- Signed-sum transfer to all leaf-coefficient functions in any abelian group `G`. -/
theorem leafEval_eq_signed_sum {Y R G : Type*} [DecidableEq Y] [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hdisj : Disjoint P Q)
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) :
    leafEval v c y = ∑ x ∈ P ∪ Q, sign P Q x • leafEval v c x := by
  rw [sum_sign_zsmul hdisj, leafEval_eq_sub hrel]

/-- Transfer for any `f : Y → G` agreeing with `leafEval v c` on `insert y (P ∪ Q)`. -/
theorem transfer_of_leaf_rep {Y R G : Type*} [DecidableEq Y] [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hdisj : Disjoint P Q)
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    {f : Y → G} {c : R → G}
    (hy : f y = leafEval v c y) (hPQ : ∀ x ∈ P ∪ Q, f x = leafEval v c x) :
    f y = ∑ x ∈ P ∪ Q, sign P Q x • f x := by
  rw [hy, leafEval_eq_signed_sum hdisj hrel c]
  exact sum_congr rfl fun x hx => by rw [hPQ x hx]

/-- Vanishing consequence: if a leaf-coefficient function vanishes on `P` and `Q`, it vanishes at `y`. -/
theorem leafEval_eq_zero_of_eq_zero {Y R G : Type*} [Fintype R] [AddCommGroup G]
    {v : Y → R → ℕ} {P Q : Finset Y} {y : Y}
    (hrel : ∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r)
    (c : R → G) (hP : ∀ x ∈ P, leafEval v c x = 0) (hQ : ∀ x ∈ Q, leafEval v c x = 0) :
    leafEval v c y = 0 := by
  rw [leafEval_eq_sub hrel, sum_eq_zero hP, sum_eq_zero hQ, sub_self]

/-- Full bundled theorem: with a constant-`1` coordinate `r₀`, there is `B ⊆ S` with
`2 ^ #B ≤ (#B + 1) ^ |R|` such that every `y ∈ S \ B` has disjoint `P, Q ⊆ B` whose
signs sum to `1` and simultaneously transfer every abelian-group leaf-coefficient function. -/
theorem exists_signed_combination.{u} {Y R : Type*} [DecidableEq Y] [Fintype R]
    (v : Y → R → ℕ) (S : Finset Y) (hv : ∀ y ∈ S, ∀ r, v y r ≤ 1)
    (r₀ : R) (hr₀ : ∀ y ∈ S, v y r₀ = 1) :
    ∃ B ⊆ S, 2 ^ #B ≤ (#B + 1) ^ Fintype.card R ∧
      ∀ y ∈ S, y ∉ B → ∃ P Q : Finset Y, P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧
        (∀ r, v y r + ∑ x ∈ Q, v x r = ∑ x ∈ P, v x r) ∧
        1 + #Q = #P ∧
        ∑ x ∈ P ∪ Q, sign P Q x = 1 ∧
        ∀ {G : Type u} [AddCommGroup G] (c : R → G),
          leafEval v c y = ∑ x ∈ P ∪ Q, sign P Q x • leafEval v c x := by
  obtain ⟨B, hBS, _, hcard, hrep⟩ := exists_dissociated v S hv
  refine ⟨B, hBS, hcard, fun y hyS hyB => ?_⟩
  obtain ⟨P, Q, hP, hQ, hdisj, hrel⟩ := hrep y hyS hyB
  have hy₀ : v y r₀ = 1 := hr₀ y hyS
  have hP₀ : ∀ x ∈ P, v x r₀ = 1 := fun x hx => hr₀ x (hBS (hP hx))
  have hQ₀ : ∀ x ∈ Q, v x r₀ = 1 := fun x hx => hr₀ x (hBS (hQ hx))
  exact ⟨P, Q, hP, hQ, hdisj, hrel,
    card_pos_eq_succ_neg hy₀ hP₀ hQ₀ (hrel r₀),
    sum_sign_eq_one hdisj hy₀ hP₀ hQ₀ (hrel r₀),
    fun c => leafEval_eq_signed_sum hdisj hrel c⟩

end SignedColumns

end UnitSignedColumns

-- ===== PlaneMarks.lean =====
/-!
# Deterministic 2D Leave-One-Out Marks and Clipped-Energy Bound

Formalizes the deterministic finite estimates underlying `sprint/repeated.md` (2) and (4):

1. **2D leave-one-out mark bound**: for any finite set of positions `S` (or `[Fintype I]`)
   and any planar vectors `v : I → ℝ × ℝ`, at most two indices `i` have a direction `u : ℝ × ℝ`
   such that `2 * |dot (v j) u| < |dot (v i) u|` for all `j ≠ i`.
   If all pairwise determinants `det (v x) (v y)` vanish, at most one index is marked.
   Both the plain predicate (`MarkedOn` / `Marked`) and the positive-projection variant
   (`MarkedPosOn` / `MarkedPos`, also equivalent to a signed positive projection) are proved,
   covering empty and singleton index sets with no nonemptiness assumptions.

2. **Deterministic clipped-energy bound**: for any `f : I → ℝ` and finite `S`, the sum over
   indices `i ∈ S` satisfying `(f i) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (f j) ^ 2` of
   `(f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2)` (with Lean's `ℝ` division `x / 0 = 0`) is at most `5`.
   In particular, for any planar vectors `v : I → ℝ × ℝ` and direction `u : ℝ × ℝ`, the same
   leave-one-out energy summed over all unmarked (light) indices is at most `5`.
-/

noncomputable section UnitPlaneMarks

namespace PlaneMarks

open Finset

/-- Euclidean dot product on `ℝ × ℝ`. -/
def dot (x u : ℝ × ℝ) : ℝ :=
  x.1 * u.1 + x.2 * u.2

/-- 2D determinant on `ℝ × ℝ`. -/
def det (x y : ℝ × ℝ) : ℝ :=
  x.1 * y.2 - x.2 * y.1

/-- 2D Cramer identity projected along `u`. -/
lemma cramer_dot (x a b u : ℝ × ℝ) :
    dot x u * det a b = det x b * dot a u + det a x * dot b u := by
  unfold dot det
  ring

lemma collinear_dot_fst (x a u : ℝ × ℝ) (h : det x a = 0) :
    dot x u * a.1 = x.1 * dot a u := by
  have h' : x.1 * a.2 = x.2 * a.1 := sub_eq_zero.mp h
  unfold dot
  calc
    (x.1 * u.1 + x.2 * u.2) * a.1 = x.1 * a.1 * u.1 + (x.2 * a.1) * u.2 := by ring
    _ = x.1 * a.1 * u.1 + (x.1 * a.2) * u.2 := by rw [← h']
    _ = x.1 * (a.1 * u.1 + a.2 * u.2) := by ring

lemma collinear_dot_snd (x a u : ℝ × ℝ) (h : det x a = 0) :
    dot x u * a.2 = x.2 * dot a u := by
  have h' : x.1 * a.2 = x.2 * a.1 := sub_eq_zero.mp h
  unfold dot
  calc
    (x.1 * u.1 + x.2 * u.2) * a.2 = (x.1 * a.2) * u.1 + x.2 * a.2 * u.2 := by ring
    _ = (x.2 * a.1) * u.1 + x.2 * a.2 * u.2 := by rw [h']
    _ = x.2 * (a.1 * u.1 + a.2 * u.2) := by ring

lemma abs_dot_mul_l1_of_det_eq_zero (x a u : ℝ × ℝ) (h : det x a = 0) :
    |dot x u| * (|a.1| + |a.2|) = (|x.1| + |x.2|) * |dot a u| := by
  have h1 : |dot x u| * |a.1| = |x.1| * |dot a u| := by
    rw [← abs_mul, ← abs_mul, collinear_dot_fst x a u h]
  have h2 : |dot x u| * |a.2| = |x.2| * |dot a u| := by
    rw [← abs_mul, ← abs_mul, collinear_dot_snd x a u h]
  linarith

/-- If all pairwise determinants vanish on a nonempty finite set `S`, a single vector in `S`
dominates every projection `|dot (v i) u|`. -/
theorem exists_single_dom_of_det_eq_zero {I : Type*} (v : I → ℝ × ℝ) {S : Finset I}
    (hS : S.Nonempty) (hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0) :
    ∃ a ∈ S, ∀ i ∈ S, ∀ u : ℝ × ℝ, |dot (v i) u| ≤ |dot (v a) u| := by
  obtain ⟨a, haS, hmax⟩ := S.exists_max_image (fun x => |(v x).1| + |(v x).2|) hS
  refine ⟨a, haS, fun i hiS u => ?_⟩
  have hnonneg : 0 ≤ |(v a).1| + |(v a).2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases hnonneg.eq_or_lt with hzero | hpos
  · have hi_le : |(v i).1| + |(v i).2| ≤ 0 := (hmax i hiS).trans (le_of_eq hzero.symm)
    have h1 : (v i).1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v i).1, abs_nonneg (v i).2])
    have h2 : (v i).2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (v i).1, abs_nonneg (v i).2])
    simp [dot, h1, h2]
  · have heq := abs_dot_mul_l1_of_det_eq_zero (v i) (v a) u (hdet i hiS a haS)
    have hmul : |dot (v i) u| * (|(v a).1| + |(v a).2|) ≤
        |dot (v a) u| * (|(v a).1| + |(v a).2|) := by
      calc
        |dot (v i) u| * (|(v a).1| + |(v a).2|)
            = (|(v i).1| + |(v i).2|) * |dot (v a) u| := heq
        _ ≤ (|(v a).1| + |(v a).2|) * |dot (v a) u| :=
            mul_le_mul_of_nonneg_right (hmax i hiS) (abs_nonneg _)
        _ = |dot (v a) u| * (|(v a).1| + |(v a).2|) := mul_comm _ _
    exact le_of_mul_le_mul_right hmul hpos

/-- For any nonempty finite set `S` of planar vectors, some pair `a, b ∈ S` dominates every
projection `|dot (v i) u|` by `|dot (v a) u| + |dot (v b) u|`. -/
theorem exists_pair_dom {I : Type*} (v : I → ℝ × ℝ) {S : Finset I} (hS : S.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, ∀ i ∈ S, ∀ u : ℝ × ℝ, |dot (v i) u| ≤ |dot (v a) u| + |dot (v b) u| := by
  by_cases hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0
  · obtain ⟨a, haS, hdom⟩ := exists_single_dom_of_det_eq_zero v hS hdet
    exact ⟨a, haS, a, haS, fun i hiS u => by linarith [hdom i hiS u, abs_nonneg (dot (v a) u)]⟩
  · push_neg at hdet
    obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := hdet
    have hprod : (S ×ˢ S).Nonempty := hS.product hS
    obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
      (S ×ˢ S).exists_max_image (fun p : I × I => |det (v p.1) (v p.2)|) hprod
    obtain ⟨haS, hbS⟩ := mem_product.mp hab
    have hpos : 0 < |det (v a) (v b)| :=
      lt_of_lt_of_le (abs_pos.mpr hne) (hmax (x₀, y₀) (mem_product.mpr ⟨hx₀, hy₀⟩))
    refine ⟨a, haS, b, hbS, fun i hiS u => ?_⟩
    have hib : |det (v i) (v b)| ≤ |det (v a) (v b)| :=
      hmax (i, b) (mem_product.mpr ⟨hiS, hbS⟩)
    have hai : |det (v a) (v i)| ≤ |det (v a) (v b)| :=
      hmax (a, i) (mem_product.mpr ⟨haS, hiS⟩)
    have hmul : |dot (v i) u| * |det (v a) (v b)| ≤
        (|dot (v a) u| + |dot (v b) u|) * |det (v a) (v b)| := by
      calc
        |dot (v i) u| * |det (v a) (v b)|
            = |dot (v i) u * det (v a) (v b)| := (abs_mul _ _).symm
        _ = |det (v i) (v b) * dot (v a) u + det (v a) (v i) * dot (v b) u| := by
            rw [cramer_dot]
        _ ≤ |det (v i) (v b) * dot (v a) u| + |det (v a) (v i) * dot (v b) u| :=
            abs_add_le _ _
        _ = |det (v i) (v b)| * |dot (v a) u| + |det (v a) (v i)| * |dot (v b) u| := by
            rw [abs_mul, abs_mul]
        _ ≤ |det (v a) (v b)| * |dot (v a) u| + |det (v a) (v b)| * |dot (v b) u| :=
            add_le_add (mul_le_mul_of_nonneg_right hib (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hai (abs_nonneg _))
        _ = (|dot (v a) u| + |dot (v b) u|) * |det (v a) (v b)| := by ring
    exact le_of_mul_le_mul_right hmul hpos

/-- `i` is marked within `S` if some direction `u` satisfies `2 * |v j ⋅ u| < |v i ⋅ u|`
for every `j ∈ S` with `j ≠ i`. -/
def MarkedOn {I : Type*} (v : I → ℝ × ℝ) (S : Finset I) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, ∀ j ∈ S, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

/-- Positive-projection variant of `MarkedOn`, also requiring `0 < |v i ⋅ u|`. -/
def MarkedPosOn {I : Type*} (v : I → ℝ × ℝ) (S : Finset I) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, 0 < |dot (v i) u| ∧ ∀ j ∈ S, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

/-- Leave-one-out mark predicate on a full index type `I`. -/
def Marked {I : Type*} (v : I → ℝ × ℝ) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, ∀ j : I, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

/-- Positive-projection leave-one-out mark predicate on a full index type `I`. -/
def MarkedPos {I : Type*} (v : I → ℝ × ℝ) (i : I) : Prop :=
  ∃ u : ℝ × ℝ, 0 < |dot (v i) u| ∧ ∀ j : I, j ≠ i → 2 * |dot (v j) u| < |dot (v i) u|

lemma markedPosOn_imp_markedOn {I : Type*} {v : I → ℝ × ℝ} {S : Finset I} {i : I}
    (h : MarkedPosOn v S i) : MarkedOn v S i :=
  let ⟨u, _, hu⟩ := h; ⟨u, hu⟩

lemma markedPos_imp_marked {I : Type*} {v : I → ℝ × ℝ} {i : I}
    (h : MarkedPos v i) : Marked v i :=
  let ⟨u, _, hu⟩ := h; ⟨u, hu⟩

lemma markedOn_iff_markedPosOn_of_exists_ne {I : Type*} {v : I → ℝ × ℝ} {S : Finset I} {i : I}
    (hne : ∃ j ∈ S, j ≠ i) : MarkedOn v S i ↔ MarkedPosOn v S i := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨j, hjS, hji⟩ := hne
    have hpos : 0 < |dot (v i) u| := by linarith [hu j hjS hji, abs_nonneg (dot (v j) u)]
    exact ⟨u, hpos, hu⟩
  · exact markedPosOn_imp_markedOn

lemma markedPosOn_iff_signed {I : Type*} (v : I → ℝ × ℝ) (S : Finset I) (i : I) :
    MarkedPosOn v S i ↔
      ∃ u : ℝ × ℝ, 0 < dot (v i) u ∧ ∀ j ∈ S, j ≠ i → 2 * |dot (v j) u| < dot (v i) u := by
  constructor
  · rintro ⟨u, hpos, hu⟩
    rcases lt_trichotomy (dot (v i) u) 0 with hneg | hzero | hgt
    · refine ⟨(-u.1, -u.2), ?_, ?_⟩
      · have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        linarith
      · intro j hjS hji
        have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        have h2 : dot (v j) (-u.1, -u.2) = -dot (v j) u := by unfold dot; ring
        rw [h1, h2, abs_neg]
        have habs := hu j hjS hji
        rw [abs_of_neg hneg] at habs
        exact habs
    · simp [hzero] at hpos
    · refine ⟨u, hgt, fun j hjS hji => ?_⟩
      have habs := hu j hjS hji
      rw [abs_of_pos hgt] at habs
      exact habs
  · rintro ⟨u, hpos, hu⟩
    refine ⟨u, by rwa [abs_of_pos hpos], fun j hjS hji => ?_⟩
    rw [abs_of_pos hpos]
    exact hu j hjS hji

lemma markedPos_iff_signed {I : Type*} (v : I → ℝ × ℝ) (i : I) :
    MarkedPos v i ↔
      ∃ u : ℝ × ℝ, 0 < dot (v i) u ∧ ∀ j : I, j ≠ i → 2 * |dot (v j) u| < dot (v i) u := by
  constructor
  · rintro ⟨u, hpos, hu⟩
    rcases lt_trichotomy (dot (v i) u) 0 with hneg | hzero | hgt
    · refine ⟨(-u.1, -u.2), ?_, ?_⟩
      · have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        linarith
      · intro j hji
        have h1 : dot (v i) (-u.1, -u.2) = -dot (v i) u := by unfold dot; ring
        have h2 : dot (v j) (-u.1, -u.2) = -dot (v j) u := by unfold dot; ring
        rw [h1, h2, abs_neg]
        have habs := hu j hji
        rw [abs_of_neg hneg] at habs
        exact habs
    · simp [hzero] at hpos
    · refine ⟨u, hgt, fun j hji => ?_⟩
      have habs := hu j hji
      rw [abs_of_pos hgt] at habs
      exact habs
  · rintro ⟨u, hpos, hu⟩
    refine ⟨u, by rwa [abs_of_pos hpos], fun j hji => ?_⟩
    rw [abs_of_pos hpos]
    exact hu j hji

lemma marked_iff_markedOn_univ {I : Type*} [Fintype I] (v : I → ℝ × ℝ) (i : I) :
    Marked v i ↔ MarkedOn v Finset.univ i := by
  simp [Marked, MarkedOn]

lemma markedPos_iff_markedPosOn_univ {I : Type*} [Fintype I] (v : I → ℝ × ℝ) (i : I) :
    MarkedPos v i ↔ MarkedPosOn v Finset.univ i := by
  simp [MarkedPos, MarkedPosOn]

/-- Collinear (zero-determinant) leave-one-out bound on a `Finset`: at most `1` marked index. -/
theorem card_markedOn_le_one_of_det_eq_zero {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedOn v S)]
    (hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0) :
    (S.filter (MarkedOn v S)).card ≤ 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨a, haS, hdom⟩ := exists_single_dom_of_det_eq_zero v hS hdet
    have hsub : S.filter (MarkedOn v S) ⊆ {a} := by
      intro i hi
      obtain ⟨hiS, u, hu⟩ := mem_filter.mp hi
      rw [mem_singleton]
      by_contra hia
      have h1 : 2 * |dot (v a) u| < |dot (v i) u| := hu a haS (Ne.symm hia)
      have h2 : |dot (v i) u| ≤ |dot (v a) u| := hdom i hiS u
      linarith [abs_nonneg (dot (v a) u)]
    exact (card_le_card hsub).trans (by simp)

/-- Deterministic 2D leave-one-out mark bound on any finite set `S` (including empty and
singleton): at most `2` indices in `S` are marked. -/
theorem card_markedOn_le_two {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedOn v S)] :
    (S.filter (MarkedOn v S)).card ≤ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · obtain ⟨a, haS, b, hbS, hdom⟩ := exists_pair_dom v hS
    have hsub : S.filter (MarkedOn v S) ⊆ {a, b} := by
      intro i hi
      obtain ⟨hiS, u, hu⟩ := mem_filter.mp hi
      rw [mem_insert, mem_singleton]
      by_contra hnot
      push_neg at hnot
      have h1 : 2 * |dot (v a) u| < |dot (v i) u| := hu a haS (Ne.symm hnot.1)
      have h2 : 2 * |dot (v b) u| < |dot (v i) u| := hu b hbS (Ne.symm hnot.2)
      have h3 : |dot (v i) u| ≤ |dot (v a) u| + |dot (v b) u| := hdom i hiS u
      linarith
    exact (card_le_card hsub).trans card_le_two

/-- Positive-projection collinear bound on a `Finset`: at most `1` marked index. -/
theorem card_markedPosOn_le_one_of_det_eq_zero {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedPosOn v S)]
    (hdet : ∀ x ∈ S, ∀ y ∈ S, det (v x) (v y) = 0) :
    (S.filter (MarkedPosOn v S)).card ≤ 1 := by
  classical
  have hsub : S.filter (MarkedPosOn v S) ⊆ S.filter (MarkedOn v S) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPosOn_imp_markedOn hm⟩
  exact (card_le_card hsub).trans (card_markedOn_le_one_of_det_eq_zero v S hdet)

/-- Positive-projection 2D leave-one-out bound on a `Finset`: at most `2` marked indices. -/
theorem card_markedPosOn_le_two {I : Type*} (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (MarkedPosOn v S)] :
    (S.filter (MarkedPosOn v S)).card ≤ 2 := by
  classical
  have hsub : S.filter (MarkedPosOn v S) ⊆ S.filter (MarkedOn v S) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPosOn_imp_markedOn hm⟩
  exact (card_le_card hsub).trans (card_markedOn_le_two v S)

/-- Collinear leave-one-out bound on a `Fintype I`: at most `1` marked index. -/
theorem card_marked_le_one_of_det_eq_zero {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (Marked v)]
    (hdet : ∀ x y : I, det (v x) (v y) = 0) :
    (Finset.univ.filter (Marked v)).card ≤ 1 := by
  classical
  have heq : Finset.univ.filter (Marked v) = Finset.univ.filter (MarkedOn v Finset.univ) := by
    ext i
    simp [marked_iff_markedOn_univ]
  rw [heq]
  exact card_markedOn_le_one_of_det_eq_zero v Finset.univ (fun x _ y _ => hdet x y)

/-- Deterministic 2D leave-one-out mark bound on any `Fintype I` (including empty and
singleton): at most `2` indices are marked. -/
theorem card_marked_le_two {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (Marked v)] :
    (Finset.univ.filter (Marked v)).card ≤ 2 := by
  classical
  have heq : Finset.univ.filter (Marked v) = Finset.univ.filter (MarkedOn v Finset.univ) := by
    ext i
    simp [marked_iff_markedOn_univ]
  rw [heq]
  exact card_markedOn_le_two v Finset.univ

/-- Positive-projection collinear bound on a `Fintype I`: at most `1` marked index. -/
theorem card_markedPos_le_one_of_det_eq_zero {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (MarkedPos v)]
    (hdet : ∀ x y : I, det (v x) (v y) = 0) :
    (Finset.univ.filter (MarkedPos v)).card ≤ 1 := by
  classical
  have hsub : Finset.univ.filter (MarkedPos v) ⊆ Finset.univ.filter (Marked v) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPos_imp_marked hm⟩
  exact (card_le_card hsub).trans (card_marked_le_one_of_det_eq_zero v hdet)

/-- Positive-projection 2D leave-one-out bound on a `Fintype I`: at most `2` marked indices. -/
theorem card_markedPos_le_two {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    [DecidablePred (MarkedPos v)] :
    (Finset.univ.filter (MarkedPos v)).card ≤ 2 := by
  classical
  have hsub : Finset.univ.filter (MarkedPos v) ⊆ Finset.univ.filter (Marked v) := by
    intro i hi
    obtain ⟨hiS, hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, markedPos_imp_marked hm⟩
  exact (card_le_card hsub).trans (card_marked_le_two v)

/-! ## Deterministic Clipped-Energy Analog (`sprint/repeated.md` (4)) -/

/-- Pointwise clipped-energy comparison with `ℝ` division (`x / 0 = 0`):
if `0 ≤ a ≤ c * b` with `0 ≤ b` and `0 ≤ c`, then `a / b ≤ (c + 1) * (a / (b + a))`. -/
lemma div_le_mul_div_add_of_le_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ c * b) : a / b ≤ (c + 1) * (a / (b + a)) := by
  rcases hb.eq_or_lt with rfl | hbpos
  · simp only [div_zero]
    exact mul_nonneg (by linarith) (div_nonneg ha (by linarith))
  · have hsum : 0 < b + a := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hbpos hsum]
    have hba : b + a ≤ (c + 1) * b := by linarith
    calc
      a * (b + a) ≤ a * ((c + 1) * b) := mul_le_mul_of_nonneg_left hba ha
      _ = (c + 1) * a * b := by ring

/-- General deterministic clipped-energy bound on a `Finset`: summing `(f i) ^ 2 / D_i`
over indices `i ∈ S` with `(f i) ^ 2 ≤ c * D_i` (where `D_i = ∑ j ∈ S.erase i, (f j) ^ 2`)
gives at most `c + 1`. -/
theorem clipped_energy_sum_le_of_nonneg {I : Type*} [DecidableEq I] (f : I → ℝ) (S : Finset I)
    {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ c * ∑ j ∈ S.erase i, (f j) ^ 2),
      (f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2) ≤ c + 1 := by
  let T : ℝ := ∑ j ∈ S, (f j) ^ 2
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  calc
    ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ c * ∑ j ∈ S.erase i, (f j) ^ 2),
        (f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2)
      ≤ ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ c * ∑ j ∈ S.erase i, (f j) ^ 2),
          (c + 1) * ((f i) ^ 2 / T) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hiS, hclip⟩ := mem_filter.mp hi
        have hD : 0 ≤ ∑ j ∈ S.erase i, (f j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have hadd : ∑ j ∈ S.erase i, (f j) ^ 2 + (f i) ^ 2 = T :=
          sum_erase_add S (fun j => (f j) ^ 2) hiS
        simpa only [hadd] using div_le_mul_div_add_of_le_mul (sq_nonneg (f i)) hD hc hclip
    _ ≤ ∑ i ∈ S, (c + 1) * ((f i) ^ 2 / T) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => ?_)
        exact mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) hT)
    _ = (c + 1) * (T / T) := by
        rw [← mul_sum]
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul]
    _ ≤ c + 1 := by
        rcases hT.eq_or_lt with hzero | hpos
        · rw [← hzero, div_zero, mul_zero]
          linarith
        · rw [div_self (ne_of_gt hpos), mul_one]

/-- Deterministic clipped-energy bound (`c = 4`, upper bound `5`) on any `Finset S`. -/
theorem clipped_energy_sum_le_five {I : Type*} [DecidableEq I] (f : I → ℝ) (S : Finset I) :
    ∑ i ∈ S.filter (fun i => (f i) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (f j) ^ 2),
      (f i) ^ 2 / (∑ j ∈ S.erase i, (f j) ^ 2) ≤ 5 := by
  have h := clipped_energy_sum_le_of_nonneg f S (c := 4) (by linarith)
  linarith

/-- Deterministic clipped-energy bound (`c = 4`, upper bound `5`) on a `Fintype I`. -/
theorem clipped_energy_univ_le_five {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => (f i) ^ 2 ≤ 4 * ∑ j ∈ Finset.univ.erase i, (f j) ^ 2),
      (f i) ^ 2 / (∑ j ∈ Finset.univ.erase i, (f j) ^ 2) ≤ 5 :=
  clipped_energy_sum_le_five f Finset.univ

/-- Any unmarked (light) index `i ∈ S` satisfies the factor-`4` clipped-energy condition along
every direction `u : ℝ × ℝ`. -/
lemma sq_dot_le_four_mul_erase_of_not_markedPosOn {I : Type*} [DecidableEq I]
    (v : I → ℝ × ℝ) (S : Finset I) {i : I}
    (hlight : ¬ MarkedPosOn v S i) (u : ℝ × ℝ) :
    (dot (v i) u) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (dot (v j) u) ^ 2 := by
  unfold MarkedPosOn at hlight
  push_neg at hlight
  rcases (abs_nonneg (dot (v i) u)).eq_or_lt with hzero | hpos
  · have hdot : dot (v i) u = 0 := abs_eq_zero.mp hzero.symm
    rw [hdot]
    have hsum : 0 ≤ ∑ j ∈ S.erase i, (dot (v j) u) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · obtain ⟨j, hjS, hji, hle⟩ := hlight u hpos
    have hsq : (dot (v i) u) ^ 2 ≤ 4 * (dot (v j) u) ^ 2 := by
      have h1 : |dot (v i) u| ^ 2 ≤ (2 * |dot (v j) u|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hle 2
      have h2 : (dot (v i) u) ^ 2 ≤ 2 ^ 2 * (dot (v j) u) ^ 2 := by
        simpa [sq_abs, mul_pow] using h1
      linarith
    have hmem : j ∈ S.erase i := mem_erase.mpr ⟨hji, hjS⟩
    have hsingle : (dot (v j) u) ^ 2 ≤ ∑ k ∈ S.erase i, (dot (v k) u) ^ 2 :=
      single_le_sum (fun k _ => sq_nonneg (dot (v k) u)) hmem
    linarith

/-- Leave-one-out energy summed over all light (unmarked under `MarkedPosOn`) indices in `S`
along any direction `u` is at most `5`. -/
theorem light_energy_sum_le_five {I : Type*} [DecidableEq I] (v : I → ℝ × ℝ) (S : Finset I)
    [DecidablePred (fun i => ¬ MarkedPosOn v S i)] (u : ℝ × ℝ) :
    ∑ i ∈ S.filter (fun i => ¬ MarkedPosOn v S i),
      (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  have hsub : S.filter (fun i => ¬ MarkedPosOn v S i) ⊆
      S.filter (fun i => (dot (v i) u) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (dot (v j) u) ^ 2) := by
    intro i hi
    obtain ⟨hiS, hlight⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, sq_dot_le_four_mul_erase_of_not_markedPosOn v S hlight u⟩
  calc
    ∑ i ∈ S.filter (fun i => ¬ MarkedPosOn v S i),
        (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2)
      ≤ ∑ i ∈ S.filter (fun i => (dot (v i) u) ^ 2 ≤ 4 * ∑ j ∈ S.erase i, (dot (v j) u) ^ 2),
          (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        exact div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 5 := clipped_energy_sum_le_five (fun i => dot (v i) u) S

/-- Leave-one-out energy summed over all light (unmarked under `MarkedPos`) indices in a
`Fintype I` along any direction `u` is at most `5`. -/
theorem light_energy_univ_le_five {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ × ℝ)
    [DecidablePred (fun i => ¬ MarkedPos v i)] (u : ℝ × ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ MarkedPos v i),
      (dot (v i) u) ^ 2 / (∑ j ∈ Finset.univ.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  classical
  have heq : Finset.univ.filter (fun i => ¬ MarkedPos v i) =
      Finset.univ.filter (fun i => ¬ MarkedPosOn v Finset.univ i) := by
    ext i
    simp [markedPos_iff_markedPosOn_univ]
  rw [heq]
  exact light_energy_sum_le_five v Finset.univ u

/-- Leave-one-out energy summed over all unmarked (under `MarkedOn`) indices in `S` along any
direction `u` is at most `5`. -/
theorem light_energy_sum_of_not_markedOn_le_five {I : Type*} [DecidableEq I] (v : I → ℝ × ℝ)
    (S : Finset I) [DecidablePred (fun i => ¬ MarkedOn v S i)] (u : ℝ × ℝ) :
    ∑ i ∈ S.filter (fun i => ¬ MarkedOn v S i),
      (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  classical
  have hsub : S.filter (fun i => ¬ MarkedOn v S i) ⊆ S.filter (fun i => ¬ MarkedPosOn v S i) := by
    intro i hi
    obtain ⟨hiS, hnot⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiS, fun hpos => hnot (markedPosOn_imp_markedOn hpos)⟩
  calc
    ∑ i ∈ S.filter (fun i => ¬ MarkedOn v S i),
        (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2)
      ≤ ∑ i ∈ S.filter (fun i => ¬ MarkedPosOn v S i),
          (dot (v i) u) ^ 2 / (∑ j ∈ S.erase i, (dot (v j) u) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
        exact div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 5 := light_energy_sum_le_five v S u

/-- Leave-one-out energy summed over all unmarked (under `Marked`) indices in a `Fintype I`
along any direction `u` is at most `5`. -/
theorem light_energy_univ_of_not_marked_le_five {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ × ℝ) [DecidablePred (fun i => ¬ Marked v i)] (u : ℝ × ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ Marked v i),
      (dot (v i) u) ^ 2 / (∑ j ∈ Finset.univ.erase i, (dot (v j) u) ^ 2) ≤ 5 := by
  classical
  have heq : Finset.univ.filter (fun i => ¬ Marked v i) =
      Finset.univ.filter (fun i => ¬ MarkedOn v Finset.univ i) := by
    ext i
    simp [marked_iff_markedOn_univ]
  rw [heq]
  exact light_energy_sum_of_not_markedOn_le_five v Finset.univ u

end PlaneMarks

end UnitPlaneMarks

-- ===== SignDirections.lean =====
/-!
# Finite Sign Projections, Paley-Zygmund, and Balanced Sign Directions

Formalizes the elementary finite-sum sign-projection estimates underlying
`sprint/balanced.md` ("Using the same public rows for every coordinate"), using
only finite sums and no probability-theory imports:

1. **Double-sum identity and finite Cauchy-Schwarz**:
   `∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 = 2 * #s * ∑ x ∈ s, (f x) ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2`,
   yielding both `(∑ x ∈ s, f x) ^ 2 ≤ #s * ∑ x ∈ s, (f x) ^ 2` and the centered
   variance identity `∑ i, ∑ j, (v i - v j) ^ 2 = 2 * |I| * ∑ i, (v i - mean v) ^ 2`.

2. **Elementary finite Paley-Zygmund inequalities**:
   for `Z : Ω → ℝ`, `U ≥ 0`, `E[Z²] ≥ U`, and `E[Z⁴] ≤ C * U²`, the good event
   `4 * Z² ≥ U` has cardinality at least `(3 / 16) * #S` when `C = 3` and at least
   `(3 / 64) * #S` when `C = 12` (with general threshold `θ ∈ [0, 1]` and constant `C`).

3. **Independent uniform sign projections (Rademacher sums)**:
   for any finite index type `I` and real weights `d : I → ℝ` with uniform independent
   signs `ε : I → Bool` (`sign b = ±1`),
   - `E[(∑ i, sign (ε i) * d i) ^ 2] = ∑ i, (d i) ^ 2`,
   - `E[(∑ i, sign (ε i) * d i) ^ 4] = 3 * (∑ i, (d i) ^ 2) ^ 2 - 2 * ∑ i, (d i) ^ 4 ≤ 3 * (∑ i, (d i) ^ 2) ^ 2`,
   - at least `3 / 16` of all sign vectors satisfy `∑ i, (d i) ^ 2 ≤ 4 * (∑ i, sign (ε i) * d i) ^ 2`.

4. **Pairing squared-difference bound**:
   for any partition into pairs `e : Fin m ⊕ Fin m ≃ I` and any real shift `c`
   (in particular `c = mean v`),
   `∑ k, (v (e (inl k)) - v (e (inr k))) ^ 2 ≤ 2 * ∑ i, (v i - c) ^ 2`.

5. **Uniform balanced sign projections**:
   on `I` with `Fintype.card I = 2 * m`, over the `Finset` `balancedSigns m` of sign vectors
   with `m` entries equal to `+1` and `m` entries equal to `-1`:
   - random perfect matching with independent opposite signs per pair has uniform law on
     `balancedSigns m`,
   - for `0 < m`, `E[(σ · g) ^ 2] = (2m / (2m - 1)) * ∑ i, (g i - mean g) ^ 2 ≥ ∑ i, (g i - mean g) ^ 2`,
   - `E[(σ · g) ^ 4] ≤ 12 * (∑ i, (g i - mean g) ^ 2) ^ 2`,
   - at least `3 / 64` of balanced sign vectors satisfy
     `∑ i, (g i - mean g) ^ 2 ≤ 4 * (σ · g) ^ 2`,
   - among `J` independent balanced sign vectors, the fraction where none works is at most
     `(61 / 64) ^ J`.
-/

noncomputable section UnitSignDirections

namespace SignDirections

open Finset

/-! ### Core definitions -/

/-- Real `±1` sign associated to a Boolean. -/
def sign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Signed weighted sum over a finite subset `s`. -/
def signSum {I : Type*} (s : Finset I) (d : I → ℝ) (ε : I → Bool) : ℝ :=
  ∑ i ∈ s, sign (ε i) * d i

/-- Full Rademacher sum `∑ i : I, sign (ε i) * d i`. -/
def rademacher {I : Type*} [Fintype I] (d : I → ℝ) (ε : I → Bool) : ℝ :=
  ∑ i : I, sign (ε i) * d i

/-- Uniform average of a real-valued function over a finite set `S`. -/
def finsetAvg {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ ω ∈ S, f ω) / (S.card : ℝ)

/-- Uniform average of a real-valued function over a finite type `Ω`. -/
def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  finsetAvg Finset.univ f

/-- Arithmetic mean of `v : I → ℝ`. -/
def mean {I : Type*} [Fintype I] (v : I → ℝ) : ℝ :=
  avg v

/-- Balanced sign vectors on `I` having exactly `m` entries equal to `true` (`+1`). -/
def balancedSigns (I : Type*) [Fintype I] [DecidableEq I] (m : ℕ) : Finset (I → Bool) :=
  Finset.univ.filter fun σ : I → Bool => (Finset.univ.filter fun i : I => σ i = true).card = m

/-- Balanced sign vector obtained by applying a permutation `π` to a reference pairing `e₀`
and orienting each pair oppositely according to `ε`. -/
def pairedSign {I : Type*} {m : ℕ} (e₀ : Fin m ⊕ Fin m ≃ I)
    (π : Equiv.Perm I) (ε : Fin m → Bool) (i : I) : Bool :=
  match e₀.symm (π.symm i) with
  | Sum.inl k => ε k
  | Sum.inr k => !(ε k)

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

lemma sign_sq (b : Bool) : (sign b) ^ 2 = 1 := by
  cases b <;> simp [sign]

lemma sign_pow_four (b : Bool) : (sign b) ^ 4 = 1 := by
  cases b
  · norm_num [sign]
  · simp [sign]

/-! ### Double-sum identity and finite Cauchy-Schwarz -/

/-- Exact expansion of the pairwise squared-difference sum on a `Finset`. -/
theorem sum_sq_sub_eq_two_mul {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2 := by
  have hexp :
      ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        ∑ x ∈ s, ∑ y ∈ s, ((f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hexp]
  have hsplit :
      ∑ x ∈ s, ∑ y ∈ s, ((f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2) =
        (∑ x ∈ s, ∑ _y ∈ s, (f x) ^ 2) -
          2 * (∑ x ∈ s, ∑ y ∈ s, f x * f y) +
          (∑ _x ∈ s, ∑ y ∈ s, (f y) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have h1 : ∑ x ∈ s, ∑ _y ∈ s, (f x) ^ 2 = (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
    simp [Finset.sum_const, Finset.mul_sum]
  have h2 : ∑ x ∈ s, ∑ y ∈ s, f x * f y = (∑ x ∈ s, f x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  have h3 : ∑ _x ∈ s, ∑ y ∈ s, (f y) ^ 2 = (s.card : ℝ) * ∑ y ∈ s, (f y) ^ 2 := by
    simp [Finset.sum_const]
  rw [h1, h2, h3]
  ring

/-- Elementary finite Cauchy-Schwarz inequality `(∑ f)² ≤ |s| * ∑ f²`. -/
theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [sum_sq_sub_eq_two_mul s f]

/-- Centered coordinates sum to zero on any nonempty finite index type. -/
theorem sum_sub_mean_eq_zero {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) :
    ∑ i : I, (v i - mean v) = 0 := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mean, avg, finsetAvg]
  field_simp [hcard]
  ring

/-- Double-sum squared-difference identity in terms of centered coordinates. -/
theorem sum_sq_sub_eq_two_mul_centered {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) :
    ∑ i : I, ∑ j : I, (v i - v j) ^ 2 =
      2 * (Fintype.card I : ℝ) * ∑ i : I, (v i - mean v) ^ 2 := by
  have hshift :
      ∑ i : I, ∑ j : I, (v i - v j) ^ 2 =
        ∑ i : I, ∑ j : I, ((v i - mean v) - (v j - mean v)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hshift, sum_sq_sub_eq_two_mul, sum_sub_mean_eq_zero]
  simp

/-! ### Elementary finite Paley-Zygmund inequalities -/

/-- General finite-sum Paley-Zygmund lower bound for nonnegative squares `Z²`. -/
theorem paley_zygmund_sum {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U θ C : ℝ)
    [DecidablePred fun ω => θ * U ≤ (Z ω) ^ 2]
    (hU : 0 ≤ U) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : (1 - θ) ^ 2 ≤ C)
    (h2 : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2)
    (h4 : ∑ ω ∈ S, (Z ω) ^ 4 ≤ C * (S.card : ℝ) * U ^ 2) :
    (1 - θ) ^ 2 * (S.card : ℝ) ≤
      C * ((S.filter fun ω => θ * U ≤ (Z ω) ^ 2).card : ℝ) := by
  set G := S.filter fun ω => θ * U ≤ (Z ω) ^ 2
  set B := S.filter fun ω => ¬ (θ * U ≤ (Z ω) ^ 2)
  by_cases hU0 : U = 0
  · subst hU0
    have hGS : G = S := by
      ext ω
      simp only [G, Finset.mem_filter, mul_zero, and_iff_left_iff_imp]
      intro _
      exact sq_nonneg (Z ω)
    rw [hGS]
    have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right hC hSnn
  · have hUpos : 0 < U := lt_of_le_of_ne hU (Ne.symm hU0)
    by_cases hS0 : S.card = 0
    · have hG0 : G.card = 0 := Nat.eq_zero_of_le_zero <|
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hS0
      simp [hS0, hG0]
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
      have hsplit :
          ∑ ω ∈ G, (Z ω) ^ 2 + ∑ ω ∈ B, (Z ω) ^ 2 = ∑ ω ∈ S, (Z ω) ^ 2 :=
        Finset.sum_filter_add_sum_filter_not S (fun ω => θ * U ≤ (Z ω) ^ 2) (fun ω => (Z ω) ^ 2)
      have hB_le : ∑ ω ∈ B, (Z ω) ^ 2 ≤ (S.card : ℝ) * (θ * U) := by
        have h1 : ∑ ω ∈ B, (Z ω) ^ 2 ≤ ∑ _ω ∈ B, (θ * U) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hnot : ¬ (θ * U ≤ (Z ω) ^ 2) := (Finset.mem_filter.mp hω).2
          linarith
        have hBcard : (B.card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        calc
          ∑ ω ∈ B, (Z ω) ^ 2 ≤ (B.card : ℝ) * (θ * U) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using h1
          _ ≤ (S.card : ℝ) * (θ * U) :=
            mul_le_mul_of_nonneg_right hBcard (mul_nonneg hθ0 hU)
      have hG_ge : (1 - θ) * (S.card : ℝ) * U ≤ ∑ ω ∈ G, (Z ω) ^ 2 := by
        linarith
      have hG_lhs_nn : 0 ≤ (1 - θ) * (S.card : ℝ) * U :=
        mul_nonneg (mul_nonneg (by linarith) (le_of_lt hSpos)) hU
      have hsq : ((1 - θ) * (S.card : ℝ) * U) ^ 2 ≤ (∑ ω ∈ G, (Z ω) ^ 2) ^ 2 := by
        nlinarith
      have hcs : (∑ ω ∈ G, (Z ω) ^ 2) ^ 2 ≤ (G.card : ℝ) * ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 :=
        sq_sum_le_card_mul_sum_sq G (fun ω => (Z ω) ^ 2)
      have hG4_le : ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 ≤ ∑ ω ∈ S, (Z ω) ^ 4 := by
        have hpow : ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 = ∑ ω ∈ G, (Z ω) ^ 4 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          ring
        rw [hpow]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ =>
          by positivity
      have hcomb :
          ((1 - θ) ^ 2 * (S.card : ℝ)) * ((S.card : ℝ) * U ^ 2) ≤
            (C * (G.card : ℝ)) * ((S.card : ℝ) * U ^ 2) := by
        have hGnn : (0 : ℝ) ≤ (G.card : ℝ) := Nat.cast_nonneg _
        have h1 : (G.card : ℝ) * ∑ ω ∈ G, ((Z ω) ^ 2) ^ 2 ≤
            (G.card : ℝ) * (C * (S.card : ℝ) * U ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hG4_le h4) hGnn
        nlinarith
      have hfac : 0 < (S.card : ℝ) * U ^ 2 := mul_pos hSpos (sq_pos_of_pos hUpos)
      exact le_of_mul_le_mul_right hcomb hfac

/-- Paley-Zygmund `3/16` cardinality bound in raw-sum form (`C = 3`, threshold `4 Z² ≥ U`). -/
theorem paley_zygmund_three_sixteenths_sum {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2)
    (h4 : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 3 * (S.card : ℝ) * U ^ 2) :
    3 * S.card ≤ 16 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  classical
  have hpz := paley_zygmund_sum S Z U (1 / 4 : ℝ) 3 hU (by norm_num) (by norm_num)
    (by norm_num) h2 h4
  have hfilt :
      (S.filter fun ω => (1 / 4 : ℝ) * U ≤ (Z ω) ^ 2) =
        (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2) := by
    ext ω
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor <;> intro h <;> linarith
  rw [hfilt] at hpz
  have hreal : (3 : ℝ) * (S.card : ℝ) ≤
      (16 : ℝ) * ((S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- Paley-Zygmund `3/64` cardinality bound in raw-sum form (`C = 12`, threshold `4 Z² ≥ U`). -/
theorem paley_zygmund_three_sixtyfourths_sum {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2)
    (h4 : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 12 * (S.card : ℝ) * U ^ 2) :
    3 * S.card ≤ 64 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  classical
  have hpz := paley_zygmund_sum S Z U (1 / 4 : ℝ) 12 hU (by norm_num) (by norm_num)
    (by norm_num) h2 h4
  have hfilt :
      (S.filter fun ω => (1 / 4 : ℝ) * U ≤ (Z ω) ^ 2) =
        (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2) := by
    ext ω
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor <;> intro h <;> linarith
  rw [hfilt] at hpz
  have hreal : (3 : ℝ) * (S.card : ℝ) ≤
      (64 : ℝ) * ((S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- Paley-Zygmund `3/16` cardinality bound from `finsetAvg` moment hypotheses. -/
theorem paley_zygmund_three_sixteenths_finset {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hS : S.Nonempty) (hU : 0 ≤ U)
    (h2 : U ≤ finsetAvg S fun ω => (Z ω) ^ 2)
    (h4 : finsetAvg S (fun ω => (Z ω) ^ 4) ≤ 3 * U ^ 2) :
    3 * S.card ≤ 16 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h2' : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2 := by
    unfold finsetAvg at h2
    have hmul := (le_div_iff₀ hSpos).mp h2
    linarith
  have h4' : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 3 * (S.card : ℝ) * U ^ 2 := by
    unfold finsetAvg at h4
    have hmul := (div_le_iff₀ hSpos).mp h4
    linarith
  exact paley_zygmund_three_sixteenths_sum S Z U hU h2' h4'

/-- Paley-Zygmund `3/64` cardinality bound from `finsetAvg` moment hypotheses. -/
theorem paley_zygmund_three_sixtyfourths_finset {Ω : Type*} (S : Finset Ω) (Z : Ω → ℝ) (U : ℝ)
    [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hS : S.Nonempty) (hU : 0 ≤ U)
    (h2 : U ≤ finsetAvg S fun ω => (Z ω) ^ 2)
    (h4 : finsetAvg S (fun ω => (Z ω) ^ 4) ≤ 12 * U ^ 2) :
    3 * S.card ≤ 64 * (S.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h2' : (S.card : ℝ) * U ≤ ∑ ω ∈ S, (Z ω) ^ 2 := by
    unfold finsetAvg at h2
    have hmul := (le_div_iff₀ hSpos).mp h2
    linarith
  have h4' : ∑ ω ∈ S, (Z ω) ^ 4 ≤ 12 * (S.card : ℝ) * U ^ 2 := by
    unfold finsetAvg at h4
    have hmul := (div_le_iff₀ hSpos).mp h4
    linarith
  exact paley_zygmund_three_sixtyfourths_sum S Z U hU h2' h4'

/-- Paley-Zygmund `3/16` cardinality bound on a nonempty finite type `Ω`. -/
theorem paley_zygmund_three_sixteenths {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) (U : ℝ) [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : U ≤ avg fun ω => (Z ω) ^ 2)
    (h4 : avg (fun ω => (Z ω) ^ 4) ≤ 3 * U ^ 2) :
    3 * Fintype.card Ω ≤ 16 * (Finset.univ.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  simpa [Finset.card_univ] using
    paley_zygmund_three_sixteenths_finset Finset.univ Z U Finset.univ_nonempty hU h2 h4

/-- Paley-Zygmund `3/64` cardinality bound on a nonempty finite type `Ω`. -/
theorem paley_zygmund_three_sixtyfourths {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) (U : ℝ) [DecidablePred fun ω => U ≤ 4 * (Z ω) ^ 2]
    (hU : 0 ≤ U)
    (h2 : U ≤ avg fun ω => (Z ω) ^ 2)
    (h4 : avg (fun ω => (Z ω) ^ 4) ≤ 12 * U ^ 2) :
    3 * Fintype.card Ω ≤ 64 * (Finset.univ.filter fun ω => U ≤ 4 * (Z ω) ^ 2).card := by
  simpa [Finset.card_univ] using
    paley_zygmund_three_sixtyfourths_finset Finset.univ Z U Finset.univ_nonempty hU h2 h4

/-! ### Independent uniform sign projections (Rademacher moments) -/

private def flipAt {I : Type*} [DecidableEq I] (i : I) (ε : I → Bool) : I → Bool :=
  Function.update ε i (!(ε i))

private lemma flipAt_involutive {I : Type*} [DecidableEq I] (i : I) :
    Function.Involutive (flipAt i) := by
  intro ε
  ext j
  by_cases hj : j = i
  · subst hj
    simp [flipAt]
  · simp [flipAt, hj]

private lemma sum_flipAt {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    (F : (I → Bool) → ℝ) :
    ∑ ε : I → Bool, F (flipAt i ε) = ∑ ε : I → Bool, F ε :=
  Fintype.sum_equiv (flipAt_involutive i).toPerm (fun ε => F (flipAt i ε)) F fun _ => rfl

private lemma signSum_flipAt_of_notMem {I : Type*} [DecidableEq I] {s : Finset I} {i : I}
    (hi : i ∉ s) (d : I → ℝ) (ε : I → Bool) :
    signSum s d (flipAt i ε) = signSum s d ε := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [flipAt, hji]

private lemma card_sign_vecs {I : Type*} [Fintype I] [DecidableEq I] :
    (Fintype.card (I → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card I := by
  simp

/-- Exact 2nd moment (raw sum) of a Rademacher sum over `s : Finset I`. -/
theorem sum_sq_signSum {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (d : I → ℝ) :
    ∑ ε : I → Bool, (signSum s d ε) ^ 2 =
      (2 : ℝ) ^ Fintype.card I * ∑ i ∈ s, (d i) ^ 2 := by
  induction s using Finset.induction with
  | empty =>
    simp [signSum]
  | @insert a s ha ih =>
    have hstep : ∀ ε : I → Bool,
        signSum (insert a s) d ε = sign (ε a) * d a + signSum s d ε := fun ε => by
      simp [signSum, Finset.sum_insert ha]
    have hflip : ∀ ε : I → Bool,
        signSum (insert a s) d (flipAt a ε) = -(sign (ε a) * d a) + signSum s d ε := fun ε => by
      rw [hstep, signSum_flipAt_of_notMem ha]
      simp [flipAt, sign_not]
    have h2 : 2 * ∑ ε : I → Bool, (signSum (insert a s) d ε) ^ 2 =
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 2 +
          (signSum (insert a s) d (flipAt a ε)) ^ 2) := by
      rw [Finset.sum_add_distrib, sum_flipAt a (fun ε => (signSum (insert a s) d ε) ^ 2)]
      ring
    have hpair : ∀ ε : I → Bool,
        (signSum (insert a s) d ε) ^ 2 + (signSum (insert a s) d (flipAt a ε)) ^ 2 =
          2 * (d a) ^ 2 + 2 * (signSum s d ε) ^ 2 := fun ε => by
      rw [hstep, hflip]
      have hsq : (sign (ε a)) ^ 2 = 1 := sign_sq (ε a)
      linear_combination 2 * (d a) ^ 2 * hsq
    have hsum :
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 2 +
          (signSum (insert a s) d (flipAt a ε)) ^ 2) =
        2 * ((2 : ℝ) ^ Fintype.card I * (d a) ^ 2) +
          2 * ∑ ε : I → Bool, (signSum s d ε) ^ 2 := by
      simp_rw [hpair]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_sign_vecs, ← Finset.mul_sum]
      ring
    rw [Finset.sum_insert ha]
    linarith

/-- Exact 4th moment (raw sum) of a Rademacher sum over `s : Finset I`. -/
theorem sum_pow_four_signSum {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (d : I → ℝ) :
    ∑ ε : I → Bool, (signSum s d ε) ^ 4 =
      (2 : ℝ) ^ Fintype.card I *
        (3 * (∑ i ∈ s, (d i) ^ 2) ^ 2 - 2 * ∑ i ∈ s, (d i) ^ 4) := by
  induction s using Finset.induction with
  | empty =>
    simp [signSum]
  | @insert a s ha ih =>
    have hstep : ∀ ε : I → Bool,
        signSum (insert a s) d ε = sign (ε a) * d a + signSum s d ε := fun ε => by
      simp [signSum, Finset.sum_insert ha]
    have hflip : ∀ ε : I → Bool,
        signSum (insert a s) d (flipAt a ε) = -(sign (ε a) * d a) + signSum s d ε := fun ε => by
      rw [hstep, signSum_flipAt_of_notMem ha]
      simp [flipAt, sign_not]
    have h2 : 2 * ∑ ε : I → Bool, (signSum (insert a s) d ε) ^ 4 =
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 4 +
          (signSum (insert a s) d (flipAt a ε)) ^ 4) := by
      rw [Finset.sum_add_distrib, sum_flipAt a (fun ε => (signSum (insert a s) d ε) ^ 4)]
      ring
    have hpair : ∀ ε : I → Bool,
        (signSum (insert a s) d ε) ^ 4 + (signSum (insert a s) d (flipAt a ε)) ^ 4 =
          2 * (d a) ^ 4 + 12 * (d a) ^ 2 * (signSum s d ε) ^ 2 +
            2 * (signSum s d ε) ^ 4 := fun ε => by
      rw [hstep, hflip]
      have hsq : (sign (ε a)) ^ 2 = 1 := sign_sq (ε a)
      have hq : (sign (ε a)) ^ 4 = 1 := sign_pow_four (ε a)
      linear_combination
        2 * (d a) ^ 4 * hq + 12 * (d a) ^ 2 * (signSum s d ε) ^ 2 * hsq
    have hsum :
        ∑ ε : I → Bool, ((signSum (insert a s) d ε) ^ 4 +
          (signSum (insert a s) d (flipAt a ε)) ^ 4) =
        2 * ((2 : ℝ) ^ Fintype.card I * (d a) ^ 4) +
          12 * (d a) ^ 2 * ∑ ε : I → Bool, (signSum s d ε) ^ 2 +
          2 * ∑ ε : I → Bool, (signSum s d ε) ^ 4 := by
      simp_rw [hpair]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_sign_vecs, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have h2s := sum_sq_signSum s d
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

/-- Khintchine-4 upper bound (raw sum) for a Rademacher sum over `s : Finset I`. -/
theorem sum_pow_four_signSum_le {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (d : I → ℝ) :
    ∑ ε : I → Bool, (signSum s d ε) ^ 4 ≤
      (2 : ℝ) ^ Fintype.card I * (3 * (∑ i ∈ s, (d i) ^ 2) ^ 2) := by
  rw [sum_pow_four_signSum]
  have h4nn : 0 ≤ ∑ i ∈ s, (d i) ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card I := by positivity
  nlinarith

/-- Uniform expectation of `(∑ i, ε_i d_i)²` equals `∑ i, d_i²`. -/
theorem avg_sq_rademacher {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ) :
    avg (fun ε : I → Bool => (rademacher d ε) ^ 2) = ∑ i : I, (d i) ^ 2 := by
  unfold avg finsetAvg
  rw [Finset.card_univ, card_sign_vecs]
  have hsum : ∑ ε : I → Bool, (rademacher d ε) ^ 2 =
      (2 : ℝ) ^ Fintype.card I * ∑ i : I, (d i) ^ 2 := by
    simpa [rademacher, signSum] using sum_sq_signSum (Finset.univ : Finset I) d
  rw [hsum]
  have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  field_simp [hpos]

/-- Exact uniform expectation of `(∑ i, ε_i d_i)⁴`. -/
theorem avg_pow_four_rademacher {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ) :
    avg (fun ε : I → Bool => (rademacher d ε) ^ 4) =
      3 * (∑ i : I, (d i) ^ 2) ^ 2 - 2 * ∑ i : I, (d i) ^ 4 := by
  unfold avg finsetAvg
  rw [Finset.card_univ, card_sign_vecs]
  have hsum : ∑ ε : I → Bool, (rademacher d ε) ^ 4 =
      (2 : ℝ) ^ Fintype.card I *
        (3 * (∑ i : I, (d i) ^ 2) ^ 2 - 2 * ∑ i : I, (d i) ^ 4) := by
    simpa [rademacher, signSum] using sum_pow_four_signSum (Finset.univ : Finset I) d
  rw [hsum]
  have hpos : (2 : ℝ) ^ Fintype.card I ≠ 0 := by positivity
  field_simp [hpos]

/-- Uniform expectation bound `E[(∑ i, ε_i d_i)⁴] ≤ 3 * (∑ i, d_i²)²`. -/
theorem avg_pow_four_rademacher_le {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ) :
    avg (fun ε : I → Bool => (rademacher d ε) ^ 4) ≤ 3 * (∑ i : I, (d i) ^ 2) ^ 2 := by
  rw [avg_pow_four_rademacher]
  have h4nn : 0 ≤ ∑ i : I, (d i) ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  linarith

/-- At least `3/16` of uniform independent sign vectors satisfy `∑ d_i² ≤ 4 * (∑ ε_i d_i)²`. -/
theorem card_good_rademacher {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ)
    [DecidablePred fun ε : I → Bool => ∑ i : I, (d i) ^ 2 ≤ 4 * (rademacher d ε) ^ 2] :
    3 * Fintype.card (I → Bool) ≤
      16 * (Finset.univ.filter fun ε : I → Bool =>
        ∑ i : I, (d i) ^ 2 ≤ 4 * (rademacher d ε) ^ 2).card := by
  have hU : 0 ≤ ∑ i : I, (d i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (d i)
  have h2 : ∑ i : I, (d i) ^ 2 ≤ avg (fun ε : I → Bool => (rademacher d ε) ^ 2) :=
    le_of_eq (avg_sq_rademacher d).symm
  have h4 : avg (fun ε : I → Bool => (rademacher d ε) ^ 4) ≤ 3 * (∑ i : I, (d i) ^ 2) ^ 2 :=
    avg_pow_four_rademacher_le d
  exact paley_zygmund_three_sixteenths (rademacher d) (∑ i : I, (d i) ^ 2) hU h2 h4

/-! ### Pairing squared-difference bound -/

/-- Elementary two-term inequality `(a - b)² ≤ 2 * ((a - c)² + (b - c)²)`. -/
lemma sq_sub_le_two_mul_sq_sub_add (a b c : ℝ) :
    (a - b) ^ 2 ≤ 2 * ((a - c) ^ 2 + (b - c) ^ 2) := by
  nlinarith [sq_nonneg (a + b - 2 * c)]

/-- For any pairing `e : Fin m ⊕ Fin m ≃ I` and any shift `c`,
the sum of squared paired differences is at most `2 * ∑ i, (v i - c)²`. -/
theorem pairing_sq_diff_le {I : Type*} [Fintype I] {m : ℕ}
    (e : Fin m ⊕ Fin m ≃ I) (v : I → ℝ) (c : ℝ) :
    ∑ k : Fin m, (v (e (Sum.inl k)) - v (e (Sum.inr k))) ^ 2 ≤
      2 * ∑ i : I, (v i - c) ^ 2 := by
  have h1 :
      ∑ k : Fin m, (v (e (Sum.inl k)) - v (e (Sum.inr k))) ^ 2 ≤
        ∑ k : Fin m, 2 * ((v (e (Sum.inl k)) - c) ^ 2 + (v (e (Sum.inr k)) - c) ^ 2) :=
    Finset.sum_le_sum fun k _ => sq_sub_le_two_mul_sq_sub_add _ _ c
  have h2 :
      ∑ k : Fin m, 2 * ((v (e (Sum.inl k)) - c) ^ 2 + (v (e (Sum.inr k)) - c) ^ 2) =
        2 * ∑ i : I, (v i - c) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hreindex :
        ∑ i : I, (v i - c) ^ 2 =
          ∑ x : Fin m ⊕ Fin m, (v (e x) - c) ^ 2 :=
      (Fintype.sum_equiv e (fun x => (v (e x) - c) ^ 2) (fun i => (v i - c) ^ 2) fun _ => rfl).symm
    rw [hreindex, Fintype.sum_sum_type]
  linarith

/-- For any pairing `e : Fin m ⊕ Fin m ≃ I`,
`∑ k, (v (a_k) - v (b_k))² ≤ 2 * ∑ i, (v i - mean v)²`. -/
theorem pairing_sq_diff_le_mean {I : Type*} [Fintype I] {m : ℕ}
    (e : Fin m ⊕ Fin m ≃ I) (v : I → ℝ) :
    ∑ k : Fin m, (v (e (Sum.inl k)) - v (e (Sum.inr k))) ^ 2 ≤
      2 * ∑ i : I, (v i - mean v) ^ 2 :=
  pairing_sq_diff_le e v (mean v)

/-! ### Uniform balanced sign projections (`sprint/balanced.md`) -/

/-- Every balanced sign vector sums to zero. -/
theorem balanced_sign_sum_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) {σ : I → Bool} (hσ : σ ∈ balancedSigns I m) :
    ∑ i : I, sign (σ i) = 0 := by
  have ht : (Finset.univ.filter fun i : I => σ i = true).card = m :=
    (Finset.mem_filter.mp hσ).2
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I))
    (p := fun i : I => σ i = true)
  rw [Finset.card_univ, hcard, ht] at hpart
  have hf : (Finset.univ.filter fun i : I => ¬ (σ i = true)).card = m := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I)
    (fun i : I => σ i = true) (fun i => sign (σ i))
  have hsum_t : ∑ i ∈ Finset.univ.filter (fun i : I => σ i = true), sign (σ i) = (m : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : I => σ i = true), sign (σ i) =
        ∑ _i ∈ Finset.univ.filter (fun i : I => σ i = true), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : σ i = true := (Finset.mem_filter.mp hi).2
      simp [sign, hbi]
    rw [hcongr, Finset.sum_const, ht, nsmul_eq_mul, mul_one]
  have hsum_f : ∑ i ∈ Finset.univ.filter (fun i : I => ¬ (σ i = true)), sign (σ i) = -(m : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : I => ¬ (σ i = true)), sign (σ i) =
        ∑ _i ∈ Finset.univ.filter (fun i : I => ¬ (σ i = true)), (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : σ i = false := by
        cases h : σ i
        · rfl
        · exact absurd h (Finset.mem_filter.mp hi).2
      simp [sign, hbi]
    rw [hcongr, Finset.sum_const, hf, nsmul_eq_mul]
    ring
  linarith

/-- Adding a constant shift to `g` leaves `σ · g` unchanged for balanced `σ`. -/
theorem rademacher_sub_const_of_balanced {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) {σ : I → Bool} (hσ : σ ∈ balancedSigns I m)
    (g : I → ℝ) (c : ℝ) :
    rademacher (fun i => g i - c) σ = rademacher g σ := by
  unfold rademacher
  have h : ∑ i : I, sign (σ i) * (g i - c) =
      ∑ i : I, sign (σ i) * g i - (∑ i : I, sign (σ i)) * c := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [h, balanced_sign_sum_eq_zero hcard hσ, zero_mul, sub_zero]

private lemma pairedSign_mem_balancedSigns {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (π : Equiv.Perm I) (ε : Fin m → Bool) :
    pairedSign e₀ π ε ∈ balancedSigns I m := by
  rw [balancedSigns, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  let φ : Fin m ⊕ Fin m ≃ I := e₀.trans π
  let sideBool : Fin m ⊕ Fin m → Bool
    | Sum.inl k => ε k
    | Sum.inr k => !(ε k)
  have hcard_eq :
      (Finset.univ.filter fun i : I => pairedSign e₀ π ε i = true).card =
        (Finset.univ.filter fun x : Fin m ⊕ Fin m => sideBool x = true).card := by
    refine Finset.card_bij (fun i _ => φ.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      unfold pairedSign at hi
      have hφ : φ.symm i = e₀.symm (π.symm i) := rfl
      rw [hφ]
      cases h : e₀.symm (π.symm i) with
      | inl k => simpa [sideBool, h] using hi
      | inr k => simpa [sideBool, h] using hi
    · intro i₁ _ i₂ _ h
      exact φ.symm.injective h
    · intro x hx
      refine ⟨φ x, ?_, φ.symm_apply_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      unfold pairedSign
      have hφ : e₀.symm (π.symm (φ x)) = x := φ.symm_apply_apply x
      rw [hφ]
      cases x with
      | inl k => simpa [sideBool] using hx
      | inr k => simpa [sideBool] using hx
  rw [hcard_eq]
  have hsum :
      (Finset.univ.filter fun x : Fin m ⊕ Fin m => sideBool x = true).card =
        (Finset.univ.filter fun k : Fin m => ε k = true).card +
          (Finset.univ.filter fun k : Fin m => (!(ε k)) = true).card := by
    have h1 :
        (Finset.univ.filter fun x : Fin m ⊕ Fin m => sideBool x = true).card =
        ∑ x : Fin m ⊕ Fin m, if sideBool x = true then 1 else 0 := by
      rw [Finset.card_filter]
    rw [h1, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  rw [hsum]
  have hneg :
      (Finset.univ.filter fun k : Fin m => (!(ε k)) = true) =
        (Finset.univ.filter fun k : Fin m => ¬ (ε k = true)) := by
    ext k
    cases h : ε k <;> simp
  rw [hneg]
  simpa [Finset.card_univ] using
    Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => ε k = true)

private lemma pairedSign_mul_apply {I : Type*} {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (τ π : Equiv.Perm I) (ε : Fin m → Bool) (i : I) :
    pairedSign e₀ (τ * π) ε i = pairedSign e₀ π ε (τ.symm i) := by
  rfl

private lemma rademacher_pairedSign {I : Type*} [Fintype I] {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (π : Equiv.Perm I) (ε : Fin m → Bool) (g : I → ℝ) :
    rademacher g (pairedSign e₀ π ε) =
      rademacher (fun k : Fin m => g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ε := by
  unfold rademacher
  let φ : Fin m ⊕ Fin m ≃ I := e₀.trans π
  rw [← Fintype.sum_equiv φ
    (fun x => sign (pairedSign e₀ π ε (φ x)) * g (φ x))
    (fun i => sign (pairedSign e₀ π ε i) * g i)
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : pairedSign e₀ π ε (φ (Sum.inl k)) = ε k := by
    unfold pairedSign
    have h : e₀.symm (π.symm (φ (Sum.inl k))) = Sum.inl k := φ.symm_apply_apply (Sum.inl k)
    rw [h]
  have hr : pairedSign e₀ π ε (φ (Sum.inr k)) = !(ε k) := by
    unfold pairedSign
    have h : e₀.symm (π.symm (φ (Sum.inr k))) = Sum.inr k := φ.symm_apply_apply (Sum.inr k)
    rw [h]
  rw [hl, hr, sign_not]
  change sign (ε k) * g (π (e₀ (Sum.inl k))) + -sign (ε k) * g (π (e₀ (Sum.inr k))) =
    sign (ε k) * (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k))))
  ring

private lemma exists_perm_balanced {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {σ₁ σ₂ : I → Bool} (h₁ : σ₁ ∈ balancedSigns I m) (h₂ : σ₂ ∈ balancedSigns I m) :
    ∃ τ : Equiv.Perm I, ∀ i : I, σ₂ (τ i) = σ₁ i := by
  classical
  have ht₁ : (Finset.univ.filter fun i : I => σ₁ i = true).card = m :=
    (Finset.mem_filter.mp h₁).2
  have ht₂ : (Finset.univ.filter fun i : I => σ₂ i = true).card = m :=
    (Finset.mem_filter.mp h₂).2
  have hcard_t :
      Fintype.card {i : I // σ₁ i = true} = Fintype.card {i : I // σ₂ i = true} := by
    simp [Fintype.card_subtype, ht₁, ht₂]
  have hf₁ := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I))
    (p := fun i : I => σ₁ i = true)
  have hf₂ := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset I))
    (p := fun i : I => σ₂ i = true)
  have hcard_f :
      Fintype.card {i : I // ¬ (σ₁ i = true)} = Fintype.card {i : I // ¬ (σ₂ i = true)} := by
    simp only [Fintype.card_subtype]
    omega
  let eT : {i : I // σ₁ i = true} ≃ {i : I // σ₂ i = true} := Fintype.equivOfCardEq hcard_t
  let eF : {i : I // ¬ (σ₁ i = true)} ≃ {i : I // ¬ (σ₂ i = true)} := Fintype.equivOfCardEq hcard_f
  let τ : Equiv.Perm I :=
    (Equiv.sumCompl fun i : I => σ₁ i = true).symm.trans
      ((eT.sumCongr eF).trans (Equiv.sumCompl fun i : I => σ₂ i = true))
  refine ⟨τ, fun i => ?_⟩
  by_cases hi : σ₁ i = true
  · have hs : (Equiv.sumCompl fun i : I => σ₁ i = true).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hτ : τ i = (eT ⟨i, hi⟩).1 := by
      simp [τ, hs]
    rw [hτ, (eT ⟨i, hi⟩).2, hi]
  · have hs : (Equiv.sumCompl fun i : I => σ₁ i = true).symm i = Sum.inr ⟨i, hi⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hτ : τ i = (eF ⟨i, hi⟩).1 := by
      simp [τ, hs]
    have hnot : ¬ (σ₂ (eF ⟨i, hi⟩).1 = true) := (eF ⟨i, hi⟩).2
    rw [hτ]
    cases h1 : σ₁ i <;> cases h2 : σ₂ (eF ⟨i, hi⟩).1 <;> simp_all

/-- Symmetry of the paired-sign construction: the uniform average over `balancedSigns I m`
equals the uniform average of `pairedSign e₀ π ε` over all `(π, ε)`. -/
theorem finsetAvg_balancedSigns_eq_avg_pairedSign {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e₀ : Fin m ⊕ Fin m ≃ I) (F : (I → Bool) → ℝ) :
    finsetAvg (balancedSigns I m) F =
      avg fun x : Equiv.Perm I × (Fin m → Bool) => F (pairedSign e₀ x.1 x.2) := by
  classical
  let σ₀ : I → Bool := pairedSign e₀ 1 (fun _ => true)
  have hσ₀ : σ₀ ∈ balancedSigns I m := pairedSign_mem_balancedSigns e₀ 1 (fun _ => true)
  let fiber (σ : I → Bool) : Finset (Equiv.Perm I × (Fin m → Bool)) :=
    Finset.univ.filter fun x => pairedSign e₀ x.1 x.2 = σ
  have hfiber_eq : ∀ σ ∈ balancedSigns I m, (fiber σ).card = (fiber σ₀).card := by
    intro σ hσ
    obtain ⟨τ, hτ⟩ := exists_perm_balanced hσ₀ hσ
    refine Finset.card_bij (fun x _ => (τ⁻¹ * x.1, x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      ext i
      rw [pairedSign_mul_apply, Equiv.Perm.inv_def, Equiv.symm_symm, hx]
      exact hτ i
    · intro x₁ _ x₂ _ h
      dsimp only at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (mul_left_cancel h1) h2
    · intro y hy
      refine ⟨(τ * y.1, y.2), ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        ext i
        rw [pairedSign_mul_apply, hy]
        simpa using (hτ (τ.symm i)).symm
      · ext
        · simp
        · rfl
  have hsum_eq :
      ∀ G : (I → Bool) → ℝ,
        ∑ x : Equiv.Perm I × (Fin m → Bool), G (pairedSign e₀ x.1 x.2) =
          ((fiber σ₀).card : ℝ) * ∑ σ ∈ balancedSigns I m, G σ := by
    intro G
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm I × (Fin m → Bool))))
      (t := balancedSigns I m)
      (g := fun x => pairedSign e₀ x.1 x.2)
      (f := fun x => G (pairedSign e₀ x.1 x.2))
      (fun x _ => pairedSign_mem_balancedSigns e₀ x.1 x.2)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hconst :
        ∑ x ∈ fiber σ, G (pairedSign e₀ x.1 x.2) = ∑ _x ∈ fiber σ, G σ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    change ∑ x ∈ fiber σ, G (pairedSign e₀ x.1 x.2) = ((fiber σ₀).card : ℝ) * G σ
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_eq σ hσ]
  have hKpos : 0 < (fiber σ₀).card := by
    refine Finset.card_pos.mpr ⟨(1, fun _ => true), ?_⟩
    simp [fiber, σ₀]
  have hKne : ((fiber σ₀).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hKpos)
  have hcard_total :
      (Fintype.card (Equiv.Perm I × (Fin m → Bool)) : ℝ) =
        ((fiber σ₀).card : ℝ) * ((balancedSigns I m).card : ℝ) := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
  unfold avg finsetAvg
  rw [Finset.card_univ, hsum_eq F, hcard_total]
  have hBne : ((balancedSigns I m).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr ⟨σ₀, hσ₀⟩))
  field_simp [hKne, hBne]

private lemma exists_perm_pair {I : Type*} [DecidableEq I]
    {x₁ y₁ x₂ y₂ : I} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    ∃ τ : Equiv.Perm I, τ x₁ = x₂ ∧ τ y₁ = y₂ := by
  let τ₁ : Equiv.Perm I := Equiv.swap x₁ x₂
  have hy₁' : τ₁ y₁ ≠ x₂ := by
    intro heq
    have : τ₁ y₁ = τ₁ x₁ := by simpa [τ₁] using heq
    exact h₁ (τ₁.injective this).symm
  let τ₂ : Equiv.Perm I := Equiv.swap (τ₁ y₁) y₂
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · change τ₂ (τ₁ x₁) = x₂
    have h1 : τ₁ x₁ = x₂ := Equiv.swap_apply_left x₁ x₂
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hy₁'.symm h₂
  · change τ₂ (τ₁ y₁) = y₂
    exact Equiv.swap_apply_left (τ₁ y₁) y₂

private lemma avg_perm_pair_sq {I : Type*} [Fintype I] [DecidableEq I]
    {a b : I} (hab : a ≠ b) (g : I → ℝ) :
    avg (fun π : Equiv.Perm I => (g (π a) - g (π b)) ^ 2) =
      (∑ i : I, ∑ j : I, (g i - g j) ^ 2) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) := by
  classical
  let off : Finset (I × I) := Finset.univ.filter fun p : I × I => p.1 ≠ p.2
  let fiber (p : I × I) : Finset (Equiv.Perm I) :=
    Finset.univ.filter fun π : Equiv.Perm I => (π a, π b) = p
  have hab_mem : (a, b) ∈ off := by simp [off, hab]
  have hfiber_eq : ∀ p ∈ off, (fiber p).card = (fiber (a, b)).card := by
    intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_pair hab hpne
    refine Finset.card_bij (fun π _ => τ⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have ha' : π a = p.1 := congrArg Prod.fst hπ
      have hb' : π b = p.2 := congrArg Prod.snd hπ
      exact Prod.ext
        (by change τ⁻¹ (π a) = a; rw [ha', ← hτ1]; exact τ.symm_apply_apply a)
        (by change τ⁻¹ (π b) = b; rw [hb', ← hτ2]; exact τ.symm_apply_apply b)
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro π hπ
      refine ⟨τ * π, ?_, by simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have ha' : π a = a := congrArg Prod.fst hπ
      have hb' : π b = b := congrArg Prod.snd hπ
      exact Prod.ext
        (by change τ (π a) = p.1; rw [ha', hτ1])
        (by change τ (π b) = p.2; rw [hb', hτ2])
  have hsum_eq :
      ∀ H : I × I → ℝ,
        ∑ π : Equiv.Perm I, H (π a, π b) =
          ((fiber (a, b)).card : ℝ) * ∑ p ∈ off, H p := by
    intro H
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm I)))
      (t := off)
      (g := fun π : Equiv.Perm I => (π a, π b))
      (f := fun π : Equiv.Perm I => H (π a, π b))
      (fun π _ => by simp [off, hab])
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hconst : ∑ π ∈ fiber p, H (π a, π b) = ∑ _π ∈ fiber p, H p := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      rw [(Finset.mem_filter.mp hπ).2]
    change ∑ π ∈ fiber p, H (π a, π b) = ((fiber (a, b)).card : ℝ) * H p
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_eq p hp]
  have hKpos : 0 < (fiber (a, b)).card := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp [fiber]
  have hKne : ((fiber (a, b)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hKpos)
  have hoff_card : (off.card : ℝ) = (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) := by
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (I × I))) (p := fun p : I × I => p.1 ≠ p.2)
    have hdiag : (Finset.univ.filter fun p : I × I => ¬ (p.1 ≠ p.2)).card = Fintype.card I := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ p.1
      · intro p₁ hp₁ p₂ hp₂ h
        dsimp only at h
        have h1 : p₁.1 = p₁.2 := not_not.mp (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := not_not.mp (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (by rw [← h1, h, h2])
      · intro i _
        exact ⟨(i, i), by simp, rfl⟩
    have hcard_nat : off.card + Fintype.card I = Fintype.card I * Fintype.card I := by
      rw [hdiag, Finset.card_univ, Fintype.card_prod] at hpart
      exact hpart
    have hcard_real : (off.card : ℝ) + (Fintype.card I : ℝ) =
        (Fintype.card I : ℝ) * (Fintype.card I : ℝ) := by
      exact_mod_cast hcard_nat
    linarith
  have hsum_off :
      ∑ p ∈ off, (g p.1 - g p.2) ^ 2 = ∑ i : I, ∑ j : I, (g i - g j) ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (I × I))
      (fun p : I × I => p.1 ≠ p.2) (fun p => (g p.1 - g p.2) ^ 2)
    have hdiag_zero :
        ∑ p ∈ Finset.univ.filter (fun p : I × I => ¬ (p.1 ≠ p.2)), (g p.1 - g p.2) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have heq : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
      simp [heq]
    have htot : ∑ p : I × I, (g p.1 - g p.2) ^ 2 = ∑ i : I, ∑ j : I, (g i - g j) ^ 2 := by
      rw [Fintype.sum_prod_type]
    change ∑ p ∈ off, (g p.1 - g p.2) ^ 2 = ∑ i : I, ∑ j : I, (g i - g j) ^ 2
    linarith
  have hcard_perm :
      (Fintype.card (Equiv.Perm I) : ℝ) = ((fiber (a, b)).card : ℝ) * (off.card : ℝ) := by
    have h1 := hsum_eq (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h1
  have h2le : 2 ≤ Fintype.card I := by
    have hsub : ({a, b} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    simpa [Finset.card_pair hab, Finset.card_univ] using hc
  have hoff_ne : (off.card : ℝ) ≠ 0 := by
    rw [hoff_card]
    have h2r : (2 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast h2le
    nlinarith
  unfold avg finsetAvg
  rw [Finset.card_univ, hsum_eq (fun p => (g p.1 - g p.2) ^ 2), hsum_off, hcard_perm, ← hoff_card]
  field_simp [hKne, hoff_ne]

/-- Exact 2nd moment of `σ · g` over uniform balanced sign vectors (`0 < m`, `|I| = 2m`). -/
theorem avg_sq_balancedSigns {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (hm : 0 < m) (g : I → ℝ) :
    finsetAvg (balancedSigns I m) (fun σ => (rademacher g σ) ^ 2) =
      ((2 * m : ℝ) / ((2 * m : ℝ) - 1)) * ∑ i : I, (g i - mean g) ^ 2 := by
  classical
  have hne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hsum_card : Fintype.card (Fin m ⊕ Fin m) = Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard]
    omega
  let e₀ : Fin m ⊕ Fin m ≃ I := Fintype.equivOfCardEq hsum_card
  rw [finsetAvg_balancedSigns_eq_avg_pairedSign e₀ (fun σ => (rademacher g σ) ^ 2)]
  have hprod :
      avg (fun x : Equiv.Perm I × (Fin m → Bool) => (rademacher g (pairedSign e₀ x.1 x.2)) ^ 2) =
        avg (fun π : Equiv.Perm I =>
          avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 2)) := by
    unfold avg finsetAvg
    rw [Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [div_div, mul_comm]
  rw [hprod]
  have hinner : ∀ π : Equiv.Perm I,
      avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 2) =
        ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2 := fun π => by
    simp_rw [rademacher_pairedSign]
    exact avg_sq_rademacher _
  simp_rw [hinner]
  have hswap :
      avg (fun π : Equiv.Perm I =>
          ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2) =
        ∑ k : Fin m,
          avg (fun π : Equiv.Perm I =>
            (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2) := by
    unfold avg finsetAvg
    rw [Finset.sum_comm, Finset.sum_div]
  rw [hswap]
  have hterm : ∀ k : Fin m,
      avg (fun π : Equiv.Perm I =>
        (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2) =
      (2 * (Fintype.card I : ℝ) * ∑ i : I, (g i - mean g) ^ 2) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1)) := fun k => by
    have hne_pair : e₀ (Sum.inl k) ≠ e₀ (Sum.inr k) := fun h => by
      have := e₀.injective h
      cases this
    rw [avg_perm_pair_sq hne_pair g, sum_sq_sub_eq_two_mul_centered]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcardR : (Fintype.card I : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hcard
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
  have h2mne : (2 * (m : ℝ)) ≠ 0 := by linarith
  rw [hcardR]
  field_simp [hden, h2mne]

/-- Second moment lower bound over uniform balanced sign vectors:
`∑ i, (g i - mean g)² ≤ E[(σ · g)²]`. -/
theorem avg_sq_balancedSigns_ge {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (hm : 0 < m) (g : I → ℝ) :
    ∑ i : I, (g i - mean g) ^ 2 ≤
      finsetAvg (balancedSigns I m) (fun σ => (rademacher g σ) ^ 2) := by
  rw [avg_sq_balancedSigns hcard hm g]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hratio : (1 : ℝ) ≤ (2 * (m : ℝ)) / (2 * (m : ℝ) - 1) := by
    rw [one_le_div hden]
    linarith
  have hnn : 0 ≤ ∑ i : I, (g i - mean g) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Fourth moment upper bound over uniform balanced sign vectors:
`E[(σ · g)⁴] ≤ 12 * (∑ i, (g i - mean g)²)²`. -/
theorem avg_pow_four_balancedSigns_le {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (g : I → ℝ) :
    finsetAvg (balancedSigns I m) (fun σ => (rademacher g σ) ^ 4) ≤
      12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2 := by
  classical
  have hsum_card : Fintype.card (Fin m ⊕ Fin m) = Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard]
    omega
  let e₀ : Fin m ⊕ Fin m ≃ I := Fintype.equivOfCardEq hsum_card
  rw [finsetAvg_balancedSigns_eq_avg_pairedSign e₀ (fun σ => (rademacher g σ) ^ 4)]
  have hprod :
      avg (fun x : Equiv.Perm I × (Fin m → Bool) => (rademacher g (pairedSign e₀ x.1 x.2)) ^ 4) =
        avg (fun π : Equiv.Perm I =>
          avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 4)) := by
    unfold avg finsetAvg
    rw [Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [div_div, mul_comm]
  rw [hprod]
  have hpoint : ∀ π : Equiv.Perm I,
      avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 4) ≤
        12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2 := by
    intro π
    simp_rw [rademacher_pairedSign]
    have h4 := avg_pow_four_rademacher_le
      (fun k : Fin m => g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k))))
    have hpair :
        ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2 ≤
          2 * ∑ i : I, (g i - mean g) ^ 2 := by
      simpa [Equiv.trans_apply] using pairing_sq_diff_le_mean (e₀.trans π) g
    have hnn : 0 ≤ ∑ k : Fin m, (g (π (e₀ (Sum.inl k))) - g (π (e₀ (Sum.inr k)))) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith
  unfold avg finsetAvg
  have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset (Equiv.Perm I)).card : ℝ) :=
    Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
  rw [div_le_iff₀ hcard_pos]
  calc
    ∑ π : Equiv.Perm I, avg (fun ε : Fin m → Bool => (rademacher g (pairedSign e₀ π ε)) ^ 4)
        ≤ ∑ _π : Equiv.Perm I, (12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2) :=
      Finset.sum_le_sum fun π _ => hpoint π
    _ = 12 * (∑ i : I, (g i - mean g) ^ 2) ^ 2 *
          ((Finset.univ : Finset (Equiv.Perm I)).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Nonemptiness of `balancedSigns I m` when `Fintype.card I = 2 * m`. -/
theorem balancedSigns_nonempty {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) : (balancedSigns I m).Nonempty := by
  have hsum_card : Fintype.card (Fin m ⊕ Fin m) = Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard]
    omega
  let e₀ : Fin m ⊕ Fin m ≃ I := Fintype.equivOfCardEq hsum_card
  exact ⟨pairedSign e₀ 1 (fun _ => true), pairedSign_mem_balancedSigns e₀ 1 (fun _ => true)⟩

/-- At least `3/64` of all balanced sign vectors satisfy
`∑ i, (g i - mean g)² ≤ 4 * (σ · g)²` (from `sprint/balanced.md`). -/
theorem card_good_balancedSigns {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (g : I → ℝ)
    [DecidablePred fun σ : I → Bool =>
      ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2] :
    3 * (balancedSigns I m).card ≤
      64 * ((balancedSigns I m).filter fun σ : I → Bool =>
        ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2).card := by
  by_cases hm : m = 0
  · subst hm
    have hempty : IsEmpty I := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    have hfilt :
        ((balancedSigns I 0).filter fun σ : I → Bool =>
          ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2) = balancedSigns I 0 := by
      ext σ
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      simp [rademacher]
    rw [hfilt]
    omega
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hU : 0 ≤ ∑ i : I, (g i - mean g) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact paley_zygmund_three_sixtyfourths_finset (balancedSigns I m) (rademacher g)
      (∑ i : I, (g i - mean g) ^ 2)
      (balancedSigns_nonempty hcard) hU
      (avg_sq_balancedSigns_ge hcard hmpos g)
      (avg_pow_four_balancedSigns_le hcard g)

/-- Among `J` independent draws from `balancedSigns I m`, the fraction of tuples where no draw
satisfies `∑ i, (g i - mean g)² ≤ 4 * (σ · g)²` is at most `(61 / 64) ^ J`. -/
theorem card_bad_balancedSigns_tuples {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (hcard : Fintype.card I = 2 * m) (g : I → ℝ) (J : ℕ)
    [DecidablePred fun σ : I → Bool =>
      ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2] :
    64 ^ J *
        (Fintype.piFinset fun _ : Fin J =>
          (balancedSigns I m).filter fun σ : I → Bool =>
            ¬ (∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2)).card ≤
      61 ^ J * (Fintype.piFinset fun _ : Fin J => balancedSigns I m).card := by
  set S := balancedSigns I m
  set G := S.filter fun σ : I → Bool => ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2
  set B := S.filter fun σ : I → Bool => ¬ (∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2)
  have hgood : 3 * S.card ≤ 64 * G.card := card_good_balancedSigns hcard g
  have hpart : G.card + B.card = S.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := S)
      (p := fun σ : I → Bool => ∑ i : I, (g i - mean g) ^ 2 ≤ 4 * (rademacher g σ) ^ 2)
  have hbad : 64 * B.card ≤ 61 * S.card := by omega
  have hpow : (64 * B.card) ^ J ≤ (61 * S.card) ^ J := Nat.pow_le_pow_left hbad J
  rw [mul_pow, mul_pow] at hpow
  simpa [Fintype.card_piFinset_const, Finset.card_univ] using hpow

end SignDirections

end UnitSignDirections

-- ===== MobiusDivisors.lean =====
section UnitMobiusDivisors
/-!
# Finite Integer Graph Bound for Fractional-Linear Relations

Formalizes the integer rigidity and signed-divisor bound in section (6) of
`sprint/curvature.md`:

1. **Signed divisor identity**: if `(γ * j + δ) * w = α * j + β` over `ℤ`, then
   `(γ * j + δ) * (γ * w - α) = γ * β - α * δ`, so `(γ * j + δ).natAbs` divides
   `(γ * β - α * δ).natAbs`.
2. **Finite integer graph bound**: for `γ ≠ 0`, `D = γ * β - α * δ ≠ 0`, any finite
   `S : Finset ℤ`, and `z : ℤ → ℤ` satisfying `(γ * j + δ) * z j = α * j + β` for all
   `j ∈ S`, the sign-and-magnitude map `j ↦ (decide (0 ≤ γ * j + δ), (γ * j + δ).natAbs)`
   injects `S` into `Bool × Nat.divisors D.natAbs`, yielding
   `S.card ≤ 2 * (Nat.divisors D.natAbs).card`.
3. **Nonzero discriminant from three hits**: if `γ ≠ 0` and three hits have pairwise
   distinct abscissas and pairwise distinct ordinates, then `γ * β - α * δ ≠ 0`.
4. **Cramer extraction from the `4 × 4` determinant `[1, j, z, j * z]`**: expanding the
   `4 × 4` determinant along its fourth row extracts integer coefficients `α, β, γ, δ`
   from the signed `3 × 3` minors of three anchor hits, with
   `γ = (j₁ - j₀) * (z₂ - z₀) - (j₂ - j₀) * (z₁ - z₀)` (nonzero iff non-collinear) and
   exact discriminant
   `γ * β - α * δ = -((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) * (z₁ - z₀) * (z₂ - z₀) * (z₂ - z₁))`.
-/

namespace MobiusDivisors

/-! ### Signed divisor identity and finite integer graph bound -/

/-- Signed divisor identity `(6)` of `sprint/curvature.md`:
every integer hit `(j, w)` of `(γ * j + δ) * w = α * j + β` factors the discriminant
`D = γ * β - α * δ` as `(γ * j + δ) * (γ * w - α) = D`. -/
theorem signed_divisor_identity (α β γ δ j w : ℤ)
    (h : (γ * j + δ) * w = α * j + β) :
    (γ * j + δ) * (γ * w - α) = γ * β - α * δ := by
  calc
    (γ * j + δ) * (γ * w - α) = γ * ((γ * j + δ) * w) - α * (γ * j + δ) := by ring
    _ = γ * (α * j + β) - α * (γ * j + δ) := by rw [h]
    _ = γ * β - α * δ := by ring

/-- Divisibility of the discriminant magnitude by `(γ * j + δ).natAbs`. -/
theorem natAbs_dvd_discriminant (α β γ δ j w : ℤ)
    (h : (γ * j + δ) * w = α * j + β) :
    (γ * j + δ).natAbs ∣ (γ * β - α * δ).natAbs := by
  refine ⟨(γ * w - α).natAbs, ?_⟩
  rw [← Int.natAbs_mul, signed_divisor_identity α β γ δ j w h]

/-- Membership of `(γ * j + δ).natAbs` in `Nat.divisors (γ * β - α * δ).natAbs`
whenever `γ * β - α * δ ≠ 0`. -/
theorem natAbs_mem_divisors {α β γ δ j w : ℤ}
    (hD : γ * β - α * δ ≠ 0) (h : (γ * j + δ) * w = α * j + β) :
    (γ * j + δ).natAbs ∈ Nat.divisors (γ * β - α * δ).natAbs :=
  Nat.mem_divisors.mpr ⟨natAbs_dvd_discriminant α β γ δ j w h, Int.natAbs_ne_zero.mpr hD⟩

/-- Sign-and-magnitude encoding of the affine denominator `γ * j + δ`. -/
def signAbs (γ δ j : ℤ) : Bool × ℕ :=
  (decide (0 ≤ γ * j + δ), (γ * j + δ).natAbs)

/-- When `γ ≠ 0`, distinct integers `j` yield distinct signed denominators `γ * j + δ`,
so `signAbs γ δ` is injective. -/
theorem signAbs_injective {γ δ : ℤ} (hγ : γ ≠ 0) :
    Function.Injective (signAbs γ δ) := by
  intro j₁ j₂ h
  have hsign : decide (0 ≤ γ * j₁ + δ) = decide (0 ≤ γ * j₂ + δ) := congrArg Prod.fst h
  have habs : (γ * j₁ + δ).natAbs = (γ * j₂ + δ).natAbs := congrArg Prod.snd h
  have hiff : 0 ≤ γ * j₁ + δ ↔ 0 ≤ γ * j₂ + δ := by
    simpa [decide_eq_decide] using hsign
  have heq : γ * j₁ + δ = γ * j₂ + δ := by
    rcases Int.natAbs_eq_natAbs_iff.mp habs with hpos | hneg
    · exact hpos
    · by_cases h1 : 0 ≤ γ * j₁ + δ
      · have h2 : 0 ≤ γ * j₂ + δ := hiff.mp h1
        linarith
      · have h2 : ¬ (0 ≤ γ * j₂ + δ) := fun h2 => h1 (hiff.mpr h2)
        linarith
  exact mul_left_cancel₀ hγ (by linarith)

/-- Main finite integer graph bound:
if `γ ≠ 0`, `D = γ * β - α * δ ≠ 0`, and every `j ∈ S` satisfies
`(γ * j + δ) * z j = α * j + β`, then `S.card ≤ 2 * (Nat.divisors D.natAbs).card`. -/
theorem card_le_two_mul_divisors {α β γ δ : ℤ} (hγ : γ ≠ 0)
    (hD : γ * β - α * δ ≠ 0) (S : Finset ℤ) (z : ℤ → ℤ)
    (h : ∀ j ∈ S, (γ * j + δ) * z j = α * j + β) :
    S.card ≤ 2 * (Nat.divisors (γ * β - α * δ).natAbs).card := by
  have hsub :
      S.image (signAbs γ δ) ⊆
        (Finset.univ : Finset Bool) ×ˢ Nat.divisors (γ * β - α * δ).natAbs := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hjS, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, natAbs_mem_divisors hD (h j hjS)⟩
  calc
    S.card = (S.image (signAbs γ δ)).card :=
      (Finset.card_image_of_injective S (signAbs_injective hγ)).symm
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ Nat.divisors (γ * β - α * δ).natAbs).card :=
      Finset.card_le_card hsub
    _ = 2 * (Nat.divisors (γ * β - α * δ).natAbs).card := by
      simp [Finset.card_product]

/-! ### Nonzero discriminant from three distinct hits with distinct ordinates -/

/-- If `γ ≠ 0` and three hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)` have pairwise distinct
abscissas and pairwise distinct ordinates, then `γ * β - α * δ ≠ 0`. -/
theorem discriminant_ne_zero_of_three_hits {α β γ δ : ℤ} (hγ : γ ≠ 0)
    {j₀ j₁ j₂ z₀ z₁ z₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z₀ ≠ z₁) (hz₀₂ : z₀ ≠ z₂) (hz₁₂ : z₁ ≠ z₂)
    (h₀ : (γ * j₀ + δ) * z₀ = α * j₀ + β)
    (h₁ : (γ * j₁ + δ) * z₁ = α * j₁ + β)
    (h₂ : (γ * j₂ + δ) * z₂ = α * j₂ + β) :
    γ * β - α * δ ≠ 0 := by
  intro hD
  have e₀ : (γ * j₀ + δ) * (γ * z₀ - α) = 0 := by
    rw [signed_divisor_identity α β γ δ j₀ z₀ h₀, hD]
  have e₁ : (γ * j₁ + δ) * (γ * z₁ - α) = 0 := by
    rw [signed_divisor_identity α β γ δ j₁ z₁ h₁, hD]
  have e₂ : (γ * j₂ + δ) * (γ * z₂ - α) = 0 := by
    rw [signed_divisor_identity α β γ δ j₂ z₂ h₂, hD]
  have inj_j : ∀ a b : ℤ, γ * a + δ = 0 → γ * b + δ = 0 → a = b := fun a b ha hb =>
    mul_left_cancel₀ hγ (by linarith)
  have inj_z : ∀ a b : ℤ, γ * a - α = 0 → γ * b - α = 0 → a = b := fun a b ha hb =>
    mul_left_cancel₀ hγ (by linarith)
  rcases mul_eq_zero.mp e₀ with h₀j | h₀z
  · rcases mul_eq_zero.mp e₁ with h₁j | h₁z
    · exact hj₀₁ (inj_j j₀ j₁ h₀j h₁j)
    · rcases mul_eq_zero.mp e₂ with h₂j | h₂z
      · exact hj₀₂ (inj_j j₀ j₂ h₀j h₂j)
      · exact hz₁₂ (inj_z z₁ z₂ h₁z h₂z)
  · rcases mul_eq_zero.mp e₁ with h₁j | h₁z
    · rcases mul_eq_zero.mp e₂ with h₂j | h₂z
      · exact hj₁₂ (inj_j j₁ j₂ h₁j h₂j)
      · exact hz₀₂ (inj_z z₀ z₂ h₀z h₂z)
    · exact hz₀₁ (inj_z z₀ z₁ h₀z h₁z)

/-- Finite integer graph bound when non-degeneracy `γ * β - α * δ ≠ 0` is witnessed
by three distinct hits in `S` with pairwise distinct ordinates. -/
theorem card_le_two_mul_divisors_of_three_hits {α β γ δ : ℤ} (hγ : γ ≠ 0)
    (S : Finset ℤ) (z : ℤ → ℤ)
    (h : ∀ j ∈ S, (γ * j + δ) * z j = α * j + β)
    {j₀ j₁ j₂ : ℤ} (h0 : j₀ ∈ S) (h1 : j₁ ∈ S) (h2 : j₂ ∈ S)
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂) :
    S.card ≤ 2 * (Nat.divisors (γ * β - α * δ).natAbs).card := by
  have hD : γ * β - α * δ ≠ 0 :=
    discriminant_ne_zero_of_three_hits hγ hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂
      (h j₀ h0) (h j₁ h1) (h j₂ h2)
  exact card_le_two_mul_divisors hγ hD S z h

/-! ### Cramer extraction from the `4 × 4` determinant `[1, j, z, j * z]` -/

/-- Row `(1, j, z, j * z)` of the bilinear fractional-linear matrix. -/
def hitRow (j z : ℤ) : Fin 4 → ℤ
  | 0 => 1
  | 1 => j
  | 2 => z
  | 3 => j * z

/-- The `4 × 4` matrix with rows `(1, j r, z r, j r * z r)` for `r : Fin 4`. -/
def hitMatrix (j z : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun r => hitRow (j r) (z r)

/-- The `3 × 4` matrix formed by three anchor hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)`. -/
def threeHitMatrix (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of ![hitRow j₀ z₀, hitRow j₁ z₁, hitRow j₂ z₂]

/-- The `4 × 4` matrix formed by three anchor hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)`
and a fourth hit `(j, w)`. -/
def hitMatrix4 (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![hitRow j₀ z₀, hitRow j₁ z₁, hitRow j₂ z₂, hitRow j w]

theorem hitMatrix4_eq_hitMatrix (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) :
    hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w = hitMatrix ![j₀, j₁, j₂, j] ![z₀, z₁, z₂, w] := by
  ext r c
  fin_cases r <;> rfl

/-- The `3 × 3` minor of `threeHitMatrix j₀ z₀ j₁ z₁ j₂ z₂` obtained by deleting column `k`. -/
def minor3 (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) (k : Fin 4) : ℤ :=
  ((threeHitMatrix j₀ z₀ j₁ z₁ j₂ z₂).submatrix id k.succAbove).det

/-- Cramer coefficient `γ` (the `3 × 3` minor of columns `1, j, z`). -/
def cramerGamma (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := minor3 j₀ z₀ j₁ z₁ j₂ z₂ 3

/-- Cramer coefficient `δ` (negative `3 × 3` minor of columns `1, j, j * z`). -/
def cramerDelta (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := -minor3 j₀ z₀ j₁ z₁ j₂ z₂ 2

/-- Cramer coefficient `α` (negative `3 × 3` minor of columns `1, z, j * z`). -/
def cramerAlpha (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := -minor3 j₀ z₀ j₁ z₁ j₂ z₂ 1

/-- Cramer coefficient `β` (the `3 × 3` minor of columns `j, z, j * z`). -/
def cramerBeta (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) : ℤ := minor3 j₀ z₀ j₁ z₁ j₂ z₂ 0

/-- The coefficient `γ` equals the `2 × 2` collinearity determinant
`(j₁ - j₀) * (z₂ - z₀) - (j₂ - j₀) * (z₁ - z₀)`. -/
theorem cramerGamma_eq (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) :
    cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ = (j₁ - j₀) * (z₂ - z₀) - (j₂ - j₀) * (z₁ - z₀) := by
  simp [cramerGamma, minor3, Matrix.det_fin_three, threeHitMatrix, hitRow, Fin.succAbove]
  ring

/-- Cofactor expansion of `hitMatrix4` along its fourth row yields the exact
fractional-linear relation `(γ * j + δ) * w - (α * j + β)`. -/
theorem hitMatrix4_det_eq (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) :
    (hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w).det =
      (cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * w -
        (cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) := by
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  have hsub : ∀ k : Fin 4,
      ((hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w).submatrix (3 : Fin 4).succAbove k.succAbove).det =
        minor3 j₀ z₀ j₁ z₁ j₂ z₂ k := by
    intro k
    congr 1
    ext r c
    fin_cases r <;> rfl
  simp_rw [hsub]
  simp only [hitMatrix4, Matrix.of_apply, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, hitRow, cramerGamma, cramerDelta, cramerAlpha, cramerBeta,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Vanishing of the `4 × 4` determinant `[1, j, z, j * z]` is equivalent to
the fractional-linear equation with the Cramer minor coefficients. -/
theorem hitMatrix4_det_eq_zero_iff (j₀ z₀ j₁ z₁ j₂ z₂ j w : ℤ) :
    (hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j w).det = 0 ↔
      (cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * w =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ := by
  rw [hitMatrix4_det_eq, sub_eq_zero]

/-- The three anchor hits `(j₀, z₀), (j₁, z₁), (j₂, z₂)` automatically satisfy
the Cramer fractional-linear equation. -/
theorem cramer_anchor_eq (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) :
    ((cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₀ + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₀ =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₀ + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) ∧
    ((cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₁ + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₁ =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₁ + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) ∧
    ((cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₂ + cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₂ =
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₂ + cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hitMatrix4_det_eq_zero_iff]
    exact Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl
  · rw [← hitMatrix4_det_eq_zero_iff]
    exact Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl
  · rw [← hitMatrix4_det_eq_zero_iff]
    exact Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide) rfl

/-- Exact factorization of the Cramer discriminant `γ * β - α * δ`. -/
theorem cramer_discriminant_eq (j₀ z₀ j₁ z₁ j₂ z₂ : ℤ) :
    cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ -
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * cramerDelta j₀ z₀ j₁ z₁ j₂ z₂ =
      -((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) * (z₁ - z₀) * (z₂ - z₀) * (z₂ - z₁)) := by
  simp [cramerGamma, cramerDelta, cramerAlpha, cramerBeta, minor3, Matrix.det_fin_three,
    threeHitMatrix, hitRow, Fin.succAbove]
  ring

/-- Non-vanishing of the Cramer discriminant whenever the three anchor hits have
pairwise distinct abscissas and pairwise distinct ordinates. -/
theorem cramer_discriminant_ne_zero {j₀ z₀ j₁ z₁ j₂ z₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z₀ ≠ z₁) (hz₀₂ : z₀ ≠ z₂) (hz₁₂ : z₁ ≠ z₂) :
    cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ -
        cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * cramerDelta j₀ z₀ j₁ z₁ j₂ z₂ ≠ 0 := by
  rw [cramer_discriminant_eq]
  have h1 : j₁ - j₀ ≠ 0 := sub_ne_zero.mpr hj₀₁.symm
  have h2 : j₂ - j₀ ≠ 0 := sub_ne_zero.mpr hj₀₂.symm
  have h3 : j₂ - j₁ ≠ 0 := sub_ne_zero.mpr hj₁₂.symm
  have h4 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr hz₀₁.symm
  have h5 : z₂ - z₀ ≠ 0 := sub_ne_zero.mpr hz₀₂.symm
  have h6 : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz₁₂.symm
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6)

/-- Extracting integer fractional-linear coefficients `(α, β, γ, δ)` with `γ ≠ 0` and
`γ * β - α * δ ≠ 0` from vanishing `[1, j, z, j * z]` determinants against three
non-collinear anchor hits with distinct abscissas and distinct ordinates. -/
theorem cramer_extract (S : Finset ℤ) (z : ℤ → ℤ) {j₀ j₁ j₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀))
    (hdet : ∀ j ∈ S, (hitMatrix4 j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j)).det = 0) :
    ∃ α β γ δ : ℤ,
      γ ≠ 0 ∧
      γ * β - α * δ ≠ 0 ∧
      (γ * β - α * δ).natAbs =
        ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
          (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs ∧
      ∀ j ∈ S, (γ * j + δ) * z j = α * j + β := by
  refine ⟨cramerAlpha j₀ (z j₀) j₁ (z j₁) j₂ (z j₂),
    cramerBeta j₀ (z j₀) j₁ (z j₁) j₂ (z j₂),
    cramerGamma j₀ (z j₀) j₁ (z j₁) j₂ (z j₂),
    cramerDelta j₀ (z j₀) j₁ (z j₁) j₂ (z j₂), ?_, ?_, ?_, ?_⟩
  · rw [cramerGamma_eq]
    exact sub_ne_zero.mpr hnc
  · exact cramer_discriminant_ne_zero hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂
  · rw [cramer_discriminant_eq, Int.natAbs_neg]
  · intro j hjS
    exact (hitMatrix4_det_eq_zero_iff j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j)).mp (hdet j hjS)

/-- End-to-end divisor bound directly from vanishing `4 × 4` determinants
`det [1, j, z, j * z] = 0` with three non-collinear anchor hits having distinct
abscissas and distinct ordinates. -/
theorem card_le_two_mul_divisors_of_det_zero (S : Finset ℤ) (z : ℤ → ℤ) {j₀ j₁ j₂ : ℤ}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀))
    (hdet : ∀ j ∈ S, (hitMatrix4 j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j)).det = 0) :
    S.card ≤ 2 * (Nat.divisors
      ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
        (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs).card := by
  obtain ⟨α, β, γ, δ, hγ, hD, hnat, hrel⟩ :=
    cramer_extract S z hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂ hnc hdet
  rw [← hnat]
  exact card_le_two_mul_divisors hγ hD S z hrel

/-- Converse: any four integer points on a fractional-linear curve
`(γ * j + δ) * z = α * j + β` with `γ ≠ 0` have vanishing `hitMatrix` determinant. -/
theorem hitMatrix_det_eq_zero_of_mobius {α β γ δ : ℤ} (hγ : γ ≠ 0)
    (j z : Fin 4 → ℤ) (h : ∀ r : Fin 4, (γ * j r + δ) * z r = α * j r + β) :
    (hitMatrix j z).det = 0 := by
  have hmul : γ * (hitMatrix j z).det = 0 := by
    have h0 : γ * (j 0 * z 0) = α * j 0 + β - δ * z 0 := by linarith [h 0]
    have h1 : γ * (j 1 * z 1) = α * j 1 + β - δ * z 1 := by linarith [h 1]
    have h2 : γ * (j 2 * z 2) = α * j 2 + β - δ * z 2 := by linarith [h 2]
    have h3 : γ * (j 3 * z 3) = α * j 3 + β - δ * z 3 := by linarith [h 3]
    have hdet :
        (hitMatrix j z).det =
          (cramerGamma (j 0) (z 0) (j 1) (z 1) (j 2) (z 2) * j 3 +
              cramerDelta (j 0) (z 0) (j 1) (z 1) (j 2) (z 2)) * z 3 -
            (cramerAlpha (j 0) (z 0) (j 1) (z 1) (j 2) (z 2) * j 3 +
              cramerBeta (j 0) (z 0) (j 1) (z 1) (j 2) (z 2)) := by
      have heq : hitMatrix j z = hitMatrix4 (j 0) (z 0) (j 1) (z 1) (j 2) (z 2) (j 3) (z 3) := by
        ext r c
        fin_cases r <;> rfl
      rw [heq, hitMatrix4_det_eq]
    have hexp :
        γ * (hitMatrix j z).det =
          (j 1 * z 2 - j 2 * z 1 - j 0 * z 2 + j 2 * z 0 + j 0 * z 1 - j 1 * z 0) *
              (γ * (j 3 * z 3)) -
            (j 1 * z 3 - j 3 * z 1 - j 0 * z 3 + j 3 * z 0 + j 0 * z 1 - j 1 * z 0) *
              (γ * (j 2 * z 2)) +
            (j 2 * z 3 - j 3 * z 2 - j 0 * z 3 + j 3 * z 0 + j 0 * z 2 - j 2 * z 0) *
              (γ * (j 1 * z 1)) -
            (j 2 * z 3 - j 3 * z 2 - j 1 * z 3 + j 3 * z 1 + j 1 * z 2 - j 2 * z 1) *
              (γ * (j 0 * z 0)) := by
      rw [hdet]
      simp [cramerGamma, cramerDelta, cramerAlpha, cramerBeta, minor3, Matrix.det_fin_three,
        threeHitMatrix, hitRow, Fin.succAbove]
      ring
    rw [hexp, h0, h1, h2, h3]
    ring
  exact (mul_eq_zero.mp hmul).resolve_left hγ

end MobiusDivisors

end UnitMobiusDivisors

-- ===== NearMobius.lean =====
section UnitNearMobius
/-!
# Integer Rigidity for Approximate Grid Hits of a Fractional-Linear Curve

Formalizes the determinant perturbation and integer rigidity step of
`sprint/curvature.md` ("Integer rigidity of the hits"), linking directly to
`MobiusDivisors.hitMatrix4_det_eq` and `MobiusDivisors.card_le_two_mul_divisors_of_det_zero`.

Main results:
1. **Exact vanishing (`realHitMatrix_det_eq_zero_of_bilinear`,
   `realHitMatrix_det_eq_zero_of_mobius`, `realHitMatrix_det_eq_zero_of_affine_mobius`)**:
   the `4 × 4` determinant with rows `(1, j, y, j * y)` vanishes whenever the four
   points satisfy a nontrivial bilinear / fractional-linear relation over `ℝ`.
2. **Exact perturbation inequality (`abs_realHitMatrix_det_sub_le`)**:
   if `|j r| ≤ B`, `|y r| ≤ A`, `|z r| ≤ A`, and `|y r - z r| ≤ δ` for all `r : Fin 4`, then
   `|(realHitMatrix j z).det - (realHitMatrix j y).det| ≤ 48 * B ^ 2 * A * δ`.
3. **Integer rigidity (`hitMatrix_det_eq_zero_of_near_exact`,
   `hitMatrix4_det_eq_zero_of_near_exact`, `cramer_eq_of_near_exact`)**:
   if the exact real determinant vanishes and `48 * B ^ 2 * A * δ < 1` with integer `j, z`,
   then `|(hitMatrix j z).det| < 1` as a real number, hence the integer determinant vanishes
   and the Cramer fractional-linear relation from `MobiusDivisors.hitMatrix4_det_eq` holds
   exactly over `ℤ`.
4. **End-to-end divisor bound (`card_le_two_mul_divisors_of_near_mobius`)**:
   combines integer rigidity with `MobiusDivisors.card_le_two_mul_divisors_of_det_zero`.
-/

namespace NearMobius

/-! ### Real hit matrices and casting from `MobiusDivisors` -/

/-- Real row `(1, j, y, j * y)` of the bilinear fractional-linear matrix. -/
def realHitRow (j y : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => j
  | 2 => y
  | 3 => j * y

/-- The `4 × 4` real matrix with rows `(1, j r, y r, j r * y r)` for `r : Fin 4`. -/
def realHitMatrix (j y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r => realHitRow (j r) (y r)

/-- The `4 × 4` real matrix formed by four points `(j₀, y₀), ..., (j₃, y₃)`. -/
def realHitMatrix4 (j₀ y₀ j₁ y₁ j₂ y₂ j₃ y₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![realHitRow j₀ y₀, realHitRow j₁ y₁, realHitRow j₂ y₂, realHitRow j₃ y₃]

theorem realHitMatrix4_eq_realHitMatrix (j₀ y₀ j₁ y₁ j₂ y₂ j₃ y₃ : ℝ) :
    realHitMatrix4 j₀ y₀ j₁ y₁ j₂ y₂ j₃ y₃ =
      realHitMatrix ![j₀, j₁, j₂, j₃] ![y₀, y₁, y₂, y₃] := by
  ext r c
  fin_cases r <;> rfl

theorem map_hitMatrix_intCast (j z : Fin 4 → ℤ) :
    (MobiusDivisors.hitMatrix j z).map (Int.castRingHom ℝ) =
      realHitMatrix (fun r => (j r : ℝ)) (fun r => (z r : ℝ)) := by
  ext r c
  fin_cases c <;> simp [MobiusDivisors.hitMatrix, MobiusDivisors.hitRow,
    realHitMatrix, realHitRow]

theorem int_hitMatrix_det_cast (j z : Fin 4 → ℤ) :
    ((MobiusDivisors.hitMatrix j z).det : ℝ) =
      (realHitMatrix (fun r => (j r : ℝ)) (fun r => (z r : ℝ))).det := by
  rw [← map_hitMatrix_intCast j z]
  simpa using (Int.castRingHom ℝ).map_det (MobiusDivisors.hitMatrix j z)

theorem int_hitMatrix4_det_cast (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) :
    ((MobiusDivisors.hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃).det : ℝ) =
      (realHitMatrix4 (j₀ : ℝ) (z₀ : ℝ) (j₁ : ℝ) (z₁ : ℝ)
        (j₂ : ℝ) (z₂ : ℝ) (j₃ : ℝ) (z₃ : ℝ)).det := by
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix, realHitMatrix4_eq_realHitMatrix,
    int_hitMatrix_det_cast]
  congr 1
  ext r c
  fin_cases r <;> fin_cases c <;> simp [realHitMatrix, realHitRow]

/-! ### Exact determinant vanishing on fractional-linear curves over `ℝ` -/

/-- Any square matrix over `ℝ` with a nonzero right-kernel vector has determinant zero. -/
theorem det_eq_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {v : n → ℝ} (hv : v ≠ 0) (hMv : M.mulVec v = 0) :
    M.det = 0 := by
  have hsmul : M.det • v = 0 := by
    calc
      M.det • v = (M.det • (1 : Matrix n n ℝ)).mulVec v := by
        simp [Matrix.smul_mulVec]
      _ = (M.adjugate * M).mulVec v := by
        rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec v) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by
        rw [hMv, Matrix.mulVec_zero]
  have ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hall
    apply hv
    ext k
    by_contra hvk
    exact hall ⟨k, hvk⟩
  have hk0 : M.det * v k = 0 := by
    simpa using congrFun hsmul k
  exact (mul_eq_zero.mp hk0).resolve_right hk

/-- Four real points satisfying a nontrivial bilinear relation `(c * j + d) * y = a * j + b`
have vanishing `realHitMatrix` determinant. -/
theorem realHitMatrix_det_eq_zero_of_bilinear {a b c d : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (j y : Fin 4 → ℝ) (h : ∀ r : Fin 4, (c * j r + d) * y r = a * j r + b) :
    (realHitMatrix j y).det = 0 := by
  let v : Fin 4 → ℝ := ![-b, -a, d, c]
  have hv : v ≠ 0 := by
    intro h0
    have h0' : -b = 0 := by simpa [v] using congrFun h0 0
    have h1' : -a = 0 := by simpa [v] using congrFun h0 1
    have h2' : d = 0 := by simpa [v] using congrFun h0 2
    have h3' : c = 0 := by simpa [v] using congrFun h0 3
    rcases hne with ha | hb | hc | hd
    · exact ha (neg_eq_zero.mp h1')
    · exact hb (neg_eq_zero.mp h0')
    · exact hc h3'
    · exact hd h2'
  have hMv : (realHitMatrix j y).mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, realHitMatrix, realHitRow, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    linarith [h r]
  exact det_eq_zero_of_mulVec_eq_zero hv hMv

/-- Four real points on a rational fractional-linear curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`
have vanishing `realHitMatrix` determinant. -/
theorem realHitMatrix_det_eq_zero_of_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j y : Fin 4 → ℝ) (hq : ∀ r : Fin 4, q₀ + q₁ * j r ≠ 0)
    (hy : ∀ r : Fin 4, y r = (p₀ + p₁ * j r) / (q₀ + q₁ * j r)) :
    (realHitMatrix j y).det = 0 := by
  have hne : p₁ ≠ 0 ∨ p₀ ≠ 0 ∨ q₁ ≠ 0 ∨ q₀ ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨_, _, hq₁, hq₀⟩
    exact hq 0 (by simp [hq₀, hq₁])
  refine realHitMatrix_det_eq_zero_of_bilinear (a := p₁) (b := p₀) (c := q₁) (d := q₀) hne j y ?_
  intro r
  rw [hy r]
  have hqr : q₀ + q₁ * j r ≠ 0 := hq r
  calc
    (q₁ * j r + q₀) * ((p₀ + p₁ * j r) / (q₀ + q₁ * j r))
        = (q₀ + q₁ * j r) * ((p₀ + p₁ * j r) / (q₀ + q₁ * j r)) := by ring
    _ = p₀ + p₁ * j r := mul_div_cancel₀ _ hqr
    _ = p₁ * j r + p₀ := by ring

/-- Four real points obtained by affine rescaling `y = ((P₀ + P₁ * j) / (Z₀ + Z₁ * j) - a₀) / ε`
of a fractional-linear curve have vanishing `realHitMatrix` determinant. -/
theorem realHitMatrix_det_eq_zero_of_affine_mobius {P₀ P₁ Z₀ Z₁ a₀ ε : ℝ} (hε : ε ≠ 0)
    (j y : Fin 4 → ℝ) (hZ : ∀ r : Fin 4, Z₀ + Z₁ * j r ≠ 0)
    (hy : ∀ r : Fin 4, y r = ((P₀ + P₁ * j r) / (Z₀ + Z₁ * j r) - a₀) / ε) :
    (realHitMatrix j y).det = 0 := by
  refine realHitMatrix_det_eq_zero_of_mobius
    (p₀ := P₀ - a₀ * Z₀) (p₁ := P₁ - a₀ * Z₁) (q₀ := ε * Z₀) (q₁ := ε * Z₁) j y ?_ ?_
  · intro r
    have hmul : ε * Z₀ + ε * Z₁ * j r = ε * (Z₀ + Z₁ * j r) := by ring
    rw [hmul]
    exact mul_ne_zero hε (hZ r)
  · intro r
    rw [hy r]
    have hZr : Z₀ + Z₁ * j r ≠ 0 := hZ r
    have hden : ε * Z₀ + ε * Z₁ * j r ≠ 0 := by
      have hmul : ε * Z₀ + ε * Z₁ * j r = ε * (Z₀ + Z₁ * j r) := by ring
      rw [hmul]
      exact mul_ne_zero hε hZr
    rw [div_sub' hZr, div_div, div_eq_div_iff (mul_ne_zero hZr hε) hden]
    ring

/-! ### Exact `24`-term Leibniz perturbation inequality -/

/-- Explicit `24`-term Leibniz expansion of `det [1, j, y, j * y]`. -/
theorem realHitMatrix_det_eq_sum (j y : Fin 4 → ℝ) :
    (realHitMatrix j y).det =
      ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (j (σ 1) * j (σ 3) * (y (σ 2) * y (σ 3))) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
  simp only [realHitMatrix, realHitRow]
  ring

/-- Difference of two `realHitMatrix` determinants with shared abscissas `j`. -/
theorem realHitMatrix_det_sub_eq_sum (j y z : Fin 4 → ℝ) :
    (realHitMatrix j z).det - (realHitMatrix j y).det =
      ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (j (σ 1) * j (σ 3) * (z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3))) := by
  rw [realHitMatrix_det_eq_sum j z, realHitMatrix_det_eq_sum j y, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _
  ring

private lemma abs_sign_cast (σ : Equiv.Perm (Fin 4)) :
    |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A δ : ℝ}
    (ha₁ : |a₁| ≤ A) (hb₂ : |b₂| ≤ A)
    (h₁ : |a₁ - b₁| ≤ δ) (h₂ : |a₂ - b₂| ≤ δ) :
    |b₁ * b₂ - a₁ * a₂| ≤ 2 * A * δ := by
  have hA : 0 ≤ A := le_trans (abs_nonneg a₁) ha₁
  have hδ : 0 ≤ δ := le_trans (abs_nonneg (a₁ - b₁)) h₁
  have hsplit : b₁ * b₂ - a₁ * a₂ = (b₁ - a₁) * b₂ + a₁ * (b₂ - a₂) := by ring
  rw [hsplit]
  calc
    |(b₁ - a₁) * b₂ + a₁ * (b₂ - a₂)|
        ≤ |(b₁ - a₁) * b₂| + |a₁ * (b₂ - a₂)| := abs_add_le _ _
    _ = |b₁ - a₁| * |b₂| + |a₁| * |b₂ - a₂| := by rw [abs_mul, abs_mul]
    _ = |a₁ - b₁| * |b₂| + |a₁| * |a₂ - b₂| := by rw [abs_sub_comm b₁ a₁, abs_sub_comm b₂ a₂]
    _ ≤ δ * A + A * δ := by
      gcongr
    _ = 2 * A * δ := by ring

/-- Exact polynomial perturbation inequality for four rows `(1, j, y, j * y)` vs `(1, j, z, j * z)`:
if `|j r| ≤ B`, `|y r| ≤ A`, `|z r| ≤ A`, and `|y r - z r| ≤ δ` for all `r : Fin 4`, then
`|(realHitMatrix j z).det - (realHitMatrix j y).det| ≤ 48 * B ^ 2 * A * δ`. -/
theorem abs_realHitMatrix_det_sub_le (j y z : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |j r| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |z r| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - z r| ≤ δ) :
    |(realHitMatrix j z).det - (realHitMatrix j y).det| ≤ 48 * B ^ 2 * A * δ := by
  have hB : 0 ≤ B := le_trans (abs_nonneg (j 0)) (hj 0)
  have hA : 0 ≤ A := le_trans (abs_nonneg (y 0)) (hy 0)
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg (y 0 - z 0)) (hδ 0)
  rw [realHitMatrix_det_sub_eq_sum]
  calc
    |∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (j (σ 1) * j (σ 3) * (z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3)))|
        ≤ ∑ σ : Equiv.Perm (Fin 4),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (j (σ 1) * j (σ 3) * (z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (B ^ 2 * (2 * A * δ)) := by
      refine Finset.sum_le_sum ?_
      intro σ _
      rw [abs_mul, abs_sign_cast, one_mul, abs_mul, abs_mul]
      have hjj : |j (σ 1)| * |j (σ 3)| ≤ B ^ 2 := by
        calc
          |j (σ 1)| * |j (σ 3)| ≤ B * B :=
            mul_le_mul (hj (σ 1)) (hj (σ 3)) (abs_nonneg _) hB
          _ = B ^ 2 := (sq B).symm
      have hyz : |z (σ 2) * z (σ 3) - y (σ 2) * y (σ 3)| ≤ 2 * A * δ :=
        abs_mul_sub_mul_le (hy (σ 2)) (hz (σ 3)) (hδ (σ 2)) (hδ (σ 3))
      exact mul_le_mul hjj hyz (abs_nonneg _) (sq_nonneg B)
    _ = ((Finset.univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) * (B ^ 2 * (2 * A * δ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 48 * B ^ 2 * A * δ := by
      have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rfl
      rw [hcard]
      norm_num
      ring

/-- Perturbation bound when the exact determinant `(realHitMatrix j y).det` vanishes. -/
theorem abs_realHitMatrix_det_le_of_det_eq_zero (j y z : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |j r| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |z r| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - z r| ≤ δ)
    (hdet0 : (realHitMatrix j y).det = 0) :
    |(realHitMatrix j z).det| ≤ 48 * B ^ 2 * A * δ := by
  have h := abs_realHitMatrix_det_sub_le j y z hj hy hz hδ
  simpa [hdet0] using h

/-- Strict `< 1` determinant bound when the exact determinant vanishes and
`48 * B ^ 2 * A * δ < 1`. -/
theorem abs_realHitMatrix_det_lt_one_of_det_eq_zero (j y z : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |j r| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |z r| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - z r| ≤ δ)
    (hdet0 : (realHitMatrix j y).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    |(realHitMatrix j z).det| < 1 :=
  lt_of_le_of_lt (abs_realHitMatrix_det_le_of_det_eq_zero j y z hj hy hz hδ hdet0) hsmall

/-! ### Integer rigidity and connection to `MobiusDivisors` -/

/-- Any integer whose real absolute value is strictly less than `1` is zero. -/
theorem int_eq_zero_of_abs_cast_lt_one {n : ℤ} (h : |(n : ℝ)| < 1) : n = 0 := by
  have h1 : ((|n| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    simpa [Int.cast_abs] using h
  have h2 : |n| < 1 := Int.cast_lt.mp h1
  have h3 := abs_lt.mp h2
  linarith

/-- Integer determinant vanishing for 4 approximate grid hits whenever the exact real
determinant vanishes and `48 * B ^ 2 * A * δ < 1`. -/
theorem hitMatrix_det_eq_zero_of_near_exact (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix (fun r => (j r : ℝ)) y).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 := by
  apply int_eq_zero_of_abs_cast_lt_one
  rw [int_hitMatrix_det_cast]
  exact abs_realHitMatrix_det_lt_one_of_det_eq_zero
    (fun r => (j r : ℝ)) y (fun r => (z r : ℝ)) hj hy hz hδ hdet0 hsmall

/-- Integer determinant vanishing for 4 approximate grid hits of a real bilinear curve. -/
theorem hitMatrix_det_eq_zero_of_near_bilinear {a b c d : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hrel : ∀ r : Fin 4, (c * (j r : ℝ) + d) * y r = a * (j r : ℝ) + b)
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 :=
  hitMatrix_det_eq_zero_of_near_exact j z y hj hy hz hδ
    (realHitMatrix_det_eq_zero_of_bilinear hne (fun r => (j r : ℝ)) y hrel) hsmall

/-- Integer determinant vanishing for 4 approximate grid hits of a rational fractional-linear
curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`. -/
theorem hitMatrix_det_eq_zero_of_near_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hq : ∀ r : Fin 4, q₀ + q₁ * (j r : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4, y r = (p₀ + p₁ * (j r : ℝ)) / (q₀ + q₁ * (j r : ℝ)))
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 :=
  hitMatrix_det_eq_zero_of_near_exact j z y hj hy hz hδ
    (realHitMatrix_det_eq_zero_of_mobius (fun r => (j r : ℝ)) y hq hcurve) hsmall

/-- Integer determinant vanishing for 4 approximate grid hits of an affine-rescaled
fractional-linear curve `y = ((P₀ + P₁ * j) / (Z₀ + Z₁ * j) - a₀) / ε`. -/
theorem hitMatrix_det_eq_zero_of_near_affine_mobius {P₀ P₁ Z₀ Z₁ a₀ ε : ℝ} (hε : ε ≠ 0)
    (j z : Fin 4 → ℤ) (y : Fin 4 → ℝ) {B A δ : ℝ}
    (hZ : ∀ r : Fin 4, Z₀ + Z₁ * (j r : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4, y r = ((P₀ + P₁ * (j r : ℝ)) / (Z₀ + Z₁ * (j r : ℝ)) - a₀) / ε)
    (hj : ∀ r : Fin 4, |(j r : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |y r| ≤ A)
    (hz : ∀ r : Fin 4, |(z r : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |y r - (z r : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix j z).det = 0 :=
  hitMatrix_det_eq_zero_of_near_exact j z y hj hy hz hδ
    (realHitMatrix_det_eq_zero_of_affine_mobius hε (fun r => (j r : ℝ)) y hZ hcurve) hsmall

/-! ### Explicit link to `MobiusDivisors.hitMatrix4_det_eq` and divisor bounds -/

/-- Quantitative Cramer residual bound obtained by combining `abs_realHitMatrix_det_le_of_det_eq_zero`
with `MobiusDivisors.hitMatrix4_det_eq`. -/
theorem abs_cramer_residual_le_of_near_exact
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix4 (j₀ : ℝ) y₀ (j₁ : ℝ) y₁ (j₂ : ℝ) y₂ (j₃ : ℝ) y₃).det = 0) :
    |(((MobiusDivisors.cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
          MobiusDivisors.cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₃ -
        (MobiusDivisors.cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
          MobiusDivisors.cramerBeta j₀ z₀ j₁ z₁ j₂ z₂) : ℤ) : ℝ)| ≤ 48 * B ^ 2 * A * δ := by
  rw [← MobiusDivisors.hitMatrix4_det_eq j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃,
    MobiusDivisors.hitMatrix4_eq_hitMatrix, int_hitMatrix_det_cast]
  have hdet0' :
      (realHitMatrix (fun r => ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)) ![y₀, y₁, y₂, y₃]).det = 0 := by
    rw [realHitMatrix4_eq_realHitMatrix] at hdet0
    convert hdet0 using 2
    ext r c
    fin_cases r <;> fin_cases c <;> simp [realHitMatrix, realHitRow]
  exact abs_realHitMatrix_det_le_of_det_eq_zero
    (fun r => ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ))
    ![y₀, y₁, y₂, y₃]
    (fun r => ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ))
    hj hy hz hδ hdet0'

/-- Vanishing of `MobiusDivisors.hitMatrix4` for four approximate integer grid hits
when the exact real determinant vanishes and `48 * B ^ 2 * A * δ < 1`. -/
theorem hitMatrix4_det_eq_zero_of_near_exact
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix4 (j₀ : ℝ) y₀ (j₁ : ℝ) y₁ (j₂ : ℝ) y₂ (j₃ : ℝ) y₃).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃).det = 0 := by
  apply int_eq_zero_of_abs_cast_lt_one
  rw [MobiusDivisors.hitMatrix4_det_eq]
  exact lt_of_le_of_lt
    (abs_cramer_residual_le_of_near_exact j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ y₀ y₁ y₂ y₃ hj hy hz hδ hdet0)
    hsmall

/-- Exact integer Cramer fractional-linear relation for four approximate grid hits,
via `MobiusDivisors.hitMatrix4_det_eq`. -/
theorem cramer_eq_of_near_exact
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hdet0 : (realHitMatrix4 (j₀ : ℝ) y₀ (j₁ : ℝ) y₁ (j₂ : ℝ) y₂ (j₃ : ℝ) y₃).det = 0)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₃ =
      MobiusDivisors.cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ := by
  have hdet := hitMatrix4_det_eq_zero_of_near_exact j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ y₀ y₁ y₂ y₃
    hj hy hz hδ hdet0 hsmall
  rw [MobiusDivisors.hitMatrix4_det_eq, sub_eq_zero] at hdet
  exact hdet

/-- Vanishing of `MobiusDivisors.hitMatrix4` for four approximate integer grid hits on a
real fractional-linear curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`. -/
theorem hitMatrix4_det_eq_zero_of_near_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hq : ∀ r : Fin 4, q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4,
      ![y₀, y₁, y₂, y₃] r =
        (p₀ + p₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)) /
          (q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)))
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.hitMatrix4 j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃).det = 0 := by
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
  exact hitMatrix_det_eq_zero_of_near_mobius
    ![j₀, j₁, j₂, j₃] ![z₀, z₁, z₂, z₃] ![y₀, y₁, y₂, y₃]
    hq hcurve hj hy hz hδ hsmall

/-- Exact integer Cramer fractional-linear relation for four approximate grid hits on a
real fractional-linear curve `y = (p₀ + p₁ * j) / (q₀ + q₁ * j)`. -/
theorem cramer_eq_of_near_mobius {p₀ p₁ q₀ q₁ : ℝ}
    (j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ : ℤ) (y₀ y₁ y₂ y₃ : ℝ) {B A δ : ℝ}
    (hq : ∀ r : Fin 4, q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ) ≠ 0)
    (hcurve : ∀ r : Fin 4,
      ![y₀, y₁, y₂, y₃] r =
        (p₀ + p₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)) /
          (q₀ + q₁ * ((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)))
    (hj : ∀ r : Fin 4, |((![j₀, j₁, j₂, j₃] r : ℤ) : ℝ)| ≤ B)
    (hy : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r| ≤ A)
    (hz : ∀ r : Fin 4, |((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ A)
    (hδ : ∀ r : Fin 4, |![y₀, y₁, y₂, y₃] r - ((![z₀, z₁, z₂, z₃] r : ℤ) : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1) :
    (MobiusDivisors.cramerGamma j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerDelta j₀ z₀ j₁ z₁ j₂ z₂) * z₃ =
      MobiusDivisors.cramerAlpha j₀ z₀ j₁ z₁ j₂ z₂ * j₃ +
        MobiusDivisors.cramerBeta j₀ z₀ j₁ z₁ j₂ z₂ := by
  have hdet := hitMatrix4_det_eq_zero_of_near_mobius
    j₀ z₀ j₁ z₁ j₂ z₂ j₃ z₃ y₀ y₁ y₂ y₃ hq hcurve hj hy hz hδ hsmall
  rw [MobiusDivisors.hitMatrix4_det_eq, sub_eq_zero] at hdet
  exact hdet

/-- End-to-end finite hit bound for approximate grid hits of a real fractional-linear curve:
under uniform bounds `|j| ≤ B`, `|y j|, |z j| ≤ A`, `|y j - z j| ≤ δ` with `48 * B ^ 2 * A * δ < 1`,
any set `S` of approximate hits containing three non-collinear anchor hits with distinct abscissas
and distinct ordinates satisfies the `MobiusDivisors` divisor bound. -/
theorem card_le_two_mul_divisors_of_near_mobius {p₀ p₁ q₀ q₁ B A δ : ℝ}
    (S : Finset ℤ) (z : ℤ → ℤ) (y : ℤ → ℝ)
    (hq : ∀ j ∈ S, q₀ + q₁ * (j : ℝ) ≠ 0)
    (hcurve : ∀ j ∈ S, y j = (p₀ + p₁ * (j : ℝ)) / (q₀ + q₁ * (j : ℝ)))
    (hj : ∀ j ∈ S, |(j : ℝ)| ≤ B)
    (hy : ∀ j ∈ S, |y j| ≤ A)
    (hz : ∀ j ∈ S, |(z j : ℝ)| ≤ A)
    (hδ : ∀ j ∈ S, |y j - (z j : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1)
    {j₀ j₁ j₂ : ℤ} (h0 : j₀ ∈ S) (h1 : j₁ ∈ S) (h2 : j₂ ∈ S)
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀)) :
    S.card ≤ 2 * (Nat.divisors
      ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
        (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs).card := by
  refine MobiusDivisors.card_le_two_mul_divisors_of_det_zero S z
    hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂ hnc ?_
  intro j hjS
  refine hitMatrix4_det_eq_zero_of_near_mobius (p₀ := p₀) (p₁ := p₁) (q₀ := q₀) (q₁ := q₁)
    j₀ (z j₀) j₁ (z j₁) j₂ (z j₂) j (z j) (y j₀) (y j₁) (y j₂) (y j)
    ?_ ?_ ?_ ?_ ?_ ?_ hsmall
  · intro r; fin_cases r <;> simp [hq j₀ h0, hq j₁ h1, hq j₂ h2, hq j hjS]
  · intro r; fin_cases r <;> simp [hcurve j₀ h0, hcurve j₁ h1, hcurve j₂ h2, hcurve j hjS]
  · intro r; fin_cases r <;> simp [hj j₀ h0, hj j₁ h1, hj j₂ h2, hj j hjS]
  · intro r; fin_cases r <;> simp [hy j₀ h0, hy j₁ h1, hy j₂ h2, hy j hjS]
  · intro r; fin_cases r <;> simp [hz j₀ h0, hz j₁ h1, hz j₂ h2, hz j hjS]
  · intro r; fin_cases r <;> simp [hδ j₀ h0, hδ j₁ h1, hδ j₂ h2, hδ j hjS]

/-- End-to-end finite hit bound for approximate grid hits of an affine-rescaled
fractional-linear curve `y j = ((P₀ + P₁ * j) / (Z₀ + Z₁ * j) - a₀) / ε`, matching
`sprint/curvature.md` directly. -/
theorem card_le_two_mul_divisors_of_near_affine_mobius {P₀ P₁ Z₀ Z₁ a₀ ε B A δ : ℝ}
    (hε : ε ≠ 0) (S : Finset ℤ) (z : ℤ → ℤ) (y : ℤ → ℝ)
    (hZ : ∀ j ∈ S, Z₀ + Z₁ * (j : ℝ) ≠ 0)
    (hcurve : ∀ j ∈ S, y j = ((P₀ + P₁ * (j : ℝ)) / (Z₀ + Z₁ * (j : ℝ)) - a₀) / ε)
    (hj : ∀ j ∈ S, |(j : ℝ)| ≤ B)
    (hy : ∀ j ∈ S, |y j| ≤ A)
    (hz : ∀ j ∈ S, |(z j : ℝ)| ≤ A)
    (hδ : ∀ j ∈ S, |y j - (z j : ℝ)| ≤ δ)
    (hsmall : 48 * B ^ 2 * A * δ < 1)
    {j₀ j₁ j₂ : ℤ} (h0 : j₀ ∈ S) (h1 : j₁ ∈ S) (h2 : j₂ ∈ S)
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) (hj₁₂ : j₁ ≠ j₂)
    (hz₀₁ : z j₀ ≠ z j₁) (hz₀₂ : z j₀ ≠ z j₂) (hz₁₂ : z j₁ ≠ z j₂)
    (hnc : (j₁ - j₀) * (z j₂ - z j₀) ≠ (j₂ - j₀) * (z j₁ - z j₀)) :
    S.card ≤ 2 * (Nat.divisors
      ((j₁ - j₀) * (j₂ - j₀) * (j₂ - j₁) *
        (z j₁ - z j₀) * (z j₂ - z j₀) * (z j₂ - z j₁)).natAbs).card := by
  refine MobiusDivisors.card_le_two_mul_divisors_of_det_zero S z
    hj₀₁ hj₀₂ hj₁₂ hz₀₁ hz₀₂ hz₁₂ hnc ?_
  intro j hjS
  rw [MobiusDivisors.hitMatrix4_eq_hitMatrix]
  refine hitMatrix_det_eq_zero_of_near_affine_mobius
    (P₀ := P₀) (P₁ := P₁) (Z₀ := Z₀) (Z₁ := Z₁) (a₀ := a₀) hε
    ![j₀, j₁, j₂, j] ![z j₀, z j₁, z j₂, z j] ![y j₀, y j₁, y j₂, y j]
    ?_ ?_ ?_ ?_ ?_ ?_ hsmall
  · intro r; fin_cases r <;> simp [hZ j₀ h0, hZ j₁ h1, hZ j₂ h2, hZ j hjS]
  · intro r; fin_cases r <;> simp [hcurve j₀ h0, hcurve j₁ h1, hcurve j₂ h2, hcurve j hjS]
  · intro r; fin_cases r <;> simp [hj j₀ h0, hj j₁ h1, hj j₂ h2, hj j hjS]
  · intro r; fin_cases r <;> simp [hy j₀ h0, hy j₁ h1, hy j₂ h2, hy j hjS]
  · intro r; fin_cases r <;> simp [hz j₀ h0, hz j₁ h1, hz j₂ h2, hz j hjS]
  · intro r; fin_cases r <;> simp [hδ j₀ h0, hδ j₁ h1, hδ j₂ h2, hδ j hjS]

end NearMobius

end UnitNearMobius

-- ===== ExpEliminate.lean =====
section UnitExpEliminate
/-!
# Signed Two-Block Elimination for Exponential Mixtures

Formalizes the signed two-block elimination argument from Section 2 of
`sprint/scalar_depth.md` with exact finite sums and no hidden assumptions.

Given two nonempty finite row blocks `I` and `L` with cuts `θ` and `φ` separated by
`|φ l - θ i| ≥ δ > 0`, nonnegative kernels `K₁` and `K₂` (specialized to
`Real.exp (q₁ i * y j)` and `Real.exp (q₂ l * y j)`), and coefficient vectors `lam, mu`:

1. Eliminating the unknown node value `v` between the two signed block sums yields the
   exact cross-mixture identity (`elimination_identity`, `exp_elimination_identity`):
   `(∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l) -
    (∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l) =
    ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)`.
2. When both per-block weighted maxima `M_λ = max_{i ∈ I} |lam i| K₁ i` and
   `M_μ = max_{l ∈ L} |mu l| K₂ l` are at least `1` (automatic for supnorm-one `lam, mu`
   and kernels `≥ 1`, such as `exp (q * y)` with `q * y ≥ 0`), a single-node relative
   lower bound `ε` on the product mixture forces the sharp quantitative witness bound
   `ε * δ / (|I| + |L|) ≤ max |S₁| |S₂|` (`kernel_witness_lower_bound`), and for
   `|I|, |L| ≤ h` and `2 * h * η < ε * δ` forces some single-block sum to have absolute
   value `≥ η` (`kernel_exists_block_abs_ge`, `exp_exists_block_abs_ge`).
3. Assuming the relative univariate exponential inequality `RelExpLowerBound` (Section 1,
   eq. (2)) for the cross exponents `q₁ i + q₂ l`, at least one of the two blocks
   satisfies the uniform `ℓ_∞` lower bound with constant `η` whenever `2 * h * η ≤ ε * δ`
   (`exp_two_block_dichotomy`, `kernel_two_block_dichotomy`).
-/

namespace ExpEliminate

open Finset

/-- Relative lower bound for a finite kernel mixture over index set `U` and node set `J`:
every nonzero coefficient vector `c` attains relative size at least `ε` at some node `j ∈ J`. -/
def RelKernelLowerBound {ι γ : Type*}
    (U : Finset ι) (hU : U.Nonempty) (J : Finset γ) (K : ι → γ → ℝ) (ε : ℝ) : Prop :=
  ∀ c : ι → ℝ, (∃ u ∈ U, c u ≠ 0) →
    ∃ j ∈ J,
      ε * U.sup' hU (fun u => |c u| * K u j) ≤ |∑ u ∈ U, c u * K u j|

/-- Relative univariate exponential inequality (Section 1, eq. (2)) for exponents `x` on `U`
and nodes `y` on `J`. -/
def RelExpLowerBound {ι γ : Type*}
    (U : Finset ι) (hU : U.Nonempty) (J : Finset γ) (x : ι → ℝ) (y : γ → ℝ) (ε : ℝ) : Prop :=
  RelKernelLowerBound U hU J (fun u j => Real.exp (x u * y j)) ε

/-- Exact algebraic two-block elimination identity canceling the unknown value `v`. -/
theorem elimination_identity {α β : Type*}
    (I : Finset α) (L : Finset β)
    (lam θ K₁ : α → ℝ) (mu φ K₂ : β → ℝ) (v : ℝ) :
    (∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l) -
      (∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l) =
    ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l) := by
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  ring

/-- Exponential-kernel specialization of `elimination_identity`, combining
`exp (q₁ i * y) * exp (q₂ l * y) = exp ((q₁ i + q₂ l) * y)`. -/
theorem exp_elimination_identity {α β : Type*}
    (I : Finset α) (L : Finset β)
    (lam θ q₁ : α → ℝ) (mu φ q₂ : β → ℝ) (v y : ℝ) :
    (∑ i ∈ I, lam i * (v - θ i) * Real.exp (q₁ i * y)) *
        (∑ l ∈ L, mu l * Real.exp (q₂ l * y)) -
      (∑ i ∈ I, lam i * Real.exp (q₁ i * y)) *
        (∑ l ∈ L, mu l * (v - φ l) * Real.exp (q₂ l * y)) =
    ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * Real.exp ((q₁ i + q₂ l) * y) := by
  rw [elimination_identity]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [← Real.exp_add, ← add_mul]

/-- Triangle-inequality bound for a nonnegative-kernel weighted sum in terms of its
maximum term. -/
theorem abs_sum_mul_le_card_mul_sup {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c K : α → ℝ}
    (hK : ∀ i ∈ I, 0 ≤ K i) :
    |∑ i ∈ I, c i * K i| ≤ (I.card : ℝ) * I.sup' hI (fun i => |c i| * K i) := by
  calc |∑ i ∈ I, c i * K i|
      ≤ ∑ i ∈ I, |c i * K i| := abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ I, |c i| * K i := by
        refine sum_congr rfl fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hK i hi)]
    _ ≤ ∑ _i ∈ I, I.sup' hI (fun i => |c i| * K i) :=
        sum_le_sum fun i hi => le_sup' (fun i => |c i| * K i) hi
    _ = (I.card : ℝ) * I.sup' hI (fun i => |c i| * K i) := by
        simp [nsmul_eq_mul]

/-- Pointwise upper bound on the eliminated cross-mixture sum in terms of the two
single-block signed sums and their per-block weighted maxima. -/
theorem abs_cross_sum_le {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {v : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l) :
    |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| ≤
      |∑ i ∈ I, lam i * (v - θ i) * K₁ i| *
          ((L.card : ℝ) * L.sup' hL (fun l => |mu l| * K₂ l)) +
        |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
          ((I.card : ℝ) * I.sup' hI (fun i => |lam i| * K₁ i)) := by
  rw [← elimination_identity I L lam θ K₁ mu φ K₂ v]
  have hE₁ := abs_sum_mul_le_card_mul_sup hI hK₁ (c := lam)
  have hE₂ := abs_sum_mul_le_card_mul_sup hL hK₂ (c := mu)
  calc |((∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l)) -
          ((∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l))|
      ≤ |(∑ i ∈ I, lam i * (v - θ i) * K₁ i) * (∑ l ∈ L, mu l * K₂ l)| +
          |(∑ i ∈ I, lam i * K₁ i) * (∑ l ∈ L, mu l * (v - φ l) * K₂ l)| :=
        abs_sub _ _
    _ = |∑ i ∈ I, lam i * (v - θ i) * K₁ i| * |∑ l ∈ L, mu l * K₂ l| +
          |∑ l ∈ L, mu l * (v - φ l) * K₂ l| * |∑ i ∈ I, lam i * K₁ i| := by
        rw [abs_mul, abs_mul, mul_comm |∑ i ∈ I, lam i * K₁ i|]
    _ ≤ |∑ i ∈ I, lam i * (v - θ i) * K₁ i| *
            ((L.card : ℝ) * L.sup' hL (fun l => |mu l| * K₂ l)) +
          |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
            ((I.card : ℝ) * I.sup' hI (fun i => |lam i| * K₁ i)) := by
        gcongr

/-- When both per-block weighted maxima are at least `1`, the eliminated cross-mixture
is bounded by `(|I| + |L|) * max(|S₁|, |S₂|) * (M_λ * M_μ)`. -/
theorem abs_cross_sum_le_mul_max {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {v : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l)
    (hM₁ : 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i))
    (hM₂ : 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l)) :
    |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| ≤
      ((I.card : ℝ) + (L.card : ℝ)) *
        max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
        (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) := by
  set M₁ := I.sup' hI (fun i => |lam i| * K₁ i)
  set M₂ := L.sup' hL (fun l => |mu l| * K₂ l)
  set S₁ := |∑ i ∈ I, lam i * (v - θ i) * K₁ i|
  set S₂ := |∑ l ∈ L, mu l * (v - φ l) * K₂ l|
  have hM₁_nonneg : 0 ≤ M₁ := by linarith
  have hM₂_nonneg : 0 ≤ M₂ := by linarith
  have hS₁_le : S₁ ≤ max S₁ S₂ := le_max_left S₁ S₂
  have hS₂_le : S₂ ≤ max S₁ S₂ := le_max_right S₁ S₂
  have hSmax_nonneg : 0 ≤ max S₁ S₂ := le_trans (abs_nonneg _) hS₁_le
  have hM₂_le : M₂ ≤ M₁ * M₂ := by nlinarith
  have hM₁_le : M₁ ≤ M₁ * M₂ := by nlinarith
  have hbase := abs_cross_sum_le hI hL hK₁ hK₂ (lam := lam) (θ := θ) (mu := mu) (φ := φ) (v := v)
  have h1 : S₁ * ((L.card : ℝ) * M₂) ≤ (L.card : ℝ) * max S₁ S₂ * (M₁ * M₂) := by
    have hL0 : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
    have : S₁ * ((L.card : ℝ) * M₂) ≤ max S₁ S₂ * ((L.card : ℝ) * (M₁ * M₂)) := by
      gcongr
    linarith
  have h2 : S₂ * ((I.card : ℝ) * M₁) ≤ (I.card : ℝ) * max S₁ S₂ * (M₁ * M₂) := by
    have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have : S₂ * ((I.card : ℝ) * M₁) ≤ max S₁ S₂ * ((I.card : ℝ) * (M₁ * M₂)) := by
      gcongr
    linarith
  linarith

/-- Lower bound on the largest absolute summand of the eliminated cross-mixture:
if `|φ l - θ i| ≥ δ` across `I × L`, then the maximum cross term is at least `δ * M_λ * M_μ`. -/
theorem delta_mul_sup_le_cross_sup {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {δ : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|) :
    δ * (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) ≤
      (I ×ˢ L).sup' (hI.product hL)
        (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) := by
  obtain ⟨i, hi, hi_eq⟩ := exists_mem_eq_sup' hI (fun i => |lam i| * K₁ i)
  obtain ⟨l, hl, hl_eq⟩ := exists_mem_eq_sup' hL (fun l => |mu l| * K₂ l)
  rw [hi_eq, hl_eq]
  have hterm₁ : 0 ≤ |lam i| * K₁ i := mul_nonneg (abs_nonneg _) (hK₁ i hi)
  have hterm₂ : 0 ≤ |mu l| * K₂ l := mul_nonneg (abs_nonneg _) (hK₂ l hl)
  have hprod_nonneg : 0 ≤ (|lam i| * K₁ i) * (|mu l| * K₂ l) := mul_nonneg hterm₁ hterm₂
  have hstep :
      δ * ((|lam i| * K₁ i) * (|mu l| * K₂ l)) ≤
        |φ l - θ i| * ((|lam i| * K₁ i) * (|mu l| * K₂ l)) :=
    mul_le_mul_of_nonneg_right (hδ i hi l hl) hprod_nonneg
  have hrewrite :
      |φ l - θ i| * ((|lam i| * K₁ i) * (|mu l| * K₂ l)) =
        |lam i * mu l * (φ l - θ i)| * (K₁ i * K₂ l) := by
    rw [abs_mul, abs_mul]
    ring
  rw [hrewrite] at hstep
  have hmem : (i, l) ∈ I ×ˢ L := mem_product.mpr ⟨hi, hl⟩
  exact hstep.trans (le_sup'
    (fun p : α × β => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) hmem)

/-- A kernel bounded below by `1` preserves or increases the `ℓ_∞` norm of coefficients. -/
theorem sup_abs_le_sup_mul {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c K : α → ℝ}
    (hK : ∀ i ∈ I, 1 ≤ K i) :
    I.sup' hI (fun i => |c i|) ≤ I.sup' hI (fun i => |c i| * K i) := by
  refine sup'_le hI _ fun i hi => ?_
  calc |c i| = |c i| * 1 := (mul_one _).symm
    _ ≤ |c i| * K i := mul_le_mul_of_nonneg_left (hK i hi) (abs_nonneg _)
    _ ≤ I.sup' hI (fun i => |c i| * K i) := le_sup' (fun i => |c i| * K i) hi

/-- Supnorm-one coefficients weighted by a kernel `≥ 1` have weighted maximum `≥ 1`. -/
theorem one_le_sup_mul_of_sup_abs_eq_one {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c K : α → ℝ}
    (hc : I.sup' hI (fun i => |c i|) = 1) (hK : ∀ i ∈ I, 1 ≤ K i) :
    1 ≤ I.sup' hI (fun i => |c i| * K i) := by
  rw [← hc]
  exact sup_abs_le_sup_mul hI hK

/-- Sharp quantitative single-node witness lower bound for general nonnegative kernels:
a relative lower bound `ε` on the eliminated cross-mixture forces
`ε * δ / (|I| + |L|) ≤ max(|S₁|, |S₂|)`. -/
theorem kernel_witness_lower_bound {α β : Type*}
    {I : Finset α} {L : Finset β} (hI : I.Nonempty) (hL : L.Nonempty)
    {lam θ K₁ : α → ℝ} {mu φ K₂ : β → ℝ} {v δ ε : ℝ}
    (hK₁ : ∀ i ∈ I, 0 ≤ K₁ i) (hK₂ : ∀ l ∈ L, 0 ≤ K₂ l)
    (hM₁ : 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i))
    (hM₂ : 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l))
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ε * (I ×ˢ L).sup' (hI.product hL)
        (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) ≤
      |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)|) :
    ε * δ / ((I.card : ℝ) + (L.card : ℝ)) ≤
      max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) + (L.card : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
    linarith
  rw [div_le_iff₀ hcard_pos]
  by_cases hε : 0 ≤ ε
  · have hM_pos :
        0 < I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l) := by
      nlinarith
    have hlow :
        ε * δ * (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) ≤
          |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| := by
      calc ε * δ *
              (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l))
          = ε * (δ *
              (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l))) := by
            ring
        _ ≤ ε * (I ×ˢ L).sup' (hI.product hL)
              (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 * K₂ p.2)) :=
            mul_le_mul_of_nonneg_left (delta_mul_sup_le_cross_sup hI hL hK₁ hK₂ hδ) hε
        _ ≤ |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i * K₂ l)| := hrel
    have hup := abs_cross_sum_le_mul_max hI hL hK₁ hK₂ hM₁ hM₂
      (lam := lam) (θ := θ) (mu := mu) (φ := φ) (v := v)
    have hcomb :
        ε * δ * (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) ≤
          max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
            ((I.card : ℝ) + (L.card : ℝ)) *
            (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) := by
      calc _ ≤ ((I.card : ℝ) + (L.card : ℝ)) *
                max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| *
                (I.sup' hI (fun i => |lam i| * K₁ i) * L.sup' hL (fun l => |mu l| * K₂ l)) :=
            hlow.trans hup
        _ = _ := by ring
    exact le_of_mul_le_mul_right hcomb hM_pos
  · have hε_neg : ε ≤ 0 := le_of_not_ge hε
    have hlhs : ε * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε_neg hδ_nonneg
    have hmax_nonneg :
        0 ≤ max |∑ i ∈ I, lam i * (v - θ i) * K₁ i| |∑ l ∈ L, mu l * (v - φ l) * K₂ l| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    exact hlhs.trans (mul_nonneg hmax_nonneg hcard_pos.le)

/-- Multi-node quantitative witness lower bound for general nonnegative kernels with block
sizes bounded by `h`: `∃ j ∈ J, ε * δ / (2 * h) ≤ max(|S₁ j|, |S₂ j|)`. -/
theorem kernel_exists_block_witness {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ : α → ℝ} {mu φ : β → ℝ} {v : γ → ℝ}
    {K₁ : α → γ → ℝ} {K₂ : β → γ → ℝ} {δ ε : ℝ}
    (hK₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ K₁ i j)
    (hK₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ K₂ l j)
    (hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i j))
    (hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l j))
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 j * K₂ p.2 j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i j * K₂ l j)|) :
    ∃ j ∈ J,
      ε * δ / (2 * (h : ℝ)) ≤
        max |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j|
            |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j| := by
  obtain ⟨j, hj, hrel_j⟩ := hrel
  refine ⟨j, hj, ?_⟩
  have hbound := kernel_witness_lower_bound hI hL (hK₁ j hj) (hK₂ j hj) (hM₁ j hj) (hM₂ j hj)
    hδ_nonneg hδ hrel_j (v := v j)
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) + (L.card : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL.card_pos
    linarith
  have hcard_le : (I.card : ℝ) + (L.card : ℝ) ≤ 2 * (h : ℝ) := by
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    have hL' : (L.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hL_card
    linarith
  by_cases hεδ : 0 ≤ ε * δ
  · exact (div_le_div_of_nonneg_left hεδ hcard_pos hcard_le).trans hbound
  · have h2h_nonneg : (0 : ℝ) ≤ 2 * (h : ℝ) := by linarith
    have hlhs : ε * δ / (2 * (h : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hεδ) h2h_nonneg
    exact hlhs.trans (le_trans (abs_nonneg _) (le_max_left _ _))

/-- Multi-node threshold form for general nonnegative kernels: if `2 * h * η < ε * δ`
(in fact `2 * h * η ≤ ε * δ`), some single-block signed sum has absolute value `≥ η`. -/
theorem kernel_exists_block_abs_ge {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ : α → ℝ} {mu φ : β → ℝ} {v : γ → ℝ}
    {K₁ : α → γ → ℝ} {K₂ : β → γ → ℝ} {δ ε η : ℝ}
    (hK₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ K₁ i j)
    (hK₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ K₂ l j)
    (hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i j))
    (hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l j))
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * (K₁ p.1 j * K₂ p.2 j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * (K₁ i j * K₂ l j)|)
    (hη : 2 * (h : ℝ) * η < ε * δ) :
    ∃ j ∈ J,
      η ≤ |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j| ∨
      η ≤ |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j| := by
  obtain ⟨j, hj, hw⟩ := kernel_exists_block_witness hI hL hI_card hL_card
    hK₁ hK₂ hM₁ hM₂ hδ_pos.le hδ hrel (v := v)
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    linarith
  have hη_lt : η < ε * δ / (2 * (h : ℝ)) := by
    rw [lt_div_iff₀ hh_pos]
    linarith
  have hmax : η ≤ max |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j|
      |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j| := hη_lt.le.trans hw
  exact ⟨j, hj, le_max_iff.mp hmax⟩

/-- Quantitative witness lower bound for exponential kernels `exp (q₁ i * y j)` and
`exp (q₂ l * y j)` with per-block weighted maxima `≥ 1`. -/
theorem exp_exists_block_witness {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ q₁ : α → ℝ} {mu φ q₂ : β → ℝ} {v y : γ → ℝ} {δ ε : ℝ}
    (hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * Real.exp (q₁ i * y j)))
    (hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * Real.exp (q₂ l * y j)))
    (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * Real.exp ((q₁ p.1 + q₂ p.2) * y j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * Real.exp ((q₁ i + q₂ l) * y j)|) :
    ∃ j ∈ J,
      ε * δ / (2 * (h : ℝ)) ≤
        max |∑ i ∈ I, lam i * (v j - θ i) * Real.exp (q₁ i * y j)|
            |∑ l ∈ L, mu l * (v j - φ l) * Real.exp (q₂ l * y j)| := by
  have hrel' : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| *
            (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) *
          (Real.exp (q₁ i * y j) * Real.exp (q₂ l * y j))| := by
    obtain ⟨j, hj, hrel_j⟩ := hrel
    refine ⟨j, hj, ?_⟩
    have hfun :
        (fun p : α × β => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| *
            (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) =
        (fun p : α × β => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| *
            Real.exp ((q₁ p.1 + q₂ p.2) * y j)) := by
      funext p
      rw [← Real.exp_add, ← add_mul]
    rw [hfun]
    have hsum :
        (∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) *
            (Real.exp (q₁ i * y j) * Real.exp (q₂ l * y j))) =
        ∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) *
            Real.exp ((q₁ i + q₂ l) * y j) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      rw [← Real.exp_add, ← add_mul]
    rw [hsum]
    exact hrel_j
  exact kernel_exists_block_witness hI hL hI_card hL_card
    (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ _ => (Real.exp_pos _).le)
    hM₁ hM₂ hδ_nonneg hδ hrel'

/-- Signed two-block elimination for exponential kernels with supnorm-one `lam, mu`,
cuts separated by `≥ δ > 0`, and nonnegative exponents `q₁ i * y j, q₂ l * y j ≥ 0`:
if the cross-mixture has a one-node relative lower bound `ε` and `2 * h * η < ε * δ`,
then some single-block signed sum has absolute value `≥ η`. -/
theorem exp_exists_block_abs_ge {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {lam θ q₁ : α → ℝ} {mu φ q₂ : β → ℝ} {v y : γ → ℝ} {δ ε η : ℝ}
    (hlam : I.sup' hI (fun i => |lam i|) = 1)
    (hmu : L.sup' hL (fun l => |mu l|) = 1)
    (hq₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ q₁ i * y j)
    (hq₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ q₂ l * y j)
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : ∃ j ∈ J,
      ε * (I ×ˢ L).sup' (hI.product hL)
          (fun p => |lam p.1 * mu p.2 * (φ p.2 - θ p.1)| * Real.exp ((q₁ p.1 + q₂ p.2) * y j)) ≤
        |∑ i ∈ I, ∑ l ∈ L, lam i * mu l * (φ l - θ i) * Real.exp ((q₁ i + q₂ l) * y j)|)
    (hη : 2 * (h : ℝ) * η < ε * δ) :
    ∃ j ∈ J,
      η ≤ |∑ i ∈ I, lam i * (v j - θ i) * Real.exp (q₁ i * y j)| ∨
      η ≤ |∑ l ∈ L, mu l * (v j - φ l) * Real.exp (q₂ l * y j)| := by
  have hM₁ : ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * Real.exp (q₁ i * y j)) :=
    fun j hj => one_le_sup_mul_of_sup_abs_eq_one hI hlam fun i hi => Real.one_le_exp (hq₁ j hj i hi)
  have hM₂ : ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * Real.exp (q₂ l * y j)) :=
    fun j hj => one_le_sup_mul_of_sup_abs_eq_one hL hmu fun l hl => Real.one_le_exp (hq₂ j hj l hl)
  obtain ⟨j, hj, hw⟩ := exp_exists_block_witness hI hL hI_card hL_card
    hM₁ hM₂ hδ_pos.le hδ hrel (v := v)
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    linarith
  have hη_lt : η < ε * δ / (2 * (h : ℝ)) := by
    rw [lt_div_iff₀ hh_pos]
    linarith
  exact ⟨j, hj, le_max_iff.mp (hη_lt.le.trans hw)⟩

private lemma sup_abs_div_eq_one {α : Type*}
    {I : Finset α} (hI : I.Nonempty) {c : α → ℝ}
    (ha : 0 < I.sup' hI (fun i => |c i|)) :
    I.sup' hI (fun i => |c i / I.sup' hI (fun i => |c i|)|) = 1 := by
  set a := I.sup' hI (fun i => |c i|)
  apply le_antisymm
  · refine sup'_le hI _ fun i hi => ?_
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact le_sup' (fun i => |c i|) hi
  · obtain ⟨i, hi, hi_eq⟩ := exists_mem_eq_sup' hI (fun i => |c i|)
    have h1 : |c i / a| = 1 := by
      rw [abs_div, abs_of_pos ha, ← hi_eq, div_self ha.ne']
    rw [← h1]
    exact le_sup' (fun i => |c i / a|) hi

/-- General two-block dichotomy assuming a relative cross-kernel lower bound `ε`:
if per-unit coefficient maxima are `≥ 1` and `2 * h * η ≤ ε * δ`, then at least one of
the two blocks satisfies the uniform `ℓ_∞` lower bound with factor `η`. -/
theorem kernel_two_block_dichotomy {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {θ : α → ℝ} {φ : β → ℝ} {v : γ → ℝ}
    {K₁ : α → γ → ℝ} {K₂ : β → γ → ℝ} {δ ε η : ℝ}
    (hK₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ K₁ i j)
    (hK₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ K₂ l j)
    (hM₁ : ∀ lam : α → ℝ, I.sup' hI (fun i => |lam i|) = 1 →
      ∀ j ∈ J, 1 ≤ I.sup' hI (fun i => |lam i| * K₁ i j))
    (hM₂ : ∀ mu : β → ℝ, L.sup' hL (fun l => |mu l|) = 1 →
      ∀ j ∈ J, 1 ≤ L.sup' hL (fun l => |mu l| * K₂ l j))
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : RelKernelLowerBound (I ×ˢ L) (hI.product hL) J
      (fun p j => K₁ p.1 j * K₂ p.2 j) ε)
    (hη : 2 * (h : ℝ) * η ≤ ε * δ) :
    (∀ lam : α → ℝ, ∃ j ∈ J,
        η * I.sup' hI (fun i => |lam i|) ≤ |∑ i ∈ I, lam i * (v j - θ i) * K₁ i j|) ∨
    (∀ mu : β → ℝ, ∃ j ∈ J,
        η * L.sup' hL (fun l => |mu l|) ≤ |∑ l ∈ L, mu l * (v j - φ l) * K₂ l j|) := by
  by_contra hboth
  push_neg at hboth
  obtain ⟨⟨lam, hlam⟩, ⟨mu, hmu⟩⟩ := hboth
  have ⟨i₀, hi₀⟩ := hI
  have ⟨l₀, hl₀⟩ := hL
  obtain ⟨j₀, hj₀, _⟩ := hrel (fun _ => (1 : ℝ))
    ⟨(i₀, l₀), mem_product.mpr ⟨hi₀, hl₀⟩, one_ne_zero⟩
  set a := I.sup' hI (fun i => |lam i|)
  set b := L.sup' hL (fun l => |mu l|)
  have ha_nonneg : 0 ≤ a := le_trans (abs_nonneg (lam i₀)) (le_sup' (fun i => |lam i|) hi₀)
  have hb_nonneg : 0 ≤ b := le_trans (abs_nonneg (mu l₀)) (le_sup' (fun l => |mu l|) hl₀)
  have hηa_pos : 0 < η * a := lt_of_le_of_lt (abs_nonneg _) (hlam j₀ hj₀)
  have hηb_pos : 0 < η * b := lt_of_le_of_lt (abs_nonneg _) (hmu j₀ hj₀)
  have ha_pos : 0 < a := by
    by_contra ha0
    have : a = 0 := le_antisymm (le_of_not_gt ha0) ha_nonneg
    rw [this, mul_zero] at hηa_pos
    exact lt_irrefl _ hηa_pos
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := le_antisymm (le_of_not_gt hb0) hb_nonneg
    rw [this, mul_zero] at hηb_pos
    exact lt_irrefl _ hηb_pos
  let lam' : α → ℝ := fun i => lam i / a
  let mu' : β → ℝ := fun l => mu l / b
  have hlam'_sup : I.sup' hI (fun i => |lam' i|) = 1 := sup_abs_div_eq_one hI ha_pos
  have hmu'_sup : L.sup' hL (fun l => |mu' l|) = 1 := sup_abs_div_eq_one hL hb_pos
  obtain ⟨i₁, hi₁, hi₁_eq⟩ := exists_mem_eq_sup' hI (fun i => |lam' i|)
  obtain ⟨l₁, hl₁, hl₁_eq⟩ := exists_mem_eq_sup' hL (fun l => |mu' l|)
  have hi₁_one : |lam' i₁| = 1 := hi₁_eq.symm.trans hlam'_sup
  have hl₁_one : |mu' l₁| = 1 := hl₁_eq.symm.trans hmu'_sup
  let c : α × β → ℝ := fun p => lam' p.1 * mu' p.2 * (φ p.2 - θ p.1)
  have hc_ne : c (i₁, l₁) ≠ 0 := by
    intro hc0
    have hpos : 0 < |c (i₁, l₁)| := by
      dsimp [c]
      rw [abs_mul, abs_mul, hi₁_one, hl₁_one, one_mul, one_mul]
      exact lt_of_lt_of_le hδ_pos (hδ i₁ hi₁ l₁ hl₁)
    rw [hc0, abs_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨j, hj, hrel_j⟩ := hrel c ⟨(i₁, l₁), mem_product.mpr ⟨hi₁, hl₁⟩, hc_ne⟩
  rw [sum_product] at hrel_j
  obtain ⟨j', hj', hw⟩ := kernel_exists_block_witness hI hL hI_card hL_card
    hK₁ hK₂ (hM₁ lam' hlam'_sup) (hM₂ mu' hmu'_sup) hδ_pos.le hδ ⟨j, hj, hrel_j⟩ (v := v)
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hI' : (I.card : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hI_card
    linarith
  have hη_le : η ≤ ε * δ / (2 * (h : ℝ)) := by
    rw [le_div_iff₀ hh_pos]
    linarith
  have hS₁' : |∑ i ∈ I, lam' i * (v j' - θ i) * K₁ i j'| < η := by
    have hsum :
        (∑ i ∈ I, lam' i * (v j' - θ i) * K₁ i j') =
          (∑ i ∈ I, lam i * (v j' - θ i) * K₁ i j') / a := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      dsimp [lam']
      ring
    rw [hsum, abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    exact hlam j' hj'
  have hS₂' : |∑ l ∈ L, mu' l * (v j' - φ l) * K₂ l j'| < η := by
    have hsum :
        (∑ l ∈ L, mu' l * (v j' - φ l) * K₂ l j') =
          (∑ l ∈ L, mu l * (v j' - φ l) * K₂ l j') / b := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      dsimp [mu']
      ring
    rw [hsum, abs_div, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
    exact hmu j' hj'
  exact not_lt_of_ge (hη_le.trans hw) (max_lt hS₁' hS₂')

/-- Section 2 signed two-block dichotomy assuming the relative univariate exponential
inequality `RelExpLowerBound` on the cross exponents `q₁ i + q₂ l`:
when cuts are separated by `≥ δ > 0`, exponents satisfy `q₁ i * y j, q₂ l * y j ≥ 0`,
and `2 * h * η ≤ ε * δ`, at least one block satisfies the uniform `ℓ_∞` lower bound
with constant `η`. -/
theorem exp_two_block_dichotomy {α β γ : Type*}
    {I : Finset α} {L : Finset β} {J : Finset γ}
    (hI : I.Nonempty) (hL : L.Nonempty)
    {h : ℕ} (hI_card : I.card ≤ h) (hL_card : L.card ≤ h)
    {θ q₁ : α → ℝ} {φ q₂ : β → ℝ} {v y : γ → ℝ} {δ ε η : ℝ}
    (hq₁ : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ q₁ i * y j)
    (hq₂ : ∀ j ∈ J, ∀ l ∈ L, 0 ≤ q₂ l * y j)
    (hδ_pos : 0 < δ)
    (hδ : ∀ i ∈ I, ∀ l ∈ L, δ ≤ |φ l - θ i|)
    (hrel : RelExpLowerBound (I ×ˢ L) (hI.product hL) J (fun p => q₁ p.1 + q₂ p.2) y ε)
    (hη : 2 * (h : ℝ) * η ≤ ε * δ) :
    (∀ lam : α → ℝ, ∃ j ∈ J,
        η * I.sup' hI (fun i => |lam i|) ≤
          |∑ i ∈ I, lam i * (v j - θ i) * Real.exp (q₁ i * y j)|) ∨
    (∀ mu : β → ℝ, ∃ j ∈ J,
        η * L.sup' hL (fun l => |mu l|) ≤
          |∑ l ∈ L, mu l * (v j - φ l) * Real.exp (q₂ l * y j)|) := by
  have hrelK : RelKernelLowerBound (I ×ˢ L) (hI.product hL) J
      (fun p j => Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j)) ε := by
    intro c hc
    obtain ⟨j, hj, hrel_j⟩ := hrel c hc
    refine ⟨j, hj, ?_⟩
    have hfun :
        (fun p : α × β => |c p| * (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) =
        (fun p : α × β => |c p| * Real.exp ((q₁ p.1 + q₂ p.2) * y j)) := by
      funext p
      rw [← Real.exp_add, ← add_mul]
    rw [hfun]
    have hsum :
        (∑ p ∈ I ×ˢ L, c p * (Real.exp (q₁ p.1 * y j) * Real.exp (q₂ p.2 * y j))) =
        ∑ p ∈ I ×ˢ L, c p * Real.exp ((q₁ p.1 + q₂ p.2) * y j) := by
      refine sum_congr rfl fun p _ => ?_
      rw [← Real.exp_add, ← add_mul]
    rw [hsum]
    exact hrel_j
  exact kernel_two_block_dichotomy hI hL hI_card hL_card
    (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ _ => (Real.exp_pos _).le)
    (fun _ hlam j hj => one_le_sup_mul_of_sup_abs_eq_one hI hlam fun i hi =>
      Real.one_le_exp (hq₁ j hj i hi))
    (fun _ hmu j hj => one_le_sup_mul_of_sup_abs_eq_one hL hmu fun l hl =>
      Real.one_le_exp (hq₂ j hj l hl))
    hδ_pos hδ hrelK hη

end ExpEliminate

end UnitExpEliminate

-- ===== PositiveCycle.lean =====
section UnitPositiveCycle
/-!
# Positive `TP₂` Matrices, Neighboring Potentials, and Relative Kernel Lower Bounds

Formalizes the final finite step of Section 1 of `sprint/scalar_depth.md`:

1. **Neighboring potentials for positive `TP₂` matrices**:
   For `P : Fin n → Fin n → ℝ` with strictly positive entries and all 2×2 minors nonnegative
   (`TP2 P`: `P i l * P j k ≤ P i k * P j l` for `i < j`, `k < l`), define positive weights
   `a = potential P` by `a 0 = 1` and `a (m + 1) = a m * (P m m / P m (m + 1))`.
   By induction in both directions from the diagonal using `TP2`,
   `P i j * a j ≤ P i i * a i` for all `i, j : Fin n` (`entry_mul_potential_le`).

2. **No nonzero nonnegative subinvariant vector**:
   Evaluating at a coordinate `i₀` maximizing `y i / a i` yields `0 < y i₀` and
   `∑ j, P i₀ j * y j ≤ n * P i₀ i₀ * y i₀` (`exists_coord_sum_le_diag`).
   Hence when every diagonal entry satisfies `P i i ≤ L`, no nonzero nonnegative vector `y`
   can obey `∀ i, y i ≤ ε * ∑ j, P i j * y j` when `n * ε * L < 1`
   (`not_le_mul_sum_of_tp2`), nor `∀ i, y i < ε * ∑ j, P i j * y j` when `n * ε * L ≤ 1`
   (`not_lt_mul_sum_of_tp2`).

3. **Relative kernel lower bound corollary**:
   For a nonnegative square matrix `F` with left inverse `G` (`G * F = I`) and
   `P = |G| * F` satisfying positivity, `TP2`, and diagonal bound `≤ L`,
   `ExpEliminate.RelKernelLowerBound` holds for the kernel `(i, j) ↦ F j i`
   (equivalently `E` with `F = Eᵀ`) whenever `n * ε * L ≤ 1`, and in particular at
   `ε = 1 / (n * L)` (`relKernelLowerBound_of_abs_inv_mul`,
   `relKernelLowerBound_of_transpose_abs_inv_mul`, `relKernelLowerBound_inv_card_mul`).
-/

namespace PositiveCycle

open Finset

/-- Total positivity of order 2 (`TP₂`): every 2×2 minor of `P` is nonnegative, i.e.,
`P i l * P j k ≤ P i k * P j l` whenever `i < j` and `k < l`. -/
def TP2 {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop :=
  ∀ ⦃i j k l : Fin n⦄, i < j → k < l → P i l * P j k ≤ P i k * P j l

/-- Recursive definition of the neighboring potential weights on `ℕ`, with `a 0 = 1` and
`a (m + 1) = a m * (P m m / P m (m + 1))` for `m + 1 < n`. -/
noncomputable def potentialAux {n : ℕ} (P : Fin n → Fin n → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      if h : m + 1 < n then
        potentialAux P m *
          (P ⟨m, Nat.lt_of_succ_lt h⟩ ⟨m, Nat.lt_of_succ_lt h⟩ /
            P ⟨m, Nat.lt_of_succ_lt h⟩ ⟨m + 1, h⟩)
      else 1

/-- Positive neighboring potential `a : Fin n → ℝ` satisfying `a 0 = 1` and
`a (m + 1) / a m = P m m / P m (m + 1)` for `m + 1 < n`. -/
noncomputable def potential {n : ℕ} (P : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  potentialAux P i.1

lemma potentialAux_pos {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) : ∀ m : ℕ, 0 < potentialAux P m
  | 0 => zero_lt_one
  | m + 1 => by
      dsimp [potentialAux]
      split_ifs with h
      · exact mul_pos (potentialAux_pos hpos m) (div_pos (hpos _ _) (hpos _ _))
      · exact zero_lt_one

/-- Every neighboring potential weight `potential P i` is strictly positive when `P` has
strictly positive entries. -/
theorem potential_pos {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (i : Fin n) : 0 < potential P i :=
  potentialAux_pos hpos i.1

/-- Adjacent potential identity: `P m (m + 1) * a (m + 1) = P m m * a m`. -/
theorem potential_step {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) {m : ℕ} (hm1 : m + 1 < n) :
    P ⟨m, Nat.lt_of_succ_lt hm1⟩ ⟨m + 1, hm1⟩ * potential P ⟨m + 1, hm1⟩ =
      P ⟨m, Nat.lt_of_succ_lt hm1⟩ ⟨m, Nat.lt_of_succ_lt hm1⟩ *
        potential P ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
  have hne : P ⟨m, Nat.lt_of_succ_lt hm1⟩ ⟨m + 1, hm1⟩ ≠ 0 := (hpos _ _).ne'
  simp only [potential, potentialAux, dif_pos hm1]
  field_simp [hne]

private lemma entry_mul_potential_step_right {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) {i : Fin n} {m : ℕ}
    (hm1 : m + 1 < n) (him : i.1 ≤ m) :
    P i ⟨m + 1, hm1⟩ * potential P ⟨m + 1, hm1⟩ ≤
      P i ⟨m, Nat.lt_of_succ_lt hm1⟩ * potential P ⟨m, Nat.lt_of_succ_lt hm1⟩ := by
  let im : Fin n := ⟨m, Nat.lt_of_succ_lt hm1⟩
  let im1 : Fin n := ⟨m + 1, hm1⟩
  have hstep := potential_step hpos hm1
  have ha_pos : 0 < potential P im := potential_pos hpos im
  have hminor : P i im1 * P im im ≤ P i im * P im im1 := by
    rcases eq_or_lt_of_le him with heq | hlt
    · have hi_eq : i = im := Fin.ext heq
      rw [hi_eq, mul_comm]
    · exact htp2 hlt (Nat.lt_succ_self m)
  refine le_of_mul_le_mul_right ?_ (hpos im im1)
  calc (P i im1 * potential P im1) * P im im1
      = P i im1 * (P im im1 * potential P im1) := by ring
    _ = P i im1 * (P im im * potential P im) := by rw [hstep]
    _ = (P i im1 * P im im) * potential P im := by ring
    _ ≤ (P i im * P im im1) * potential P im :=
        mul_le_mul_of_nonneg_right hminor ha_pos.le
    _ = (P i im * potential P im) * P im im1 := by ring

private lemma entry_mul_potential_step_left {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) {i : Fin n} {m : ℕ}
    (hm1 : m + 1 < n) (hmi : m < i.1) :
    P i ⟨m, Nat.lt_of_succ_lt hm1⟩ * potential P ⟨m, Nat.lt_of_succ_lt hm1⟩ ≤
      P i ⟨m + 1, hm1⟩ * potential P ⟨m + 1, hm1⟩ := by
  let im : Fin n := ⟨m, Nat.lt_of_succ_lt hm1⟩
  let im1 : Fin n := ⟨m + 1, hm1⟩
  have hstep := potential_step hpos hm1
  have ha_pos : 0 < potential P im := potential_pos hpos im
  have hminor : P im im1 * P i im ≤ P im im * P i im1 :=
    htp2 hmi (Nat.lt_succ_self m)
  refine le_of_mul_le_mul_right ?_ (hpos im im1)
  calc (P i im * potential P im) * P im im1
      = (P im im1 * P i im) * potential P im := by ring
    _ ≤ (P im im * P i im1) * potential P im :=
        mul_le_mul_of_nonneg_right hminor ha_pos.le
    _ = P i im1 * (P im im * potential P im) := by ring
    _ = P i im1 * (P im im1 * potential P im1) := by rw [← hstep]
    _ = (P i im1 * potential P im1) * P im im1 := by ring

private lemma entry_mul_potential_le_right {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) (i : Fin n) :
    ∀ {k : ℕ} (hk : k < n), i.1 ≤ k →
      P i ⟨k, hk⟩ * potential P ⟨k, hk⟩ ≤ P i i * potential P i := by
  intro k hk hik
  induction k, hik using Nat.le_induction with
  | base =>
      have : (⟨i.1, hk⟩ : Fin n) = i := Fin.ext rfl
      rw [this]
  | succ m him ih =>
      exact (entry_mul_potential_step_right hpos htp2 hk him).trans
        (ih (Nat.lt_of_succ_lt hk))

private lemma entry_mul_potential_le_left {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) (i : Fin n) :
    ∀ (d : ℕ) (j : Fin n), j.1 + d = i.1 →
      P i j * potential P j ≤ P i i * potential P i := by
  intro d
  induction d with
  | zero =>
      intro j hj
      have hj_eq : j = i := Fin.ext (by simpa using hj)
      rw [hj_eq]
  | succ d ih =>
      intro j hj
      have hji : j.1 < i.1 := by omega
      have hj1 : j.1 + 1 < n := by omega
      have hstep := entry_mul_potential_step_left hpos htp2 hj1 hji
      have hj_eq : (⟨j.1, Nat.lt_of_succ_lt hj1⟩ : Fin n) = j := Fin.ext rfl
      rw [hj_eq] at hstep
      have hnext : (⟨j.1 + 1, hj1⟩ : Fin n).1 + d = i.1 := by
        change j.1 + 1 + d = i.1
        omega
      exact hstep.trans (ih ⟨j.1 + 1, hj1⟩ hnext)

/-- Potential domination for positive `TP₂` matrices:
`P i j * a j ≤ P i i * a i` for all `i, j : Fin n`, where `a = potential P`. -/
theorem entry_mul_potential_le {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) (i j : Fin n) :
    P i j * potential P j ≤ P i i * potential P i := by
  rcases le_total i.1 j.1 with h | h
  · have := entry_mul_potential_le_right hpos htp2 i j.2 h
    simpa using this
  · exact entry_mul_potential_le_left hpos htp2 i (i.1 - j.1) j (Nat.add_sub_of_le h)

/-- Existential form of positive potential domination: there exist strictly positive weights
`a : Fin n → ℝ` satisfying `P i j * a j ≤ P i i * a i` for all `i, j`. -/
theorem exists_positive_weights_dom {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j) (htp2 : TP2 P) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ ∀ i j, P i j * a j ≤ P i i * a i :=
  ⟨potential P, potential_pos hpos, entry_mul_potential_le hpos htp2⟩

/-- At a coordinate `i₀` maximizing `y i / potential P i`, every nonzero nonnegative vector `y`
satisfies `0 < y i₀` and `∑ j, P i₀ j * y j ≤ n * P i₀ i₀ * y i₀`. -/
theorem exists_coord_sum_le_diag {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0) :
    ∃ i₀ : Fin n, 0 < y i₀ ∧ ∑ j : Fin n, P i₀ j * y j ≤ (n : ℝ) * P i₀ i₀ * y i₀ := by
  obtain ⟨i₁, hi₁⟩ := hy_ne
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₁, Finset.mem_univ i₁⟩
  let a : Fin n → ℝ := potential P
  have ha_pos : ∀ i, 0 < a i := potential_pos hpos
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun i => y i / a i)
  set M := Finset.univ.sup' hne (fun i => y i / a i)
  have hM_eq : y i₀ / a i₀ = M := hi₀_eq.symm
  have hy₁_pos : 0 < y i₁ := lt_of_le_of_ne (hy_nonneg i₁) (Ne.symm hi₁)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hy₁_pos (ha_pos i₁))
    (Finset.le_sup' (fun i => y i / a i) (Finset.mem_univ i₁))
  have hy₀_eq : y i₀ = M * a i₀ := by
    rw [← hM_eq, div_mul_cancel₀ _ (ha_pos i₀).ne']
  have hy₀_pos : 0 < y i₀ := by
    rw [hy₀_eq]
    exact mul_pos hM_pos (ha_pos i₀)
  refine ⟨i₀, hy₀_pos, ?_⟩
  have hterm : ∀ j : Fin n, P i₀ j * y j ≤ P i₀ i₀ * y i₀ := by
    intro j
    have hyj_le : y j ≤ M * a j := by
      have hdiv : y j / a j ≤ M :=
        Finset.le_sup' (fun i => y i / a i) (Finset.mem_univ j)
      exact (div_le_iff₀ (ha_pos j)).mp hdiv
    calc P i₀ j * y j
        ≤ P i₀ j * (M * a j) :=
          mul_le_mul_of_nonneg_left hyj_le (hpos i₀ j).le
      _ = M * (P i₀ j * a j) := by ring
      _ ≤ M * (P i₀ i₀ * a i₀) :=
          mul_le_mul_of_nonneg_left (entry_mul_potential_le hpos htp2 i₀ j) hM_pos.le
      _ = P i₀ i₀ * (M * a i₀) := by ring
      _ = P i₀ i₀ * y i₀ := by rw [hy₀_eq]
  calc ∑ j : Fin n, P i₀ j * y j
      ≤ ∑ _j : Fin n, P i₀ i₀ * y i₀ := Finset.sum_le_sum fun j _ => hterm j
    _ = (n : ℝ) * (P i₀ i₀ * y i₀) := by simp [nsmul_eq_mul]
    _ = (n : ℝ) * P i₀ i₀ * y i₀ := by ring

/-- Uniform diagonal-bound version of `exists_coord_sum_le_diag`: if `P i i ≤ L` for all `i`,
then some coordinate `i₀` satisfies `0 < y i₀` and `∑ j, P i₀ j * y j ≤ n * L * y i₀`. -/
theorem exists_coord_sum_le {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {L : ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hdiag : ∀ i, P i i ≤ L)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0) :
    ∃ i₀ : Fin n, 0 < y i₀ ∧ ∑ j : Fin n, P i₀ j * y j ≤ (n : ℝ) * L * y i₀ := by
  obtain ⟨i₀, hy₀_pos, hsum⟩ := exists_coord_sum_le_diag hpos htp2 hy_nonneg hy_ne
  refine ⟨i₀, hy₀_pos, hsum.trans ?_⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (n : ℝ) * P i₀ i₀ ≤ (n : ℝ) * L :=
    mul_le_mul_of_nonneg_left (hdiag i₀) hn_nonneg
  exact mul_le_mul_of_nonneg_right h1 hy₀_pos.le

/-- Main finite-step obstruction (`sprint/scalar_depth.md` Section 1):
given a matrix `P` on `Fin n` with positive entries, nonnegative 2×2 minors (`TP2`),
and diagonal entries `≤ L`, no nonzero nonnegative vector `y` satisfies
`y i ≤ ε * ∑ j, P i j * y j` for all `i` when `n * ε * L < 1`. -/
theorem not_le_mul_sum_of_tp2 {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {ε L : ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hdiag : ∀ i, P i i ≤ L)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0)
    (hεL : (n : ℝ) * ε * L < 1)
    (hle : ∀ i, y i ≤ ε * ∑ j : Fin n, P i j * y j) : False := by
  obtain ⟨i₀, hy₀_pos, hsum⟩ := exists_coord_sum_le hpos htp2 hdiag hy_nonneg hy_ne
  have hle₀ := hle i₀
  by_cases hε : 0 ≤ ε
  · have hbound : y i₀ ≤ ((n : ℝ) * ε * L) * y i₀ := by
      calc y i₀
          ≤ ε * ∑ j : Fin n, P i₀ j * y j := hle₀
        _ ≤ ε * ((n : ℝ) * L * y i₀) := mul_le_mul_of_nonneg_left hsum hε
        _ = ((n : ℝ) * ε * L) * y i₀ := by ring
    have hlt : ((n : ℝ) * ε * L) * y i₀ < 1 * y i₀ :=
      mul_lt_mul_of_pos_right hεL hy₀_pos
    linarith
  · have hS_nonneg : 0 ≤ ∑ j : Fin n, P i₀ j * y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hpos i₀ j).le (hy_nonneg j)
    have hmul_nonpos : ε * ∑ j : Fin n, P i₀ j * y j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) hS_nonneg
    linarith

/-- Sharp strict-inequality companion to `not_le_mul_sum_of_tp2`:
no nonzero nonnegative vector `y` satisfies `y i < ε * ∑ j, P i j * y j` for all `i`
when `n * ε * L ≤ 1`. -/
theorem not_lt_mul_sum_of_tp2 {n : ℕ} {P : Fin n → Fin n → ℝ} {y : Fin n → ℝ} {ε L : ℝ}
    (hpos : ∀ i j, 0 < P i j)
    (htp2 : TP2 P)
    (hdiag : ∀ i, P i i ≤ L)
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hy_ne : ∃ i, y i ≠ 0)
    (hεL : (n : ℝ) * ε * L ≤ 1)
    (hlt : ∀ i, y i < ε * ∑ j : Fin n, P i j * y j) : False := by
  obtain ⟨i₀, hy₀_pos, hsum⟩ := exists_coord_sum_le hpos htp2 hdiag hy_nonneg hy_ne
  have hlt₀ := hlt i₀
  by_cases hε : 0 ≤ ε
  · have hbound : y i₀ < ((n : ℝ) * ε * L) * y i₀ := by
      calc y i₀
          < ε * ∑ j : Fin n, P i₀ j * y j := hlt₀
        _ ≤ ε * ((n : ℝ) * L * y i₀) := mul_le_mul_of_nonneg_left hsum hε
        _ = ((n : ℝ) * ε * L) * y i₀ := by ring
    have hle : ((n : ℝ) * ε * L) * y i₀ ≤ 1 * y i₀ :=
      mul_le_mul_of_nonneg_right hεL hy₀_pos.le
    linarith
  · have hS_nonneg : 0 ≤ ∑ j : Fin n, P i₀ j * y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hpos i₀ j).le (hy_nonneg j)
    have hmul_nonpos : ε * ∑ j : Fin n, P i₀ j * y j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) hS_nonneg
    linarith

private lemma left_inv_apply {n : ℕ} {F G : Fin n → Fin n → ℝ}
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (c : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k) = c i := by
  calc ∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k)
      = ∑ j : Fin n, ∑ k : Fin n, G i j * F j k * c k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ j : Fin n, G i j * F j k * c k := Finset.sum_comm
    _ = ∑ k : Fin n, (∑ j : Fin n, G i j * F j k) * c k := by
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * c k := by
          refine Finset.sum_congr rfl fun k _ => by rw [hGF i k]
    _ = c i := by simp

private lemma abs_mul_sum_eq_mul_P_sum {n : ℕ} {F G P : Fin n → Fin n → ℝ}
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (c : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|) =
      ε * ∑ k : Fin n, P i k * |c k| := by
  calc ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|)
      = ∑ j : Fin n, ∑ k : Fin n, ε * ((|G i j| * F j k) * |c k|) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ j : Fin n, ε * ((|G i j| * F j k) * |c k|) := Finset.sum_comm
    _ = ε * ∑ k : Fin n, ∑ j : Fin n, (|G i j| * F j k) * |c k| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ = ε * ∑ k : Fin n, (∑ j : Fin n, |G i j| * F j k) * |c k| := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ε * ∑ k : Fin n, P i k * |c k| := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => by rw [hP_eq i k]

/-- Transfer from `|F c| ≤ ε * F |c|` to `|c| ≤ ε * P |c|` when `G * F = I` and `P = |G| * F`. -/
theorem abs_le_mul_sum_of_abs_apply_le {n : ℕ} {F G P : Fin n → Fin n → ℝ}
    {c : Fin n → ℝ} {ε : ℝ}
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hFc : ∀ j, |∑ k : Fin n, F j k * c k| ≤ ε * ∑ k : Fin n, F j k * |c k|) :
    ∀ i, |c i| ≤ ε * ∑ k : Fin n, P i k * |c k| := by
  intro i
  calc |c i|
      = |∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k)| := by
          rw [left_inv_apply hGF c i]
    _ ≤ ∑ j : Fin n, |G i j * (∑ k : Fin n, F j k * c k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |G i j| * |∑ k : Fin n, F j k * c k| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hFc j) (abs_nonneg _)
    _ = ε * ∑ k : Fin n, P i k * |c k| := abs_mul_sum_eq_mul_P_sum hP_eq c ε i

/-- Strict transfer from `|F c| < ε * F |c|` to `|c| < ε * P |c|` when `G * F = I` and
`P = |G| * F` (each row of `G` is nonzero since `(G * F)_{ii} = 1`). -/
theorem abs_lt_mul_sum_of_abs_apply_lt {n : ℕ} {F G P : Fin n → Fin n → ℝ}
    {c : Fin n → ℝ} {ε : ℝ}
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hFc : ∀ j, |∑ k : Fin n, F j k * c k| < ε * ∑ k : Fin n, F j k * |c k|) :
    ∀ i, |c i| < ε * ∑ k : Fin n, P i k * |c k| := by
  intro i
  have hrow_ne : ∃ j : Fin n, G i j ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hdiag := hGF i i
    simp [hall] at hdiag
  obtain ⟨j₀, hj₀⟩ := hrow_ne
  calc |c i|
      = |∑ j : Fin n, G i j * (∑ k : Fin n, F j k * c k)| := by
          rw [left_inv_apply hGF c i]
    _ ≤ ∑ j : Fin n, |G i j * (∑ k : Fin n, F j k * c k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |G i j| * |∑ k : Fin n, F j k * c k| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ < ∑ j : Fin n, |G i j| * (ε * ∑ k : Fin n, F j k * |c k|) := by
          refine Finset.sum_lt_sum
            (fun j _ => mul_le_mul_of_nonneg_left (hFc j).le (abs_nonneg _))
            ⟨j₀, Finset.mem_univ j₀,
              mul_lt_mul_of_pos_left (hFc j₀) (abs_pos.mpr hj₀)⟩
    _ = ε * ∑ k : Fin n, P i k * |c k| := abs_mul_sum_eq_mul_P_sum hP_eq c ε i

/-- Corollary producing `ExpEliminate.RelKernelLowerBound` for a nonnegative square matrix `F`
with left inverse `G` (`G * F = I`) and `P = |G| * F` having positive entries, `TP2`, and
diagonal entries `≤ L`, whenever `n * ε * L ≤ 1`. -/
theorem relKernelLowerBound_of_abs_inv_mul {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {F G P : Fin n → Fin n → ℝ} {ε L : ℝ}
    (hF_nonneg : ∀ j i, 0 ≤ F j i)
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hP_pos : ∀ i j, 0 < P i j)
    (hP_tp2 : TP2 P)
    (hP_diag : ∀ i, P i i ≤ L)
    (hεL : (n : ℝ) * ε * L ≤ 1) :
    ExpEliminate.RelKernelLowerBound Finset.univ hne Finset.univ (fun i j => F j i) ε := by
  intro c ⟨i₁, _, hi₁⟩
  by_contra hfail
  push_neg at hfail
  have hfail' : ∀ j : Fin n,
      |∑ i : Fin n, c i * F j i| < ε * Finset.univ.sup' hne (fun i => |c i| * F j i) :=
    fun j => hfail j (Finset.mem_univ j)
  have ⟨j₀, _⟩ := hne
  have hsup_nonneg : ∀ j : Fin n, 0 ≤ Finset.univ.sup' hne (fun i => |c i| * F j i) := by
    intro j
    exact le_trans (mul_nonneg (abs_nonneg (c j₀)) (hF_nonneg j j₀))
      (Finset.le_sup' (fun i => |c i| * F j i) (Finset.mem_univ j₀))
  have hε_nonneg : 0 ≤ ε := by
    by_contra hε
    have hmul : ε * Finset.univ.sup' hne (fun i => |c i| * F j₀ i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) (hsup_nonneg j₀)
    have h0 := hfail' j₀
    have habs := abs_nonneg (∑ i : Fin n, c i * F j₀ i)
    linarith
  have hFc_lt : ∀ j : Fin n,
      |∑ k : Fin n, F j k * c k| < ε * ∑ k : Fin n, F j k * |c k| := by
    intro j
    have hsum_eq : (∑ k : Fin n, F j k * c k) = ∑ i : Fin n, c i * F j i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hsup_le : Finset.univ.sup' hne (fun i => |c i| * F j i) ≤
        ∑ k : Fin n, F j k * |c k| := by
      refine Finset.sup'_le hne _ fun i _ => ?_
      rw [mul_comm |c i| (F j i)]
      exact Finset.single_le_sum
        (fun k _ => mul_nonneg (hF_nonneg j k) (abs_nonneg (c k))) (Finset.mem_univ i)
    rw [hsum_eq]
    exact lt_of_lt_of_le (hfail' j) (mul_le_mul_of_nonneg_left hsup_le hε_nonneg)
  have hlt_P := abs_lt_mul_sum_of_abs_apply_lt hGF hP_eq hFc_lt
  exact not_lt_mul_sum_of_tp2 hP_pos hP_tp2 hP_diag (fun i => abs_nonneg (c i))
    ⟨i₁, abs_ne_zero.mpr hi₁⟩ hεL hlt_P

/-- Kernel-oriented form of `relKernelLowerBound_of_abs_inv_mul` for `E : Fin n → Fin n → ℝ`
directly (corresponding to `F = Eᵀ` in `sprint/scalar_depth.md` Section 1):
given `G` with `G * Eᵀ = I` and `P = |G| * Eᵀ` positive, `TP2`, with diagonal `≤ L`,
`ExpEliminate.RelKernelLowerBound` holds for `E` whenever `n * ε * L ≤ 1`. -/
theorem relKernelLowerBound_of_transpose_abs_inv_mul {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {E G P : Fin n → Fin n → ℝ} {ε L : ℝ}
    (hE_nonneg : ∀ i j, 0 ≤ E i j)
    (hGE : ∀ i k, ∑ j : Fin n, G i j * E k j = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * E k j)
    (hP_pos : ∀ i j, 0 < P i j)
    (hP_tp2 : TP2 P)
    (hP_diag : ∀ i, P i i ≤ L)
    (hεL : (n : ℝ) * ε * L ≤ 1) :
    ExpEliminate.RelKernelLowerBound Finset.univ hne Finset.univ E ε :=
  relKernelLowerBound_of_abs_inv_mul hne (F := fun j i => E i j)
    (fun j i => hE_nonneg i j) hGE hP_eq hP_pos hP_tp2 hP_diag hεL

/-- Explicit-constant specialization of `relKernelLowerBound_of_abs_inv_mul` at `ε = 1 / (n * L)`. -/
theorem relKernelLowerBound_inv_card_mul {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    {F G P : Fin n → Fin n → ℝ} {L : ℝ}
    (hF_nonneg : ∀ j i, 0 ≤ F j i)
    (hGF : ∀ i k, ∑ j : Fin n, G i j * F j k = if i = k then 1 else 0)
    (hP_eq : ∀ i k, P i k = ∑ j : Fin n, |G i j| * F j k)
    (hP_pos : ∀ i j, 0 < P i j)
    (hP_tp2 : TP2 P)
    (hP_diag : ∀ i, P i i ≤ L) :
    ExpEliminate.RelKernelLowerBound Finset.univ hne Finset.univ (fun i j => F j i)
      (1 / ((n : ℝ) * L)) := by
  have ⟨i₀, _⟩ := hne
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i₀)
  have hL_pos : 0 < L := lt_of_lt_of_le (hP_pos i₀ i₀) (hP_diag i₀)
  have hεL : (n : ℝ) * (1 / ((n : ℝ) * L)) * L ≤ 1 := by
    have hmul : (n : ℝ) * (1 / ((n : ℝ) * L)) * L = 1 := by
      field_simp [hn_pos.ne', hL_pos.ne']
    linarith
  exact relKernelLowerBound_of_abs_inv_mul hne hF_nonneg hGF hP_eq hP_pos hP_tp2 hP_diag hεL

end PositiveCycle

end UnitPositiveCycle

-- ===== RankCover.lean =====
/-!
# Determinant vanishing for low-rank-approximated matrices with small row denominators

This standalone module formalizes the finite determinant step from `sprint/vector_depth.md` §1:
an `n × n` real matrix `A + E`, where `A` has rank at most `r` with entries bounded by `B ≥ 1`
and `E` has entries bounded by `ε ≤ 1`, satisfies
`|(A + E).det| ≤ 2 ^ n * n! * B ^ (min r n) * ε ^ (n - r)` (and hence with `B ^ n` or `B ^ r`).
When clearing row denominators turns `A + E` into an integer matrix `Z` and the product of
denominator magnitudes with this bound is strictly less than `1`, the determinant vanishes and
`A + E` admits a nonzero integer right-kernel vector.
-/

noncomputable section UnitRankCover

namespace RankCover

open Matrix Finset

/-- Row-wise selection matrix taking row `i` from `A` when `i ∈ S` and from `E` otherwise. -/
def rowSelect {n : ℕ} {R : Type*} (S : Finset (Fin n)) (A E : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i ∈ S then A i j else E i j

/-- Expansion of `det (A + E)` by choosing each row from either `A` or `E`. -/
theorem det_add_eq_sum_rowSelect {n : ℕ} {R : Type*} [CommRing R]
    (A E : Matrix (Fin n) (Fin n) R) :
    (A + E).det = ∑ S : Finset (Fin n), (rowSelect S A E).det := by
  classical
  rw [← Matrix.det_transpose (A + E)]
  simp_rw [← Matrix.det_transpose (rowSelect _ A E)]
  simp only [Matrix.det_apply, Matrix.transpose_apply, Matrix.add_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (A i (σ i) + E i (σ i))) =
        ∑ S : Finset (Fin n), ∏ i : Fin n, rowSelect S A E i (σ i) := by
    intro σ
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext S
      simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_mul_prod_compl S (fun i => rowSelect S A E i (σ i))]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [rowSelect, hi]
    · have hcompl : (Finset.univ : Finset (Fin n)) \ S = Sᶜ := by
        ext i
        simp
      rw [hcompl]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ S := Finset.mem_compl.mp hi
      simp [rowSelect, hni]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Any row-selection matrix taking strictly more than `A.rank` rows from `A` has zero determinant. -/
theorem det_rowSelect_eq_zero_of_rank_lt {n : ℕ} {K : Type*} [Field K]
    (A E : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) (hS : A.rank < S.card) :
    (rowSelect S A E).det = 0 := by
  classical
  by_contra hdet
  set M := rowSelect S A E
  have hunit : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  let extMap : (S → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun c j => if h : j ∈ S then c ⟨j, h⟩ else 0
      map_add' := fun c₁ c₂ => by
        ext j
        by_cases h : j ∈ S <;> simp [h]
      map_smul' := fun a c => by
        ext j
        by_cases h : j ∈ S <;> simp [h] }
  have hext_inj : Function.Injective extMap := by
    intro c₁ c₂ hc
    ext ⟨j, hj⟩
    have hval := congr_fun hc j
    simpa [extMap, hj] using hval
  have hM_inj : Function.Injective Mᵀ.mulVecLin := by
    intro v₁ v₂ hv
    have hv' : Mᵀ *ᵥ v₁ = Mᵀ *ᵥ v₂ := hv
    have hinv := congr_arg (Mᵀ⁻¹ *ᵥ ·) hv'
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hinv
  let g : (S → K) →ₗ[K] (Fin n → K) := Mᵀ.mulVecLin.comp extMap
  have hg_inj : Function.Injective g := hM_inj.comp hext_inj
  have hrange_le : LinearMap.range g ≤ LinearMap.range Aᵀ.mulVecLin := by
    rintro y ⟨c, rfl⟩
    refine ⟨extMap c, ?_⟩
    ext k
    simp only [g, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [M, rowSelect, hj]
    · simp [extMap, hj]
  have hle : S.card ≤ A.rank := by
    have h1 : Module.finrank K (LinearMap.range g) = S.card := by
      rw [LinearMap.finrank_range_of_inj hg_inj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe]
    have h2 : Module.finrank K (LinearMap.range g) ≤
        Module.finrank K (LinearMap.range Aᵀ.mulVecLin) :=
      Submodule.finrank_mono hrange_le
    have h3 : Module.finrank K (LinearMap.range Aᵀ.mulVecLin) = A.rank := by
      rw [← Matrix.rank, Matrix.rank_transpose]
    omega
  omega

/-- Entrywise bound on the determinant of a single row-selection matrix. -/
theorem abs_det_rowSelect_le {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    {B ε : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(rowSelect S A E).det| ≤ (Nat.factorial n : ℝ) * B ^ S.card * ε ^ (n - S.card) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ i : Fin n, (rowSelect S A E)ᵀ (σ i) i| ≤
        B ^ S.card * ε ^ (n - S.card) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    simp only [Matrix.transpose_apply]
    rw [← Finset.prod_mul_prod_compl S (fun i => |rowSelect S A E i (σ i)|)]
    have h1 : (∏ i ∈ S, |rowSelect S A E i (σ i)|) ≤ B ^ S.card := by
      calc
        (∏ i ∈ S, |rowSelect S A E i (σ i)|)
            ≤ ∏ _i ∈ S, B := by
              refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i hi => ?_
              simp [rowSelect, hi, hA]
        _ = B ^ S.card := by simp
    have h2 : (∏ i ∈ Sᶜ, |rowSelect S A E i (σ i)|) ≤ ε ^ (n - S.card) := by
      have hcard : Sᶜ.card = n - S.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      calc
        (∏ i ∈ Sᶜ, |rowSelect S A E i (σ i)|)
            ≤ ∏ _i ∈ Sᶜ, ε := by
              refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i hi => ?_
              have hni : i ∉ S := Finset.mem_compl.mp hi
              simp [rowSelect, hni, hE]
        _ = ε ^ Sᶜ.card := by simp
        _ = ε ^ (n - S.card) := by rw [hcard]
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hB _)
  calc
    (∑ σ : Equiv.Perm (Fin n),
        |Equiv.Perm.sign σ • ∏ i : Fin n, (rowSelect S A E)ᵀ (σ i) i|)
        ≤ ∑ _σ : Equiv.Perm (Fin n), (B ^ S.card * ε ^ (n - S.card)) :=
          Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (B ^ S.card * ε ^ (n - S.card)) := by
          simp
    _ = (Nat.factorial n : ℝ) * B ^ S.card * ε ^ (n - S.card) := by
          rw [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Quantitative determinant bound for `A + E` with `rank A ≤ r`, using `B ^ (min r n)`. -/
theorem abs_det_add_le_min {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(A + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ (min r n) * ε ^ (n - r) := by
  classical
  cases n with
  | zero =>
    simp
  | succ m =>
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    rw [det_add_eq_sum_rowSelect]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ S : Finset (Fin (m + 1)),
        |(rowSelect S A E).det| ≤
          (Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) * ε ^ ((m + 1) - r) := by
      intro S
      by_cases hcard : S.card ≤ r
      · refine (abs_det_rowSelect_le A E S hB0 hA hE).trans ?_
        have hSn : S.card ≤ m + 1 := by
          simpa using S.card_le_univ
        have hBpow : B ^ S.card ≤ B ^ (min r (m + 1)) :=
          pow_le_pow_right₀ hB (le_min hcard hSn)
        have hεpow : ε ^ ((m + 1) - S.card) ≤ ε ^ ((m + 1) - r) :=
          pow_le_pow_of_le_one hε0 hε (Nat.sub_le_sub_left hcard (m + 1))
        have hmul1 :
            (Nat.factorial (m + 1) : ℝ) * B ^ S.card ≤
              (Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) :=
          mul_le_mul_of_nonneg_left hBpow (Nat.cast_nonneg _)
        exact mul_le_mul hmul1 hεpow (pow_nonneg hε0 _)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _))
      · have hlt : A.rank < S.card := lt_of_le_of_lt hr (Nat.lt_of_not_ge hcard)
        rw [det_rowSelect_eq_zero_of_rank_lt A E S hlt, abs_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 _)) (pow_nonneg hε0 _)
    calc
      (∑ S : Finset (Fin (m + 1)), |(rowSelect S A E).det|)
          ≤ ∑ _S : Finset (Fin (m + 1)),
              ((Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) * ε ^ ((m + 1) - r)) :=
            Finset.sum_le_sum fun S _ => hterm S
      _ = (Fintype.card (Finset (Fin (m + 1))) : ℝ) *
            ((Nat.factorial (m + 1) : ℝ) * B ^ (min r (m + 1)) * ε ^ ((m + 1) - r)) := by
            simp
      _ = (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) *
            B ^ (min r (m + 1)) * ε ^ ((m + 1) - r) := by
            rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
            ring

/-- Quantitative determinant bound `|(A + E).det| ≤ 2 ^ n * n! * B ^ n * ε ^ (n - r)`. -/
theorem abs_det_add_le {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(A + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r) := by
  cases n with
  | zero =>
    simp
  | succ m =>
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    refine (abs_det_add_le_min A E hr hB hε hA hE).trans ?_
    have hBpow : B ^ (min r (m + 1)) ≤ B ^ (m + 1) :=
      pow_le_pow_right₀ hB (min_le_right r (m + 1))
    have hcoeff : 0 ≤ (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) :=
      mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBpow hcoeff) (pow_nonneg hε0 _)

/-- Quantitative determinant bound using `B ^ r` in place of `B ^ n`. -/
theorem abs_det_add_le_rank_pow {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(A + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ r * ε ^ (n - r) := by
  cases n with
  | zero =>
    have h1 : (1 : ℝ) ≤ B ^ r := one_le_pow₀ hB
    simpa using h1
  | succ m =>
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    refine (abs_det_add_le_min A E hr hB hε hA hE).trans ?_
    have hBpow : B ^ (min r (m + 1)) ≤ B ^ r :=
      pow_le_pow_right₀ hB (min_le_left r (m + 1))
    have hcoeff : 0 ≤ (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) :=
      mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBpow hcoeff) (pow_nonneg hε0 _)

/-- Specialization of `abs_det_add_le` to an explicitly factored rank-`≤ r` matrix `U * V`. -/
theorem abs_det_add_le_of_mul {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) {B ε : ℝ}
    (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hUV : ∀ i j, |(U * V) i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε) :
    |(U * V + E).det| ≤ (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r) :=
  abs_det_add_le (U * V) E ((Matrix.rank_mul_le_left U V).trans U.rank_le_width) hB hε hUV hE

/-- Clearing row denominators relates `det M` to the integer determinant `det Z`. -/
theorem prod_mul_det_eq_int_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hZ : ∀ i j, d i * M i j = (Z i j : ℝ)) :
    (∏ i, d i) * M.det = (Z.det : ℝ) := by
  have hmat : Matrix.diagonal d * M = (Int.castRingHom ℝ).mapMatrix Z := by
    ext i j
    simp [Matrix.diagonal_mul, hZ]
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det] at hdet
  simpa using hdet

/-- Any nonzero real determinant whose rows clear to an integer matrix satisfies the lower bound
`1 ≤ (∏ i, |d i|) * |M.det|`. -/
theorem one_le_prod_abs_mul_abs_det_of_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * M i j = (Z i j : ℝ)) (hne : M.det ≠ 0) :
    1 ≤ (∏ i, |d i|) * |M.det| := by
  have hEq := prod_mul_det_eq_int_det M d Z hZ
  have hprod_ne : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hZne : Z.det ≠ 0 := by
    intro h0
    have hmul0 : (∏ i, d i) * M.det = 0 := by
      rw [hEq, h0, Int.cast_zero]
    exact (mul_ne_zero hprod_ne hne) hmul0
  have habs_int : (1 : ℤ) ≤ |Z.det| := Int.one_le_abs hZne
  have habs_real : (1 : ℝ) ≤ |(Z.det : ℝ)| := by
    exact_mod_cast habs_int
  rw [← hEq, abs_mul, Finset.abs_prod] at habs_real
  exact habs_real

/-- If clearing row denominators produces an integer matrix and `(∏ i, |d i|) * |M.det| < 1`,
then `M.det = 0`. -/
theorem det_eq_zero_of_row_int_clear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * M i j = (Z i j : ℝ))
    (hsmall : (∏ i, |d i|) * |M.det| < 1) :
    M.det = 0 := by
  by_contra hne
  exact not_le_of_gt hsmall (one_le_prod_abs_mul_abs_det_of_ne_zero M d Z hd hZ hne)

/-- Main determinant vanishing criterion: if `A` has rank `≤ r`, `|A i j| ≤ B` (`1 ≤ B`),
`|E i j| ≤ ε` (`ε ≤ 1`), clearing row denominators `d i ≠ 0` turns `A + E` into an integer matrix
`Z`, and `(∏ i, |d i|) * (2 ^ n * n! * B ^ n * ε ^ (n - r)) < 1`, then `(A + E).det = 0`. -/
theorem det_add_eq_zero_of_rank_le {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ)
    {B ε : ℝ} (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * (A + E) i j = (Z i j : ℝ))
    (hsmall : (∏ i, |d i|) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r)) < 1) :
    (A + E).det = 0 := by
  have hdet_le := abs_det_add_le A E hr hB hε hA hE
  have hprod_nonneg : 0 ≤ ∏ i, |d i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hlt : (∏ i, |d i|) * |(A + E).det| < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdet_le hprod_nonneg) hsmall
  exact det_eq_zero_of_row_int_clear (A + E) d Z hd hZ hlt

/-- Uniform row-denominator variant of `det_add_eq_zero_of_rank_le`. -/
theorem det_add_eq_zero_of_rank_le_uniform {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ)
    {B ε D : ℝ} (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε)
    (hd : ∀ i, d i ≠ 0) (hdD : ∀ i, |d i| ≤ D)
    (hZ : ∀ i j, d i * (A + E) i j = (Z i j : ℝ))
    (hsmall : D ^ n * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r)) < 1) :
    (A + E).det = 0 := by
  cases n with
  | zero =>
    simp at hsmall
  | succ m =>
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg (E 0 0)) (hE 0 0)
    have hB0 : 0 ≤ B := le_trans zero_le_one hB
    have hprod_le : (∏ i : Fin (m + 1), |d i|) ≤ D ^ (m + 1) := by
      calc
        (∏ i : Fin (m + 1), |d i|) ≤ ∏ _i : Fin (m + 1), D :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hdD i
        _ = D ^ (m + 1) := by simp
    have hbound_nonneg :
        0 ≤ (2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * ε ^ ((m + 1) - r) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
          (pow_nonneg hB0 _))
        (pow_nonneg hε0 _)
    have hsmall' :
        (∏ i : Fin (m + 1), |d i|) *
          ((2 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) * B ^ (m + 1) * ε ^ ((m + 1) - r)) <
          1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hprod_le hbound_nonneg) hsmall
    exact det_add_eq_zero_of_rank_le A E d Z hr hB hε hA hE hd hZ hsmall'

/-- Under the hypotheses of `det_add_eq_zero_of_rank_le`, the cleared integer matrix `Z` and `A + E`
share a nonzero integer right-kernel vector. -/
theorem exists_int_mulVec_eq_zero_of_rank_le {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℝ)
    {B ε : ℝ} (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (hr : A.rank ≤ r) (hB : 1 ≤ B) (hε : ε ≤ 1)
    (hA : ∀ i j, |A i j| ≤ B) (hE : ∀ i j, |E i j| ≤ ε)
    (hd : ∀ i, d i ≠ 0) (hZ : ∀ i j, d i * (A + E) i j = (Z i j : ℝ))
    (hsmall : (∏ i, |d i|) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * B ^ n * ε ^ (n - r)) < 1) :
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ Z *ᵥ c = 0 ∧ (A + E) *ᵥ (fun j => (c j : ℝ)) = 0 := by
  have hdet0 : (A + E).det = 0 :=
    det_add_eq_zero_of_rank_le A E d Z hr hB hε hA hE hd hZ hsmall
  have hZdet : Z.det = 0 := by
    have hEq := prod_mul_det_eq_int_det (A + E) d Z hZ
    rw [hdet0, mul_zero] at hEq
    exact_mod_cast hEq.symm
  obtain ⟨c, hc0, hZc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hZdet
  refine ⟨c, hc0, hZc, ?_⟩
  ext i
  have hi : d i * ((A + E) *ᵥ (fun j => (c j : ℝ))) i = 0 := by
    calc
      d i * ((A + E) *ᵥ (fun j => (c j : ℝ))) i
          = ∑ j : Fin n, d i * ((A + E) i j * (c j : ℝ)) := by
              simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ j : Fin n, (Z i j : ℝ) * (c j : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, hZ i j]
      _ = ((Z *ᵥ c) i : ℝ) := by
            simp [Matrix.mulVec, dotProduct]
      _ = 0 := by
            rw [hZc]
            simp
  exact (mul_eq_zero.mp hi).resolve_left (hd i)

end RankCover

end UnitRankCover

-- ===== CountForcing.lean =====
section UnitCountForcing
/-!
# Finite Count-Forcing Step for `vector_depth.md` (5)

Formalizes the finite counting and inversion step underlying equation (5) of
`sprint/vector_depth.md`:

1. **Selected counts in `{1, 2}` and sum-determined filler**:
   `m` independent selected counts are modeled as `s : Fin m → Bool` via
   `countNat : Bool → ℕ` (`false ↦ 1`, `true ↦ 2`) and `countReal : Bool → ℝ`.
   Their sum `selectedSum s = ∑ j, countNat (s j)` lies in `[m, 2m]`, taking at most
   `m + 1` values (`selectedSumIndex : (Fin m → Bool) → Fin (m + 1)`). Hence any subset
   of `Fin m → Bool` on which `s ↦ filler (selectedSum s)` is injective has cardinality
   at most `m + 1` (`card_le_succ_of_filler_inj`).

2. **Explicit coefficient / left-inverse lemmas turning `ℓ∞` error into exact equality**:
   - Rational coordinate separation: distinct rationals `p ≠ q` satisfy
     `((p.den * q.den : ℕ) : ℝ)⁻¹ ≤ |(p : ℝ) - (q : ℝ)|` (`abs_rat_sub_ge_inv_mul_den`),
     yielding `N⁻ᵃ` separation when `p.den * q.den ≤ N ^ a` (`abs_rat_sub_ge_inv_pow`) and
     `N⁻²ᵃ` separation when `p.den, q.den ≤ N ^ a` (`abs_rat_sub_ge_inv_pow_two`).
   - Exact real linear left inverse (`IsLeftInverse`) and scaled left inverse
     (`IsScaledLeftInverse`): an `ℓ∞` bound on the difference of affine images controls each
     coordinate difference via the `ℓ₁` row norm (`abs_sub_le_of_isLeftInverse`,
     `abs_coeff_mul_count_diff_le`), turning sufficiently small `ℓ∞` error into exact
     equality under `N⁻ᵃ` separation (`vec_eq_of_isLeftInverse_of_pow_sep`,
     `rat_vec_eq_of_isLeftInverse_of_linf_err`, `eq_of_same_filler_of_pow_sep`).
   - Single-column (constant-cut, `N⁻²ᵃ · scale`) and paired-column (`N⁻ᵃ · scale`)
     reductions from a matrix `A` with left inverse `Ainv`
     (`isScaledLeftInverse_of_singleColumn`, `isScaledLeftInverse_of_pairedColumns`).

3. **Small-statistic cardinality and density bounds over remaining base choices**:
   For an affine statistic `affineStat M filler other s l` with arbitrary term
   `other (filler (selectedSum s))` fixed within each filler value, the set of small-statistic
   assignments has cardinality `≤ m + 1` (`card_smallStatSet_le_of_scaledLeftInverse`,
   `card_smallStatSet_le_of_pow_sep`, `card_smallStatSet_le_of_singleColumn`,
   `card_smallStatSet_le_of_pairedColumns`, `card_ratAffineSmallStatSet_le`).
   Summing over a finite set `B` of base choices of remaining counts `R` gives the cardinal
   bound `≤ B.card * (m + 1)` (`card_prod_filter_le`, `card_familySmallStatSet_le`,
   `card_univ_familySmallStatSet_le`) and uniform density bound `(m + 1) / 2 ^ m`
   (`density_familySmallStatSet_le`, `density_familySmallStatSet_le_vectorDepth`).
-/

namespace CountForcing

open Finset
open scoped Classical

/-! ### Section 1: Selected counts in `{1, 2}` and sum-determined filler -/

/-- Count in `{1, 2}` encoded by a Boolean: `false ↦ 1`, `true ↦ 2`. -/
def countNat (b : Bool) : ℕ :=
  if b then 2 else 1

/-- Real-valued count in `{1, 2}` encoded by a Boolean. -/
def countReal (b : Bool) : ℝ :=
  (countNat b : ℝ)

/-- Sum of `m` selected counts in `{1, 2}`. -/
def selectedSum {m : ℕ} (s : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, countNat (s j)

/-- Concrete sum-constraint filler count: `total - selectedSum s`. -/
def fillerCount {m : ℕ} (total : ℕ) (s : Fin m → Bool) : ℕ :=
  total - selectedSum s

lemma one_le_countNat (b : Bool) : 1 ≤ countNat b := by
  cases b <;> decide

lemma countNat_le_two (b : Bool) : countNat b ≤ 2 := by
  cases b <;> decide

lemma abs_countReal_sub_eq_one {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    |countReal b₁ - countReal b₂| = 1 := by
  cases b₁ <;> cases b₂
  · exact (h rfl).elim
  · norm_num [countReal, countNat]
  · norm_num [countReal, countNat]
  · exact (h rfl).elim

lemma le_selectedSum {m : ℕ} (s : Fin m → Bool) : m ≤ selectedSum s := by
  calc
    m = ∑ _j : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ j : Fin m, countNat (s j) := Finset.sum_le_sum fun j _ => one_le_countNat (s j)

lemma selectedSum_le {m : ℕ} (s : Fin m → Bool) : selectedSum s ≤ 2 * m := by
  calc
    selectedSum s = ∑ j : Fin m, countNat (s j) := rfl
    _ ≤ ∑ _j : Fin m, (2 : ℕ) := Finset.sum_le_sum fun j _ => countNat_le_two (s j)
    _ = 2 * m := by simp [Nat.mul_comm]

/-- Re-indexing `selectedSum s ∈ [m, 2m]` into `Fin (m + 1)`. -/
def selectedSumIndex {m : ℕ} (s : Fin m → Bool) : Fin (m + 1) :=
  ⟨selectedSum s - m, by
    have hle := selectedSum_le s
    omega⟩

lemma selectedSum_eq_of_selectedSumIndex_eq {m : ℕ} {s₁ s₂ : Fin m → Bool}
    (h : selectedSumIndex s₁ = selectedSumIndex s₂) :
    selectedSum s₁ = selectedSum s₂ := by
  have hsub : selectedSum s₁ - m = selectedSum s₂ - m := congrArg Fin.val h
  have h₁ := le_selectedSum s₁
  have h₂ := le_selectedSum s₂
  omega

/-- If a sum-determined filler uniquely determines the selected assignment on `S`,
then `S` has cardinality at most `m + 1`. -/
theorem card_le_succ_of_filler_inj {m : ℕ} {Φ : Type*}
    (filler : ℕ → Φ) (S : Finset (Fin m → Bool))
    (hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, filler (selectedSum s₁) = filler (selectedSum s₂) → s₁ = s₂) :
    S.card ≤ m + 1 := by
  have hcard :
      S.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := by
    refine Finset.card_le_card_of_injOn selectedSumIndex
      (fun _ _ => Finset.mem_univ _) ?_
    intro s₁ hs₁ s₂ hs₂ hidx
    have hsum : selectedSum s₁ = selectedSum s₂ :=
      selectedSum_eq_of_selectedSumIndex_eq hidx
    exact hinj s₁ hs₁ s₂ hs₂ (congrArg filler hsum)
  simpa using hcard

/-! ### Section 2: Rational coordinate separation and real linear left inverses -/

/-- Exact separation of distinct rational numbers by the reciprocal of the product of
their denominators. -/
lemma abs_rat_sub_ge_inv_mul_den {p q : ℚ} (h : p ≠ q) :
    ((p.den * q.den : ℕ) : ℝ)⁻¹ ≤ |(p : ℝ) - (q : ℝ)| := by
  have hpden : (p.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
  have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hprod_pos : (0 : ℝ) < ((p.den * q.den : ℕ) : ℝ) := by
    have : 0 < p.den * q.den := Nat.mul_pos (Nat.pos_of_ne_zero p.den_nz) (Nat.pos_of_ne_zero q.den_nz)
    exact Nat.cast_pos.mpr this
  let z : ℤ := p.num * (q.den : ℤ) - q.num * (p.den : ℤ)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hq_eq : (p.num : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (p.den : ℚ) := by
      have hz' : p.num * (q.den : ℤ) = q.num * (p.den : ℤ) := sub_eq_zero.mp hz0
      exact_mod_cast hz'
    have hp_mul : p * (p.den : ℚ) = (p.num : ℚ) := Rat.mul_den_eq_num p
    have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hmul : p * ((p.den : ℚ) * (q.den : ℚ)) = q * ((p.den : ℚ) * (q.den : ℚ)) := by
      calc
        p * ((p.den : ℚ) * (q.den : ℚ)) = (p * (p.den : ℚ)) * (q.den : ℚ) := by ring
        _ = (p.num : ℚ) * (q.den : ℚ) := by rw [hp_mul]
        _ = (q.num : ℚ) * (p.den : ℚ) := hq_eq
        _ = (q * (q.den : ℚ)) * (p.den : ℚ) := by rw [hq_mul]
        _ = q * ((p.den : ℚ) * (q.den : ℚ)) := by ring
    have hden_ne : (p.den : ℚ) * (q.den : ℚ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr p.den_nz) (Nat.cast_ne_zero.mpr q.den_nz)
    exact h (mul_right_cancel₀ hden_ne hmul)
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hz1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    have hz1' : ((1 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := Int.cast_le.mpr hz1
    simpa [Int.cast_abs] using hz1'
  have hmul_eq : ((p : ℝ) - (q : ℝ)) * ((p.den * q.den : ℕ) : ℝ) = (z : ℝ) := by
    have hp_mul : (p : ℝ) * (p.den : ℝ) = (p.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num p
    have hq_mul : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num q
    calc
      ((p : ℝ) - (q : ℝ)) * ((p.den * q.den : ℕ) : ℝ)
          = ((p : ℝ) * (p.den : ℝ)) * (q.den : ℝ) - ((q : ℝ) * (q.den : ℝ)) * (p.den : ℝ) := by
              push_cast; ring
      _ = (p.num : ℝ) * (q.den : ℝ) - (q.num : ℝ) * (p.den : ℝ) := by
            rw [hp_mul, hq_mul]
      _ = (z : ℝ) := by
            dsimp [z]; push_cast; ring
  have h1 : (1 : ℝ) ≤ |(p : ℝ) - (q : ℝ)| * ((p.den * q.den : ℕ) : ℝ) := by
    calc
      (1 : ℝ) ≤ |(z : ℝ)| := hz_abs
      _ = |((p : ℝ) - (q : ℝ)) * ((p.den * q.den : ℕ) : ℝ)| := by rw [hmul_eq]
      _ = |(p : ℝ) - (q : ℝ)| * |((p.den * q.den : ℕ) : ℝ)| := abs_mul _ _
      _ = |(p : ℝ) - (q : ℝ)| * ((p.den * q.den : ℕ) : ℝ) := by rw [abs_of_pos hprod_pos]
  exact (inv_le_iff_one_le_mul₀ hprod_pos).mpr (by simpa [mul_comm] using h1)

/-- `N⁻ᵃ` separation for distinct rationals with `p.den * q.den ≤ N ^ a`. -/
lemma abs_rat_sub_ge_inv_pow {p q : ℚ} {N a : ℕ}
    (h : p ≠ q) (hden : p.den * q.den ≤ N ^ a) :
    ((N : ℝ) ^ a)⁻¹ ≤ |(p : ℝ) - (q : ℝ)| := by
  have hprod_pos : (0 : ℝ) < ((p.den * q.den : ℕ) : ℝ) := by
    have : 0 < p.den * q.den := Nat.mul_pos (Nat.pos_of_ne_zero p.den_nz) (Nat.pos_of_ne_zero q.den_nz)
    exact Nat.cast_pos.mpr this
  have hle : ((p.den * q.den : ℕ) : ℝ) ≤ (N : ℝ) ^ a := by
    exact_mod_cast hden
  exact le_trans (inv_anti₀ hprod_pos hle) (abs_rat_sub_ge_inv_mul_den h)

/-- `N⁻²ᵃ` separation for distinct rationals with individual denominators at most `N ^ a`. -/
lemma abs_rat_sub_ge_inv_pow_two {p q : ℚ} {N a : ℕ}
    (h : p ≠ q) (hp : p.den ≤ N ^ a) (hq : q.den ≤ N ^ a) :
    ((N : ℝ) ^ (2 * a))⁻¹ ≤ |(p : ℝ) - (q : ℝ)| := by
  have hden : p.den * q.den ≤ N ^ (2 * a) := by
    calc
      p.den * q.den ≤ N ^ a * N ^ a := Nat.mul_le_mul hp hq
      _ = N ^ (a + a) := (pow_add N a a).symm
      _ = N ^ (2 * a) := by rw [two_mul]
  exact abs_rat_sub_ge_inv_pow h hden

/-- Real linear left inverse relation `L * A = I`. -/
def IsLeftInverse {k u : ℕ} (L : Fin u → Fin k → ℝ) (A : Fin k → Fin u → ℝ) : Prop :=
  ∀ i c : Fin u, ∑ l : Fin k, L i l * A l c = if i = c then 1 else 0

/-- Scaled real linear left inverse relation `L * M = diag(coeff)`. -/
def IsScaledLeftInverse {k m : ℕ}
    (L : Fin m → Fin k → ℝ) (M : Fin k → Fin m → ℝ) (coeff : Fin m → ℝ) : Prop :=
  ∀ j j' : Fin m, ∑ l : Fin k, L j l * M l j' = if j = j' then coeff j else 0

lemma isScaledLeftInverse_one_iff {k m : ℕ}
    (L : Fin m → Fin k → ℝ) (M : Fin k → Fin m → ℝ) :
    IsScaledLeftInverse L M (fun _ => 1) ↔ IsLeftInverse L M :=
  Iff.rfl

/-- Single-column specialization (constant-cut case of `vector_depth.md` (5)):
each selected count `j` scales a distinct column `idx j` of `A` by `coeff j`. -/
lemma isScaledLeftInverse_of_singleColumn {k u m : ℕ}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx : Fin m → Fin u} (hidx : Function.Injective idx)
    (coeff : Fin m → ℝ) :
    IsScaledLeftInverse (fun j l => Ainv (idx j) l)
      (fun l j => A l (idx j) * coeff j) coeff := by
  intro j j'
  calc
    ∑ l : Fin k, Ainv (idx j) l * (A l (idx j') * coeff j')
        = (∑ l : Fin k, Ainv (idx j) l * A l (idx j')) * coeff j' := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
    _ = (if idx j = idx j' then (1 : ℝ) else 0) * coeff j' := by
            rw [hinv (idx j) (idx j')]
    _ = if j = j' then coeff j else 0 := by
            by_cases h : j = j'
            · subst h; simp
            · have hne : idx j ≠ idx j' := fun heq => h (hidx heq)
              simp [h, hne]

/-- Paired-column specialization (varying-cut case of `vector_depth.md` (4)–(5)):
each selected count `j` scales columns `idx₁ j` and `idx₂ j` of `A`, where `idx₂` is
injective and disjoint from the range of `idx₁`. Selecting row `idx₂ j` of `Ainv`
isolates `coeff₂ j`. -/
lemma isScaledLeftInverse_of_pairedColumns {k u m : ℕ}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx₁ idx₂ : Fin m → Fin u}
    (hidx₂ : Function.Injective idx₂)
    (hdisj : ∀ j j', idx₂ j ≠ idx₁ j')
    (coeff₁ coeff₂ : Fin m → ℝ) :
    IsScaledLeftInverse (fun j l => Ainv (idx₂ j) l)
      (fun l j => A l (idx₁ j) * coeff₁ j + A l (idx₂ j) * coeff₂ j) coeff₂ := by
  intro j j'
  calc
    ∑ l : Fin k, Ainv (idx₂ j) l * (A l (idx₁ j') * coeff₁ j' + A l (idx₂ j') * coeff₂ j')
        = (∑ l : Fin k, Ainv (idx₂ j) l * A l (idx₁ j')) * coeff₁ j'
          + (∑ l : Fin k, Ainv (idx₂ j) l * A l (idx₂ j')) * coeff₂ j' := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
    _ = (if idx₂ j = idx₁ j' then (1 : ℝ) else 0) * coeff₁ j'
          + (if idx₂ j = idx₂ j' then (1 : ℝ) else 0) * coeff₂ j' := by
            rw [hinv (idx₂ j) (idx₁ j'), hinv (idx₂ j) (idx₂ j')]
    _ = if j = j' then coeff₂ j else 0 := by
            have hd : idx₂ j ≠ idx₁ j' := hdisj j j'
            by_cases h : j = j'
            · subst h; simp [hd]
            · have hne : idx₂ j ≠ idx₂ j' := fun heq => h (hidx₂ heq)
              simp [hd, h, hne]

/-- Multiplying an affine difference by a real linear left inverse recovers the exact
coordinate difference and bounds it by the row `ℓ₁` norm times the `ℓ∞` error. -/
lemma abs_sub_le_of_isLeftInverse {k u : ℕ}
    {L : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse L A)
    (x₁ x₂ : Fin u → ℝ) (b : Fin k → ℝ) {δ : ℝ}
    (herr : ∀ l : Fin k,
      |(∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)| ≤ δ)
    (i : Fin u) :
    |x₁ i - x₂ i| ≤ (∑ l : Fin k, |L i l|) * δ := by
  have hrec :
      ∑ l : Fin k, L i l *
        ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)) =
        x₁ i - x₂ i := by
    calc
      ∑ l : Fin k, L i l *
          ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l))
          = ∑ l : Fin k, ∑ c : Fin u, L i l * (A l c * (x₁ c - x₂ c)) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hdiff :
                  (∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l) =
                    ∑ c : Fin u, A l c * (x₁ c - x₂ c) := by
                rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
              rw [hdiff, Finset.mul_sum]
      _ = ∑ c : Fin u, (∑ l : Fin k, L i l * A l c) * (x₁ c - x₂ c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ c : Fin u, (if i = c then (1 : ℝ) else 0) * (x₁ c - x₂ c) := by
            refine Finset.sum_congr rfl fun c _ => by rw [hinv i c]
      _ = x₁ i - x₂ i := by simp
  calc
    |x₁ i - x₂ i|
        = |∑ l : Fin k, L i l *
            ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l))| := by
            rw [hrec]
    _ ≤ ∑ l : Fin k, |L i l *
          ((∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin k, |L i l| *
          |(∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)| := by
          refine Finset.sum_congr rfl fun l _ => abs_mul _ _
    _ ≤ ∑ l : Fin k, |L i l| * δ :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (herr l) (abs_nonneg _)
    _ = (∑ l : Fin k, |L i l|) * δ := (Finset.sum_mul _ _ _).symm

/-- Explicit coefficient/inverse lemma turning an `ℓ∞` affine error bound into exact
vector equality using `N⁻ᵃ · scale` coordinate separation. -/
theorem vec_eq_of_isLeftInverse_of_pow_sep {k u : ℕ}
    {L : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse L A)
    {x₁ x₂ : Fin u → ℝ} {b : Fin k → ℝ}
    {N a : ℕ} {C δ scale : ℝ}
    (hL : ∀ i l, |L i l| ≤ C)
    (hδ0 : 0 ≤ δ)
    (hsep : ∀ i, x₁ i ≠ x₂ i → ((N : ℝ) ^ a)⁻¹ * scale ≤ |x₁ i - x₂ i|)
    (herr : ∀ l : Fin k,
      |(∑ c : Fin u, A l c * x₁ c + b l) - (∑ c : Fin u, A l c * x₂ c + b l)| ≤ δ)
    (hsmall : (k : ℝ) * C * δ < ((N : ℝ) ^ a)⁻¹ * scale) :
    x₁ = x₂ := by
  funext i
  by_contra hne
  have h1 : ((N : ℝ) ^ a)⁻¹ * scale ≤ |x₁ i - x₂ i| := hsep i hne
  have h2 : |x₁ i - x₂ i| ≤ (∑ l : Fin k, |L i l|) * δ :=
    abs_sub_le_of_isLeftInverse hinv x₁ x₂ b herr i
  have hrow : ∑ l : Fin k, |L i l| ≤ (k : ℝ) * C := by
    calc
      ∑ l : Fin k, |L i l| ≤ ∑ _l : Fin k, C := Finset.sum_le_sum fun l _ => hL i l
      _ = (k : ℝ) * C := by simp
  have h3 : (∑ l : Fin k, |L i l|) * δ ≤ (k : ℝ) * C * δ :=
    mul_le_mul_of_nonneg_right hrow hδ0
  linarith

/-- Explicit inverse lemma turning an `ℓ∞` affine error bound into exact equality of
rational coordinate vectors using `N⁻ᵃ` rational separation. -/
theorem rat_vec_eq_of_isLeftInverse_of_linf_err {k u : ℕ}
    {L : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse L A)
    {q₁ q₂ : Fin u → ℚ} {b : Fin k → ℝ}
    {N a : ℕ} {C δ : ℝ}
    (hL : ∀ i l, |L i l| ≤ C)
    (hδ0 : 0 ≤ δ)
    (hden : ∀ i, (q₁ i).den * (q₂ i).den ≤ N ^ a)
    (herr : ∀ l : Fin k,
      |(∑ c : Fin u, A l c * (q₁ c : ℝ) + b l) - (∑ c : Fin u, A l c * (q₂ c : ℝ) + b l)| ≤ δ)
    (hsmall : (k : ℝ) * C * δ < ((N : ℝ) ^ a)⁻¹) :
    q₁ = q₂ := by
  have hcast : (fun c => (q₁ c : ℝ)) = (fun c => (q₂ c : ℝ)) := by
    refine vec_eq_of_isLeftInverse_of_pow_sep (scale := (1 : ℝ)) hinv hL hδ0 ?_ herr
      (by simpa using hsmall)
    intro i hne
    have hqne : q₁ i ≠ q₂ i := fun h => hne (by rw [h])
    simpa using abs_rat_sub_ge_inv_pow hqne (hden i)
  funext i
  exact Rat.cast_injective (congrFun hcast i)

/-! ### Section 3: Affine statistic with filler-dependent other term and uniqueness -/

/-- Real affine map from `m` Boolean selected counts in `{1, 2}` to `k` statistic coordinates,
plus an arbitrary `other` term fixed within each value of `filler (selectedSum s)`. -/
def affineStat {m k : ℕ} {Φ : Type*}
    (M : Fin k → Fin m → ℝ) (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    (s : Fin m → Bool) (l : Fin k) : ℝ :=
  (∑ j : Fin m, M l j * countReal (s j)) + other (filler (selectedSum s)) l

/-- Scaled left inverse controls `|coeff j| * |countReal (s₁ j) - countReal (s₂ j)|`
for two assignments sharing the same filler value. -/
lemma abs_coeff_mul_count_diff_le {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    {filler : ℕ → Φ} {other : Φ → Fin k → ℝ}
    {s₁ s₂ : Fin m → Bool}
    (hfill : filler (selectedSum s₁) = filler (selectedSum s₂))
    {δ : ℝ}
    (herr : ∀ l : Fin k,
      |affineStat M filler other s₁ l - affineStat M filler other s₂ l| ≤ δ)
    (j : Fin m) :
    |coeff j| * |countReal (s₁ j) - countReal (s₂ j)| ≤ (∑ l : Fin k, |L j l|) * δ := by
  have hrec :
      ∑ l : Fin k, L j l *
        (affineStat M filler other s₁ l - affineStat M filler other s₂ l) =
        coeff j * (countReal (s₁ j) - countReal (s₂ j)) := by
    calc
      ∑ l : Fin k, L j l *
          (affineStat M filler other s₁ l - affineStat M filler other s₂ l)
          = ∑ l : Fin k, ∑ j' : Fin m,
              L j l * (M l j' * (countReal (s₁ j') - countReal (s₂ j'))) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hdiff :
                  affineStat M filler other s₁ l - affineStat M filler other s₂ l =
                    ∑ j' : Fin m, M l j' * (countReal (s₁ j') - countReal (s₂ j')) := by
                unfold affineStat
                rw [hfill, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j' _ => by ring
              rw [hdiff, Finset.mul_sum]
      _ = ∑ j' : Fin m, (∑ l : Fin k, L j l * M l j') *
            (countReal (s₁ j') - countReal (s₂ j')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ j' : Fin m, (if j = j' then coeff j else 0) *
            (countReal (s₁ j') - countReal (s₂ j')) := by
            refine Finset.sum_congr rfl fun j' _ => by rw [hinv j j']
      _ = coeff j * (countReal (s₁ j) - countReal (s₂ j)) := by simp
  calc
    |coeff j| * |countReal (s₁ j) - countReal (s₂ j)|
        = |coeff j * (countReal (s₁ j) - countReal (s₂ j))| := (abs_mul _ _).symm
    _ = |∑ l : Fin k, L j l *
          (affineStat M filler other s₁ l - affineStat M filler other s₂ l)| := by
          rw [hrec]
    _ ≤ ∑ l : Fin k, |L j l *
          (affineStat M filler other s₁ l - affineStat M filler other s₂ l)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin k, |L j l| *
          |affineStat M filler other s₁ l - affineStat M filler other s₂ l| := by
          refine Finset.sum_congr rfl fun l _ => abs_mul _ _
    _ ≤ ∑ l : Fin k, |L j l| * δ :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (herr l) (abs_nonneg _)
    _ = (∑ l : Fin k, |L j l|) * δ := (Finset.sum_mul _ _ _).symm

/-- Within a fixed filler value, a scaled left inverse turns a sufficiently small `ℓ∞`
error on `affineStat` into exact equality of the Boolean count assignments. -/
theorem eq_of_same_filler_of_scaledLeftInverse {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    {filler : ℕ → Φ} {other : Φ → Fin k → ℝ}
    {s₁ s₂ : Fin m → Bool}
    (hfill : filler (selectedSum s₁) = filler (selectedSum s₂))
    {δ : ℝ}
    (herr : ∀ l : Fin k,
      |affineStat M filler other s₁ l - affineStat M filler other s₂ l| ≤ δ)
    (hgap : ∀ j : Fin m, (∑ l : Fin k, |L j l|) * δ < |coeff j|) :
    s₁ = s₂ := by
  funext j
  by_contra hne
  have h1 := abs_coeff_mul_count_diff_le hinv hfill herr j
  rw [abs_countReal_sub_eq_one hne, mul_one] at h1
  linarith [hgap j]

/-- Explicit coefficient/inverse lemma turning an `ℓ∞` error bound on `affineStat` into
exact equality of Boolean selected counts using `N⁻ᵃ · scale` coefficient separation. -/
theorem eq_of_same_filler_of_pow_sep {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    {filler : ℕ → Φ} {other : Φ → Fin k → ℝ}
    {s₁ s₂ : Fin m → Bool}
    (hfill : filler (selectedSum s₁) = filler (selectedSum s₂))
    {N a : ℕ} {C δ scale : ℝ}
    (hL : ∀ j l, |L j l| ≤ C)
    (hδ0 : 0 ≤ δ)
    (hcoeff : ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff j|)
    (herr : ∀ l : Fin k,
      |affineStat M filler other s₁ l - affineStat M filler other s₂ l| ≤ δ)
    (hsmall : (k : ℝ) * C * δ < ((N : ℝ) ^ a)⁻¹ * scale) :
    s₁ = s₂ := by
  refine eq_of_same_filler_of_scaledLeftInverse hinv hfill herr fun j => ?_
  have hrow : ∑ l : Fin k, |L j l| ≤ (k : ℝ) * C := by
    calc
      ∑ l : Fin k, |L j l| ≤ ∑ _l : Fin k, C := Finset.sum_le_sum fun l _ => hL j l
      _ = (k : ℝ) * C := by simp
  have hmul : (∑ l : Fin k, |L j l|) * δ ≤ (k : ℝ) * C * δ :=
    mul_le_mul_of_nonneg_right hrow hδ0
  linarith [hcoeff j]

/-- Coefficient lower bound for the constant-cut case (`w ≥ N⁻ᵃ`, `|v - θ| ≥ N⁻ᵃ`,
`eFactor ≥ scale ≥ 0` implies `|w * (v - θ) * eFactor| ≥ N⁻²ᵃ * scale`). -/
lemma abs_constCut_coeff_ge {N a : ℕ} {w v θ eFactor scale : ℝ}
    (hN : 0 < N)
    (hw : ((N : ℝ) ^ a)⁻¹ ≤ w)
    (hv : ((N : ℝ) ^ a)⁻¹ ≤ |v - θ|)
    (hscale0 : 0 ≤ scale)
    (he : scale ≤ eFactor) :
    ((N : ℝ) ^ (2 * a))⁻¹ * scale ≤ |w * (v - θ) * eFactor| := by
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hN) a
  have hinv_nonneg : (0 : ℝ) ≤ ((N : ℝ) ^ a)⁻¹ := inv_nonneg.mpr (le_of_lt hpow_pos)
  have hw0 : 0 ≤ w := le_trans hinv_nonneg hw
  have he0 : 0 ≤ eFactor := le_trans hscale0 he
  have hinv_mul : ((N : ℝ) ^ (2 * a))⁻¹ = ((N : ℝ) ^ a)⁻¹ * ((N : ℝ) ^ a)⁻¹ := by
    rw [two_mul, pow_add, mul_inv]
  rw [hinv_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg he0]
  have h1 : ((N : ℝ) ^ a)⁻¹ * ((N : ℝ) ^ a)⁻¹ ≤ w * |v - θ| :=
    mul_le_mul hw hv hinv_nonneg hw0
  exact mul_le_mul h1 he hscale0 (mul_nonneg hw0 (abs_nonneg _))

/-- Coefficient lower bound for the paired-column case (`w ≥ N⁻ᵃ`, `eFactor ≥ scale ≥ 0`
implies `|-(w * eFactor)| ≥ N⁻ᵃ * scale`). -/
lemma abs_paired_coeff_ge {N a : ℕ} {w eFactor scale : ℝ}
    (hN : 0 < N)
    (hw : ((N : ℝ) ^ a)⁻¹ ≤ w)
    (hscale0 : 0 ≤ scale)
    (he : scale ≤ eFactor) :
    ((N : ℝ) ^ a)⁻¹ * scale ≤ |-(w * eFactor)| := by
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hN) a
  have hinv_nonneg : (0 : ℝ) ≤ ((N : ℝ) ^ a)⁻¹ := inv_nonneg.mpr (le_of_lt hpow_pos)
  have hw0 : 0 ≤ w := le_trans hinv_nonneg hw
  have he0 : 0 ≤ eFactor := le_trans hscale0 he
  rw [abs_neg, abs_mul, abs_of_nonneg hw0, abs_of_nonneg he0]
  exact mul_le_mul hw he hscale0 hw0

/-! ### Section 4: `≤ m + 1` possibilities for small statistics -/

/-- Set of selected count assignments whose `k` affine statistics all have magnitude `≤ ε`. -/
noncomputable def smallStatSet {m k : ℕ} {Φ : Type*}
    (M : Fin k → Fin m → ℝ) (filler : ℕ → Φ) (other : Φ → Fin k → ℝ) (ε : ℝ) :
    Finset (Fin m → Bool) :=
  Finset.univ.filter (fun s => ∀ l : Fin k, |affineStat M filler other s l| ≤ ε)

lemma abs_sub_le_two_mul_of_le {x y ε : ℝ} (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    |x - y| ≤ 2 * ε := by
  calc
    |x - y| ≤ |x| + |y| := abs_sub x y
    _ ≤ ε + ε := add_le_add hx hy
    _ = 2 * ε := by ring

/-- At most `m + 1` selected count assignments have all `k` statistics bounded by `ε`,
given a scaled left inverse whose row `ℓ₁` norms beat the coefficient magnitudes. -/
theorem card_smallStatSet_le_of_scaledLeftInverse {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ) {ε : ℝ}
    (hgap : ∀ j : Fin m, (∑ l : Fin k, |L j l|) * (2 * ε) < |coeff j|) :
    (smallStatSet M filler other ε).card ≤ m + 1 := by
  refine card_le_succ_of_filler_inj filler _ ?_
  intro s₁ hs₁ s₂ hs₂ hfill
  have h₁ : ∀ l : Fin k, |affineStat M filler other s₁ l| ≤ ε := (Finset.mem_filter.mp hs₁).2
  have h₂ : ∀ l : Fin k, |affineStat M filler other s₂ l| ≤ ε := (Finset.mem_filter.mp hs₂).2
  exact eq_of_same_filler_of_scaledLeftInverse (other := other) hinv hfill
    (fun l => abs_sub_le_two_mul_of_le (h₁ l) (h₂ l)) hgap

/-- At most `m + 1` small-statistic assignments under an entrywise inverse bound `C`,
`N⁻ᵃ · scale` coefficient separation, and `2 * k * C * ε < N⁻ᵃ * scale`. -/
theorem card_smallStatSet_le_of_pow_sep {m k : ℕ} {Φ : Type*}
    {L : Fin m → Fin k → ℝ} {M : Fin k → Fin m → ℝ} {coeff : Fin m → ℝ}
    (hinv : IsScaledLeftInverse L M coeff)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hL : ∀ j l, |L j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (smallStatSet M filler other ε).card ≤ m + 1 := by
  refine card_le_succ_of_filler_inj filler _ ?_
  intro s₁ hs₁ s₂ hs₂ hfill
  have h₁ : ∀ l : Fin k, |affineStat M filler other s₁ l| ≤ ε := (Finset.mem_filter.mp hs₁).2
  have h₂ : ∀ l : Fin k, |affineStat M filler other s₂ l| ≤ ε := (Finset.mem_filter.mp hs₂).2
  refine eq_of_same_filler_of_pow_sep hinv hfill hL (by linarith) hcoeff
    (fun l => abs_sub_le_two_mul_of_le (h₁ l) (h₂ l)) (by linarith)

/-- Constant-cut specialization of `vector_depth.md` (5): `≤ m + 1` small-statistic
assignments using `N⁻²ᵃ · scale` separation from `w_j ≥ N⁻ᵃ`, `|v_j - θ| ≥ N⁻ᵃ`,
and `eFactor_j ≥ scale`. -/
theorem card_smallStatSet_le_of_singleColumn {m k u : ℕ} {Φ : Type*}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx : Fin m → Fin u} (hidx : Function.Injective idx)
    (w v eFactor : Fin m → ℝ) (θ : ℝ)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hN : 0 < N)
    (hAinv : ∀ i l, |Ainv i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hscale0 : 0 ≤ scale)
    (hw : ∀ j, ((N : ℝ) ^ a)⁻¹ ≤ w j)
    (hv : ∀ j, ((N : ℝ) ^ a)⁻¹ ≤ |v j - θ|)
    (he : ∀ j, scale ≤ eFactor j)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ (2 * a))⁻¹ * scale) :
    (smallStatSet (fun l j => A l (idx j) * (w j * (v j - θ) * eFactor j))
      filler other ε).card ≤ m + 1 := by
  refine card_smallStatSet_le_of_pow_sep
    (isScaledLeftInverse_of_singleColumn hinv hidx (fun j => w j * (v j - θ) * eFactor j))
    filler other (fun j l => hAinv (idx j) l) hε0 ?_ hsmall
  intro j
  exact abs_constCut_coeff_ge hN (hw j) (hv j) hscale0 (he j)

/-- Paired-column specialization of `vector_depth.md` (4)–(5): `≤ m + 1` small-statistic
assignments using `N⁻ᵃ · scale` separation from the second column of each pair. -/
theorem card_smallStatSet_le_of_pairedColumns {m k u : ℕ} {Φ : Type*}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {idx₁ idx₂ : Fin m → Fin u}
    (hidx₂ : Function.Injective idx₂)
    (hdisj : ∀ j j', idx₂ j ≠ idx₁ j')
    (coeff₁ w eFactor : Fin m → ℝ)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hN : 0 < N)
    (hAinv : ∀ i l, |Ainv i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hscale0 : 0 ≤ scale)
    (hw : ∀ j, ((N : ℝ) ^ a)⁻¹ ≤ w j)
    (he : ∀ j, scale ≤ eFactor j)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (smallStatSet
      (fun l j => A l (idx₁ j) * coeff₁ j + A l (idx₂ j) * (-(w j * eFactor j)))
      filler other ε).card ≤ m + 1 := by
  refine card_smallStatSet_le_of_pow_sep
    (isScaledLeftInverse_of_pairedColumns hinv hidx₂ hdisj coeff₁ (fun j => -(w j * eFactor j)))
    filler other (fun j l => hAinv (idx₂ j) l) hε0 ?_ hsmall
  intro j
  exact abs_paired_coeff_ge hN (hw j) hscale0 (he j)

/-- Affine statistic through a rational coordinate map `q : (Fin m → Bool) → (Fin u → ℚ)`
and a real matrix `A`, with filler-dependent `other` term. -/
def ratAffineStat {m k u : ℕ} {Φ : Type*}
    (A : Fin k → Fin u → ℝ) (q : (Fin m → Bool) → (Fin u → ℚ))
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    (s : Fin m → Bool) (l : Fin k) : ℝ :=
  (∑ c : Fin u, A l c * (q s c : ℝ)) + other (filler (selectedSum s)) l

/-- Rational-coordinate-separation variant: if `q` is injective with denominator products
at most `N ^ a` and `A` has left inverse `Ainv` bounded by `C`, then `2 * k * C * ε < N⁻ᵃ`
implies at most `m + 1` small-statistic assignments. -/
theorem card_ratAffineSmallStatSet_le {m k u : ℕ} {Φ : Type*}
    {Ainv : Fin u → Fin k → ℝ} {A : Fin k → Fin u → ℝ}
    (hinv : IsLeftInverse Ainv A)
    {q : (Fin m → Bool) → (Fin u → ℚ)} (hq : Function.Injective q)
    (filler : ℕ → Φ) (other : Φ → Fin k → ℝ)
    {N a : ℕ} {C ε : ℝ}
    (hAinv : ∀ i l, |Ainv i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hden : ∀ s₁ s₂ c, (q s₁ c).den * (q s₂ c).den ≤ N ^ a)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹) :
    (Finset.univ.filter (fun s => ∀ l : Fin k, |ratAffineStat A q filler other s l| ≤ ε)).card ≤
      m + 1 := by
  refine card_le_succ_of_filler_inj filler _ ?_
  intro s₁ hs₁ s₂ hs₂ hfill
  have h₁ : ∀ l : Fin k, |ratAffineStat A q filler other s₁ l| ≤ ε := (Finset.mem_filter.mp hs₁).2
  have h₂ : ∀ l : Fin k, |ratAffineStat A q filler other s₂ l| ≤ ε := (Finset.mem_filter.mp hs₂).2
  have hqeq : q s₁ = q s₂ := by
    refine rat_vec_eq_of_isLeftInverse_of_linf_err (b := other (filler (selectedSum s₁)))
      (δ := 2 * ε) hinv hAinv (by linarith) (hden s₁ s₂) ?_ (by linarith)
    intro l
    have hsub := abs_sub_le_two_mul_of_le (h₁ l) (h₂ l)
    simpa [ratAffineStat, hfill] using hsub
  exact hq hqeq

/-! ### Section 5: Cardinal and uniform density bounds over finite remaining base choices -/

/-- General slice-counting bound over a finite base set `B` of remaining count choices. -/
theorem card_prod_filter_le {R : Type*} {m : ℕ}
    (B : Finset R) (P : R → (Fin m → Bool) → Prop)
    [DecidablePred (fun p : R × (Fin m → Bool) => P p.1 p.2)]
    [∀ r, DecidablePred (P r)]
    (hslice : ∀ r ∈ B, (Finset.univ.filter (P r)).card ≤ m + 1) :
    ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).filter (fun p => P p.1 p.2)).card ≤
      B.card * (m + 1) := by
  rw [Finset.card_filter, Finset.sum_product]
  calc
    ∑ r ∈ B, ∑ s : Fin m → Bool, (if P r s then 1 else 0)
        = ∑ r ∈ B, (Finset.univ.filter (P r)).card := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.card_filter]
    _ ≤ ∑ _r ∈ B, (m + 1) := Finset.sum_le_sum hslice
    _ = B.card * (m + 1) := by simp

/-- Family of `(r, s)` pairs (remaining choice `r ∈ B`, selected counts `s : Fin m → Bool`)
whose `k` affine statistics all have magnitude at most `ε`. -/
noncomputable def familySmallStatSet {R : Type*} {m k : ℕ} {Φ : Type*}
    (B : Finset R)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ) (ε : ℝ) :
    Finset (R × (Fin m → Bool)) :=
  (B ×ˢ (Finset.univ : Finset (Fin m → Bool))).filter
    (fun p => ∀ l : Fin k, |affineStat (M p.1) (filler p.1) (other p.1) p.2 l| ≤ ε)

/-- Cardinal bound over a finite set `B` of base choices of remaining counts:
if each `r ∈ B` admits a scaled left inverse with `N⁻ᵃ · scale` separation and
`2 * k * C * ε < N⁻ᵃ * scale`, then at most `B.card * (m + 1)` pairs have all statistics `≤ ε`. -/
theorem card_familySmallStatSet_le {R : Type*} {m k : ℕ} {Φ : Type*}
    (B : Finset R)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r ∈ B, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r ∈ B, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r ∈ B, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet B M filler other ε).card ≤ B.card * (m + 1) := by
  unfold familySmallStatSet
  refine card_prod_filter_le B
    (fun r s => ∀ l : Fin k, |affineStat (M r) (filler r) (other r) s l| ≤ ε) fun r hr => ?_
  exact card_smallStatSet_le_of_pow_sep
    (hinv r hr) (filler r) (other r) (hL r hr) hε0 (hcoeff r hr) hsmall

/-- Cardinal bound over a finite set `B` of base choices of remaining counts for the
rational-coordinate-separation model. -/
theorem card_familyRatAffineSmallStatSet_le {R : Type*} {m k u : ℕ} {Φ : Type*}
    (B : Finset R)
    (A : R → Fin k → Fin u → ℝ) (Ainv : R → Fin u → Fin k → ℝ)
    (q : R → (Fin m → Bool) → (Fin u → ℚ))
    (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    {N a : ℕ} {C ε : ℝ}
    (hinv : ∀ r ∈ B, IsLeftInverse (Ainv r) (A r))
    (hq : ∀ r ∈ B, Function.Injective (q r))
    (hAinv : ∀ r ∈ B, ∀ i l, |Ainv r i l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hden : ∀ r ∈ B, ∀ s₁ s₂ c, (q r s₁ c).den * (q r s₂ c).den ≤ N ^ a)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹) :
    ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).filter
      (fun p => ∀ l : Fin k, |ratAffineStat (A p.1) (q p.1) (filler p.1) (other p.1) p.2 l| ≤ ε)).card ≤
      B.card * (m + 1) := by
  refine card_prod_filter_le B
    (fun r s => ∀ l : Fin k, |ratAffineStat (A r) (q r) (filler r) (other r) s l| ≤ ε) fun r hr => ?_
  exact card_ratAffineSmallStatSet_le
    (hinv r hr) (hq r hr) (filler r) (other r) (hAinv r hr) hε0 (hden r hr) hsmall

/-- Cardinal bound over all base choices `r : R` of a finite type `R`. -/
theorem card_univ_familySmallStatSet_le {R : Type*} [Fintype R] {m k : ℕ} {Φ : Type*}
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet (Finset.univ : Finset R) M filler other ε).card ≤
      Fintype.card R * (m + 1) := by
  simpa using card_familySmallStatSet_le (Finset.univ : Finset R) M filler other L coeff
    (fun r _ => hinv r) (fun r _ => hL r) hε0 (fun r _ => hcoeff r) hsmall

/-- Concrete total-row-budget specialization where `filler r sum = total r - sum`
(i.e. `fillerCount (total r) s`). -/
theorem card_univ_familySmallStatSet_fillerCount_le {R : Type*} [Fintype R] {m k : ℕ}
    (total : R → ℕ)
    (M : R → Fin k → Fin m → ℝ) (other : R → ℕ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet (Finset.univ : Finset R) M (fun r sum => total r - sum) other ε).card ≤
      Fintype.card R * (m + 1) :=
  card_univ_familySmallStatSet_le M (fun r sum => total r - sum) other L coeff
    hinv hL hε0 hcoeff hsmall

lemma card_fin_bool (m : ℕ) : Fintype.card (Fin m → Bool) = 2 ^ m := by
  simp

/-- Cross-multiplied cardinal/density form over `R × (Fin m → Bool)` (no nonemptiness needed). -/
theorem card_familySmallStatSet_mul_pow_le {R : Type*} [Fintype R] {m k : ℕ} {Φ : Type*}
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    (familySmallStatSet (Finset.univ : Finset R) M filler other ε).card * 2 ^ m ≤
      Fintype.card (R × (Fin m → Bool)) * (m + 1) := by
  have hcard := card_univ_familySmallStatSet_le M filler other L coeff hinv hL hε0 hcoeff hsmall
  have hprod : Fintype.card (R × (Fin m → Bool)) = Fintype.card R * 2 ^ m := by
    rw [Fintype.card_prod, card_fin_bool]
  rw [hprod]
  calc
    (familySmallStatSet (Finset.univ : Finset R) M filler other ε).card * 2 ^ m
        ≤ (Fintype.card R * (m + 1)) * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hcard
    _ = (Fintype.card R * 2 ^ m) * (m + 1) := by ring

/-- Uniform probability / density bound `(m + 1) / 2 ^ m` over `B ×ˢ univ`. -/
theorem density_familySmallStatSet_le {R : Type*} {m k : ℕ} {Φ : Type*}
    (B : Finset R) (hB : 0 < B.card)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r ∈ B, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r ∈ B, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r ∈ B, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    ((familySmallStatSet B M filler other ε).card : ℝ) /
        ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).card : ℝ) ≤
      (m + 1 : ℝ) / (2 : ℝ) ^ m := by
  have hcard :
      ((familySmallStatSet B M filler other ε).card : ℝ) ≤ (B.card : ℝ) * (m + 1 : ℝ) := by
    exact_mod_cast card_familySmallStatSet_le B M filler other L coeff hinv hL hε0 hcoeff hsmall
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hden :
      ((B ×ˢ (Finset.univ : Finset (Fin m → Bool))).card : ℝ) = (B.card : ℝ) * (2 : ℝ) ^ m := by
    rw [Finset.card_product, Finset.card_univ, card_fin_bool]
    push_cast
    rfl
  rw [hden, div_le_div_iff₀ (mul_pos hBpos hpowpos) hpowpos]
  nlinarith

/-- Uniform density bound in the exact `(h + 1) / 2 ^ (h - 1)` form of `vector_depth.md` (5),
covering both `m = h - 1` and `m = h` selected ordinary representatives (`h - 1 ≤ m ≤ h`). -/
theorem density_familySmallStatSet_le_vectorDepth {R : Type*} [Fintype R] [Nonempty R]
    {h m k : ℕ} {Φ : Type*}
    (hm_lo : h - 1 ≤ m) (hm_hi : m ≤ h)
    (M : R → Fin k → Fin m → ℝ) (filler : R → ℕ → Φ) (other : R → Φ → Fin k → ℝ)
    (L : R → Fin m → Fin k → ℝ) (coeff : R → Fin m → ℝ)
    {N a : ℕ} {C ε scale : ℝ}
    (hinv : ∀ r : R, IsScaledLeftInverse (L r) (M r) (coeff r))
    (hL : ∀ r : R, ∀ j l, |L r j l| ≤ C)
    (hε0 : 0 ≤ ε)
    (hcoeff : ∀ r : R, ∀ j : Fin m, ((N : ℝ) ^ a)⁻¹ * scale ≤ |coeff r j|)
    (hsmall : 2 * (k : ℝ) * C * ε < ((N : ℝ) ^ a)⁻¹ * scale) :
    ((familySmallStatSet (Finset.univ : Finset R) M filler other ε).card : ℝ) /
        (Fintype.card (R × (Fin m → Bool)) : ℝ) ≤
      (h + 1 : ℝ) / (2 : ℝ) ^ (h - 1) := by
  have hB : 0 < (Finset.univ : Finset R).card := by
    simpa using Fintype.card_pos (α := R)
  have hbase := density_familySmallStatSet_le (Finset.univ : Finset R) hB M filler other L coeff
    (fun r _ => hinv r) (fun r _ => hL r) hε0 (fun r _ => hcoeff r) hsmall
  have hprod :
      ((Finset.univ : Finset R) ×ˢ (Finset.univ : Finset (Fin m → Bool))).card =
        Fintype.card (R × (Fin m → Bool)) := by
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_prod]
  rw [hprod] at hbase
  have hnum : (m + 1 : ℝ) ≤ (h + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hm_hi 1
  have hpow : (2 : ℝ) ^ (h - 1) ≤ (2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_lo
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (h - 1) := pow_pos (by norm_num) (h - 1)
  have hpow_m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hstep : (m + 1 : ℝ) / (2 : ℝ) ^ m ≤ (h + 1 : ℝ) / (2 : ℝ) ^ (h - 1) := by
    rw [div_le_div_iff₀ hpow_m_pos hpow_pos]
    nlinarith
  exact le_trans hbase hstep

end CountForcing

end UnitCountForcing

-- ===== ThinColumns.lean =====
/-!
# Determinant bounds from thin columns and scaled-integer change of basis

This standalone module formalizes the finite determinant step for thin-column perturbations:

1. If an `n × n` real matrix `B` has entries bounded in absolute value by `ε` on columns `j ∈ J`
   and by `M` on complement columns `j ∉ J`, then
   `|B.det| ≤ n! * ε ^ J.card * M ^ (n - J.card)`.
2. For an `n × n` real matrix `A` and change-of-basis matrix `U` with `L ≤ |U.det|`, entry bounds
   `|(A * U) i j| ≤ ε` on `j ∈ J` and `|(A * U) i j| ≤ M` on `j ∉ J` give
   `|A.det| * L ≤ n! * ε ^ J.card * M ^ (n - J.card)` (with `(A * U) i j = A i j` for `j ∉ J`
   whenever the complement columns of `U` are identity columns). When `0 ≤ ε ≤ M` and
   `n! * ε ^ k * M ^ (n - k) < |A.det| * L`, it follows that `J.card < k`.
3. If columns `j ∈ J` of `U` are row-scaled integer columns `U i j = w i * (c i j : ℝ)` and
   complement columns `j ∉ J` are identity columns, then
   `U.det = (∏ i ∈ J, w i) * ((c.submatrix Subtype.val Subtype.val).det : ℝ)` (and identically for
   any relabeling `Fin J.card ≃ J`), hence `∏ i ∈ J, |w i| ≤ |U.det|` whenever `U.det ≠ 0`
   (or whenever the `J × J` integer minor has nonzero determinant).
-/

noncomputable section UnitThinColumns

namespace ThinColumns

open Matrix Finset

/-- If a matrix `B` has entries bounded by `ε` on columns `J` and by `M` on complement columns
`Jᶜ`, then `|B.det| ≤ n! * ε ^ J.card * M ^ (n - J.card)`. Handles `0 ^ 0 = 1`, empty `J`,
full `J`, and `n = 0` without requiring extra sign hypotheses on `ε` or `M`. -/
theorem abs_det_le_of_col_bounds {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    {ε M : ℝ}
    (hJ : ∀ i, ∀ j ∈ J, |B i j| ≤ ε)
    (hJc : ∀ i, ∀ j ∉ J, |B i j| ≤ M) :
    |B.det| ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ j : Fin n, B (σ j) j| ≤
        ε ^ J.card * M ^ (n - J.card) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    rw [← Finset.prod_mul_prod_compl J (fun j => |B (σ j) j|)]
    have h1 : (∏ j ∈ J, |B (σ j) j|) ≤ ε ^ J.card := by
      calc
        (∏ j ∈ J, |B (σ j) j|) ≤ ∏ _j ∈ J, ε :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => hJ (σ j) j hj
        _ = ε ^ J.card := by simp
    have h1_nonneg : 0 ≤ ε ^ J.card :=
      le_trans (Finset.prod_nonneg fun _ _ => abs_nonneg _) h1
    have h2 : (∏ j ∈ Jᶜ, |B (σ j) j|) ≤ M ^ (n - J.card) := by
      have hcard : Jᶜ.card = n - J.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      calc
        (∏ j ∈ Jᶜ, |B (σ j) j|) ≤ ∏ _j ∈ Jᶜ, M :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj =>
            hJc (σ j) j (Finset.mem_compl.mp hj)
        _ = M ^ Jᶜ.card := by simp
        _ = M ^ (n - J.card) := by rw [hcard]
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) h1_nonneg
  calc
    (∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ j : Fin n, B (σ j) j|)
        ≤ ∑ _σ : Equiv.Perm (Fin n), (ε ^ J.card * M ^ (n - J.card)) :=
          Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (ε ^ J.card * M ^ (n - J.card)) := by
          simp
    _ = (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
          rw [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Change-of-basis determinant bound: if `L ≤ |U.det|`, `|(A * U) i j| ≤ ε` for `j ∈ J`, and
`|(A * U) i j| ≤ M` for `j ∉ J`, then `|A.det| * L ≤ n! * ε ^ J.card * M ^ (n - J.card)`. -/
theorem abs_det_mul_le_of_mul_col_bounds {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hAU_Jc : ∀ i, ∀ j ∉ J, |(A * U) i j| ≤ M) :
    |A.det| * L ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
  calc
    |A.det| * L ≤ |A.det| * |U.det| := mul_le_mul_of_nonneg_left hU (abs_nonneg _)
    _ = |(A * U).det| := by rw [← abs_mul, ← Matrix.det_mul]
    _ ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) :=
      abs_det_le_of_col_bounds (A * U) J hAU_J hAU_Jc

/-- Divided form of `abs_det_mul_le_of_mul_col_bounds` when `0 < L`. -/
theorem abs_det_le_div_of_mul_col_bounds {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hL : 0 < L) (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hAU_Jc : ∀ i, ∀ j ∉ J, |(A * U) i j| ≤ M) :
    |A.det| ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) / L :=
  (le_div_iff₀ hL).2 (abs_det_mul_le_of_mul_col_bounds A U J hU hAU_J hAU_Jc)

/-- If the complement columns (`j ∉ J`) of `U` agree with the identity matrix, then `A * U` agrees
with `A` on those complement columns. -/
theorem mul_apply_eq_of_compl_eq_one {n : ℕ} {R : Type*} [Semiring R]
    (A U : Matrix (Fin n) (Fin n) R) (J : Finset (Fin n))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) R) i j)
    (i : Fin n) {j : Fin n} (hj : j ∉ J) :
    (A * U) i j = A i j := by
  simp only [Matrix.mul_apply]
  calc
    (∑ k : Fin n, A i k * U k j)
        = ∑ k : Fin n, A i k * (if k = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hU_compl k j hj, Matrix.one_apply]
    _ = A i j := by simp

/-- Change-of-basis determinant bound when complement columns of `U` are identity columns:
the entry bound `M` is needed only on `A` itself outside `J`. -/
theorem abs_det_mul_le_of_compl_eq_one {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hA_Jc : ∀ i, ∀ j ∉ J, |A i j| ≤ M) :
    |A.det| * L ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) := by
  refine abs_det_mul_le_of_mul_col_bounds A U J hU hAU_J fun i j hj => ?_
  rw [mul_apply_eq_of_compl_eq_one A U J hU_compl i hj]
  exact hA_Jc i j hj

/-- Monotonicity of `ε ^ m * M ^ (n - m)` in `m` when `0 ≤ ε ≤ M` and `k ≤ m ≤ n`,
valid including `ε = 0`, `M = 0`, and zero exponents. -/
theorem pow_mul_pow_sub_le_of_le {ε M : ℝ} (hε : 0 ≤ ε) (hεM : ε ≤ M)
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    ε ^ m * M ^ (n - m) ≤ ε ^ k * M ^ (n - k) := by
  have hM : 0 ≤ M := le_trans hε hεM
  have hm : ε ^ m = ε ^ k * ε ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  have hsub : M ^ (n - k) = M ^ (n - m) * M ^ (m - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : ε ^ (m - k) ≤ M ^ (m - k) := pow_le_pow_left₀ hε hεM (m - k)
  calc
    ε ^ m * M ^ (n - m)
        = ε ^ k * ε ^ (m - k) * M ^ (n - m) := by rw [hm]
    _ ≤ ε ^ k * M ^ (m - k) * M ^ (n - m) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (pow_nonneg hε k)) (pow_nonneg hM _)
    _ = ε ^ k * (M ^ (n - m) * M ^ (m - k)) := by ring
    _ = ε ^ k * M ^ (n - k) := by rw [← hsub]

/-- Impossibility of `k` or more thin columns once `n! * ε ^ k * M ^ (n - k) < |A.det| * L`. -/
theorem card_lt_of_bound_lt {n k : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) {L ε M : ℝ}
    (hε : 0 ≤ ε) (hεM : ε ≤ M)
    (hU : L ≤ |U.det|)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hAU_Jc : ∀ i, ∀ j ∉ J, |(A * U) i j| ≤ M)
    (hsmall : (Nat.factorial n : ℝ) * ε ^ k * M ^ (n - k) < |A.det| * L) :
    J.card < k := by
  by_contra hnot
  have hkJ : k ≤ J.card := Nat.le_of_not_lt hnot
  have hJn : J.card ≤ n := by simpa using J.card_le_univ
  have hle1 : |A.det| * L ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) :=
    abs_det_mul_le_of_mul_col_bounds A U J hU hAU_J hAU_Jc
  have hmono : ε ^ J.card * M ^ (n - J.card) ≤ ε ^ k * M ^ (n - k) :=
    pow_mul_pow_sub_le_of_le hε hεM hkJ hJn
  have hle2 :
      (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) ≤
        (Nat.factorial n : ℝ) * ε ^ k * M ^ (n - k) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  exact not_lt_of_ge (hle1.trans hle2) hsmall

/-- Block-triangular reduction: if complement columns (`j ∉ J`) of `U` are identity columns, then
`U.det` equals the determinant of the `J × J` principal submatrix of `U`. -/
theorem det_eq_submatrix_det_of_compl_eq_one {n : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin n) (Fin n) R) (J : Finset (Fin n))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) R) i j) :
    U.det = (U.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det := by
  classical
  let e : {i // i ∈ J} ⊕ {i // i ∉ J} ≃ Fin n := Equiv.sumCompl (· ∈ J)
  have hreindex : (U.submatrix e e).det = U.det :=
    Matrix.det_submatrix_equiv_self e U
  have hblock :
      U.submatrix e e =
        Matrix.fromBlocks
          (U.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val)
          0
          (U.submatrix (Subtype.val : {i // i ∉ J} → Fin n) Subtype.val)
          1 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp [e]
      | inr j =>
        have hne : i.1 ≠ j.1 := fun h => j.2 (h ▸ i.2)
        simp [e, hU_compl i.1 j.1 j.2, hne]
    | inr i =>
      cases b with
      | inl j =>
        simp [e]
      | inr j =>
        have hiff : (i.1 = j.1) ↔ (i = j) := Subtype.ext_iff.symm
        simp [e, hU_compl i.1 j.1 j.2, Matrix.one_apply, hiff]
  rw [← hreindex, hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Scaled-integer selected columns determinant formula: if columns `j ∈ J` satisfy
`U i j = w i * (c i j : ℝ)` with integer `c i j` and complement columns `j ∉ J` are identity
columns, then `U.det = (∏ i ∈ J, w i) * ((c.submatrix Subtype.val Subtype.val).det : ℝ)`. -/
theorem det_eq_prod_mul_int_submatrix_det {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    U.det =
      (∏ i ∈ J, w i) *
        ((c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det : ℝ) := by
  rw [det_eq_submatrix_det_of_compl_eq_one U J hU_compl]
  have hsub :
      U.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val =
        Matrix.diagonal (fun i : {i // i ∈ J} => w i.1) *
          (Int.castRingHom ℝ).mapMatrix
            (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val) := by
    ext i j
    simp [Matrix.diagonal_mul, hU_J i.1 j.1 j.2]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
  have hprod : (∏ i : {i // i ∈ J}, w i.1) = ∏ i ∈ J, w i :=
    Finset.prod_coe_sort J w
  rw [hprod]
  rfl

/-- Coordinate-relabeled form of `det_eq_prod_mul_int_submatrix_det` indexed by `Fin J.card` via
any bijection `e : Fin J.card ≃ {i // i ∈ J}`. -/
theorem det_eq_prod_mul_reindex_int_det {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin J.card ≃ {i // i ∈ J})
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j) :
    U.det =
      (∏ i ∈ J, w i) *
        ((c.submatrix (fun a => (e a).1) (fun b => (e b).1)).det : ℝ) := by
  rw [det_eq_prod_mul_int_submatrix_det U J w c hU_J hU_compl]
  have hdet :
      (c.submatrix (fun a => (e a).1) (fun b => (e b).1)).det =
        (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det := by
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using
      Matrix.det_reindex_self e.symm
        (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val)
  rw [hdet]

/-- Lower bound `∏ i ∈ J, |w i| ≤ |U.det|` when the `J × J` integer minor is nonzero. -/
theorem prod_abs_le_abs_det_of_int_minor_ne_zero {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hminor : (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det ≠ 0) :
    (∏ i ∈ J, |w i|) ≤ |U.det| := by
  rw [det_eq_prod_mul_int_submatrix_det U J w c hU_J hU_compl, abs_mul, Finset.abs_prod]
  have h1_int : (1 : ℤ) ≤ |(c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det| :=
    Int.one_le_abs hminor
  have h1 : (1 : ℝ) ≤ |((c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det : ℝ)| := by
    exact_mod_cast h1_int
  calc
    (∏ i ∈ J, |w i|) = (∏ i ∈ J, |w i|) * 1 := (mul_one _).symm
    _ ≤ (∏ i ∈ J, |w i|) *
          |((c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det : ℝ)| :=
        mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ => abs_nonneg _)

/-- Lower bound `∏ i ∈ J, |w i| ≤ |U.det|` whenever `U.det ≠ 0` (signs of `w` and the integer
minor handled without extra positivity hypotheses). -/
theorem prod_abs_le_abs_det_of_det_ne_zero {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hdet : U.det ≠ 0) :
    (∏ i ∈ J, |w i|) ≤ |U.det| := by
  have hminor : (c.submatrix (Subtype.val : {i // i ∈ J} → Fin n) Subtype.val).det ≠ 0 := by
    intro h0
    apply hdet
    rw [det_eq_prod_mul_int_submatrix_det U J w c hU_J hU_compl, h0, Int.cast_zero, mul_zero]
  exact prod_abs_le_abs_det_of_int_minor_ne_zero U J w c hU_J hU_compl hminor

/-- Combined determinant inequality for scaled-integer selected columns and identity complement
columns: `|A.det| * (∏ i ∈ J, |w i|) ≤ n! * ε ^ J.card * M ^ (n - J.card)`. -/
theorem abs_det_mul_prod_abs_le_of_scaled_int_cols {n : ℕ}
    (A U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ) {ε M : ℝ}
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hdet : U.det ≠ 0)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hA_Jc : ∀ i, ∀ j ∉ J, |A i j| ≤ M) :
    |A.det| * (∏ i ∈ J, |w i|) ≤ (Nat.factorial n : ℝ) * ε ^ J.card * M ^ (n - J.card) :=
  abs_det_mul_le_of_compl_eq_one A U J hU_compl
    (prod_abs_le_abs_det_of_det_ne_zero U J w c hU_J hU_compl hdet) hAU_J hA_Jc

/-- Combined impossibility bound for scaled-integer selected columns: if `0 ≤ ε ≤ M` and
`n! * ε ^ k * M ^ (n - k) < |A.det| * (∏ i ∈ J, |w i|)`, then `J.card < k`. -/
theorem card_lt_of_scaled_int_cols_bound_lt {n k : ℕ}
    (A U : Matrix (Fin n) (Fin n) ℝ) (J : Finset (Fin n))
    (w : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℤ) {ε M : ℝ}
    (hε : 0 ≤ ε) (hεM : ε ≤ M)
    (hU_J : ∀ i, ∀ j ∈ J, U i j = w i * (c i j : ℝ))
    (hU_compl : ∀ i, ∀ j ∉ J, U i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hdet : U.det ≠ 0)
    (hAU_J : ∀ i, ∀ j ∈ J, |(A * U) i j| ≤ ε)
    (hA_Jc : ∀ i, ∀ j ∉ J, |A i j| ≤ M)
    (hsmall : (Nat.factorial n : ℝ) * ε ^ k * M ^ (n - k) < |A.det| * (∏ i ∈ J, |w i|)) :
    J.card < k := by
  refine card_lt_of_bound_lt A U J hε hεM
    (prod_abs_le_abs_det_of_det_ne_zero U J w c hU_J hU_compl hdet) hAU_J ?_ hsmall
  intro i j hj
  rw [mul_apply_eq_of_compl_eq_one A U J hU_compl i hj]
  exact hA_Jc i j hj

end ThinColumns

end UnitThinColumns

-- ===== CrossGroups.lean =====
/-!
# Finite algebra for cross-group extraction and Markov pruning

This self-contained module formalizes the finite algebraic steps of `sprint/opposite_two.md` §1:

1. **Weight-doubling crossing bound.** Starting from unit weights on a finite family `H` of tests,
   doubling the weight of every test crossed at step `j : Fin J` preserves the bound
   `totalWeight H cross J ≤ H.card * (1 + α) ^ J` whenever each step's crossed weight is at most
   an `α`-fraction of the current total weight. Consequently,
   `2 ^ numberCrossings cross h ≤ H.card * (1 + α) ^ J` for every `h ∈ H`, and
   `2 ^ unionCrossings ≤ (H.card * (1 + α) ^ J) ^ 2` for any pair of tests in `H`.
2. **Simultaneous choice of two groups.** Given two nonempty finite index families of groups
   `GX`, `GY`, finite nonempty slot sets per group (or separate finite nonempty slot types
   `SX`, `SY`), and a finite tape family `Ω` (weighted or uniform), if every test indexed by an
   ordered pair of slots in an opposite group and a tape crosses with probability at most `δX`
   (resp. `δY`) over the own group family, then there exists a pair `(gx, gy)` whose sum of
   expected bad-pair fractions across both directions is at most `δX + δY` (in particular `2 * δ`
   when `δX = δY = δ`).
3. **Markov pruning and public reference-list selection.** Any finite set `S` whose nonnegative
   failure probabilities have mean at most `δ / 2` contains a subset `S' ⊆ S` of size at least
   `S.card / 2` (in fact `S.card ≤ 2 * S'.card`) on which every element has failure probability
   at most `δ`. Combined with averaging over a finite nonempty family of candidate lists `L` and
   the union bound over a random `T`-tuple of slots, this yields a fixed reference list and a
   retained half-size subset with per-symbol tape failure probability at most `δ`.
-/

noncomputable section UnitCrossGroups

namespace CrossGroups

open Finset

/-! ### Part 1: Weight-doubling crossing bound -/

/-- Number of steps strictly before `t` at which test `h` is crossed. -/
def prefixCrossings {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) : ℕ :=
  (Finset.univ.filter fun i : Fin J => i.val < t ∧ cross i h).card

/-- Total number of steps `j : Fin J` at which test `h` is crossed. -/
def numberCrossings {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (h : ι) : ℕ :=
  (Finset.univ.filter fun i : Fin J => cross i h).card

/-- Current doubled weight of test `h` after the first `t` steps. -/
def testWeight {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) : ℝ :=
  (2 : ℝ) ^ prefixCrossings cross t h

/-- Total weight across a finite test family `H` after the first `t` steps. -/
def totalWeight {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) : ℝ :=
  ∑ h ∈ H, testWeight cross t h

lemma testWeight_pos {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) :
    0 < testWeight cross t h :=
  pow_pos (by norm_num : (0 : ℝ) < 2) _

lemma testWeight_nonneg {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (t : ℕ) (h : ι) :
    0 ≤ testWeight cross t h :=
  le_of_lt (testWeight_pos cross t h)

lemma prefixCrossings_zero {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (h : ι) :
    prefixCrossings cross 0 h = 0 := by
  simp [prefixCrossings]

lemma prefixCrossings_eq_numberCrossings {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] (h : ι) :
    prefixCrossings cross J h = numberCrossings cross h := by
  unfold prefixCrossings numberCrossings
  congr 1
  ext i
  simp

lemma prefixCrossings_succ {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {t : ℕ} (ht : t < J) (h : ι) :
    prefixCrossings cross (t + 1) h =
      prefixCrossings cross t h + if cross ⟨t, ht⟩ h then 1 else 0 := by
  unfold prefixCrossings
  set s : Finset (Fin J) := Finset.univ.filter fun i : Fin J => i.val < t ∧ cross i h
  set s' : Finset (Fin J) := Finset.univ.filter fun i : Fin J => i.val < t + 1 ∧ cross i h
  by_cases hc : cross ⟨t, ht⟩ h
  · have hmem : (⟨t, ht⟩ : Fin J) ∉ s := by
      simp [s]
    have hset : s' = insert ⟨t, ht⟩ s := by
      ext i
      simp only [s', s, mem_insert, mem_filter, mem_univ, true_and, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hle, hci⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inr ⟨hlt, hci⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hci⟩)
        · exact ⟨le_rfl, hc⟩
        · exact ⟨le_of_lt hlt, hci⟩
    rw [hset, card_insert_of_notMem hmem, if_pos hc]
  · have hset : s' = s := by
      ext i
      simp only [s', s, mem_filter, mem_univ, true_and, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hle, hci⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact ⟨hlt, hci⟩
        · exfalso
          have hi : i = ⟨t, ht⟩ := Fin.ext heq
          subst hi
          exact hc hci
      · rintro ⟨hlt, hci⟩
        exact ⟨le_of_lt hlt, hci⟩
    rw [hset, if_neg hc, add_zero]

lemma testWeight_succ {J : ℕ} {ι : Type*} (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {t : ℕ} (ht : t < J) (h : ι) :
    testWeight cross (t + 1) h =
      testWeight cross t h + if cross ⟨t, ht⟩ h then testWeight cross t h else 0 := by
  unfold testWeight
  rw [prefixCrossings_succ cross ht h]
  by_cases hc : cross ⟨t, ht⟩ h
  · rw [if_pos hc, if_pos hc, pow_succ]
    ring
  · rw [if_neg hc, if_neg hc, add_zero, add_zero]

lemma totalWeight_zero {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] :
    totalWeight H cross 0 = (H.card : ℝ) := by
  simp [totalWeight, testWeight, prefixCrossings_zero]

lemma totalWeight_succ {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {t : ℕ} (ht : t < J) :
    totalWeight H cross (t + 1) =
      totalWeight H cross t + ∑ h ∈ H.filter (cross ⟨t, ht⟩), testWeight cross t h := by
  unfold totalWeight
  calc
    ∑ h ∈ H, testWeight cross (t + 1) h
      = ∑ h ∈ H, (testWeight cross t h +
          if cross ⟨t, ht⟩ h then testWeight cross t h else 0) := by
            refine Finset.sum_congr rfl fun h _ => testWeight_succ cross ht h
    _ = (∑ h ∈ H, testWeight cross t h) +
          ∑ h ∈ H, (if cross ⟨t, ht⟩ h then testWeight cross t h else 0) :=
            Finset.sum_add_distrib
    _ = (∑ h ∈ H, testWeight cross t h) +
          ∑ h ∈ H.filter (cross ⟨t, ht⟩), testWeight cross t h := by
            rw [Finset.sum_filter]

/-- If at each step `j : Fin J` the crossed tests in `H` carry at most an `α`-fraction of the
current total weight, then after `t ≤ J` steps the total weight is at most `H.card * (1 + α) ^ t`. -/
theorem totalWeight_le_step {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val) :
    ∀ t : ℕ, t ≤ J → totalWeight H cross t ≤ (H.card : ℝ) * (1 + α) ^ t := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [totalWeight_zero, pow_zero, mul_one]
  | succ t ih =>
      intro htJ
      have ht : t < J := Nat.lt_of_succ_le htJ
      rcases H.eq_empty_or_nonempty with rfl | hH
      · simp [totalWeight]
      · have hWpos : 0 < totalWeight H cross t := by
          unfold totalWeight
          exact Finset.sum_pos (fun h _ => testWeight_pos cross t h) hH
        have hcross_nonneg : 0 ≤ ∑ h ∈ H.filter (cross ⟨t, ht⟩), testWeight cross t h :=
          Finset.sum_nonneg fun h _ => testWeight_nonneg cross t h
        have hαW : 0 ≤ α * totalWeight H cross t :=
          le_trans hcross_nonneg (hstep ⟨t, ht⟩)
        have hα_nonneg : 0 ≤ α := nonneg_of_mul_nonneg_left hαW hWpos
        have h1α_nonneg : 0 ≤ 1 + α := by linarith
        have hrec : totalWeight H cross (t + 1) ≤ (1 + α) * totalWeight H cross t := by
          rw [totalWeight_succ H cross ht]
          have hs := hstep ⟨t, ht⟩
          dsimp at hs
          linarith
        calc
          totalWeight H cross (t + 1)
            ≤ (1 + α) * totalWeight H cross t := hrec
          _ ≤ (1 + α) * ((H.card : ℝ) * (1 + α) ^ t) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt ht)) h1α_nonneg
          _ = (H.card : ℝ) * (1 + α) ^ (t + 1) := by
              rw [pow_succ]
              ring

/-- After `J` weight-doubling steps, the total weight over `H` is at most `H.card * (1 + α) ^ J`. -/
theorem totalWeight_le {J : ℕ} {ι : Type*} (H : Finset ι) (cross : Fin J → ι → Prop)
    [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val) :
    totalWeight H cross J ≤ (H.card : ℝ) * (1 + α) ^ J :=
  totalWeight_le_step H cross hstep J le_rfl

/-- Weight-doubling crossing bound: if at each step `j : Fin J` the crossed tests in `H` have at
most an `α`-fraction of the current doubled weight, then every test `h ∈ H` satisfies
`2 ^ numberCrossings cross h ≤ H.card * (1 + α) ^ J`. -/
theorem two_pow_numberCrossings_le {J : ℕ} {ι : Type*} (H : Finset ι)
    (cross : Fin J → ι → Prop) [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val)
    {h : ι} (hh : h ∈ H) :
    (2 : ℝ) ^ numberCrossings cross h ≤ (H.card : ℝ) * (1 + α) ^ J := by
  have hsingle : (2 : ℝ) ^ numberCrossings cross h ≤ totalWeight H cross J := by
    rw [← prefixCrossings_eq_numberCrossings cross h]
    exact Finset.single_le_sum (fun h' _ => testWeight_nonneg cross J h') hh
  exact le_trans hsingle (totalWeight_le H cross hstep)

/-- Pairwise union corollary for two perturbed tests `h₁, h₂ ∈ H`: the number of steps where either
test crosses satisfies `2 ^ card ≤ (H.card * (1 + α) ^ J) ^ 2`. -/
theorem two_pow_pairUnionCrossings_le {J : ℕ} {ι : Type*} (H : Finset ι)
    (cross : Fin J → ι → Prop) [∀ j h, Decidable (cross j h)] {α : ℝ}
    (hstep : ∀ j : Fin J,
      ∑ h ∈ H.filter (cross j), testWeight cross j.val h ≤
        α * totalWeight H cross j.val)
    {h₁ h₂ : ι} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    (2 : ℝ) ^ (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card ≤
      ((H.card : ℝ) * (1 + α) ^ J) ^ 2 := by
  have hsub :
      (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂) ⊆
        (Finset.univ.filter fun j : Fin J => cross j h₁) ∪
          (Finset.univ.filter fun j : Fin J => cross j h₂) := by
    intro j hj
    simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    exact hj
  have hcard :
      (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card ≤
        numberCrossings cross h₁ + numberCrossings cross h₂ := by
    calc
      (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card
        ≤ ((Finset.univ.filter fun j : Fin J => cross j h₁) ∪
            (Finset.univ.filter fun j : Fin J => cross j h₂)).card :=
            Finset.card_le_card hsub
      _ ≤ numberCrossings cross h₁ + numberCrossings cross h₂ :=
            Finset.card_union_le _ _
  have h1 := two_pow_numberCrossings_le H cross hstep hh₁
  have h2 := two_pow_numberCrossings_le H cross hstep hh₂
  have h1_nonneg : 0 ≤ (2 : ℝ) ^ numberCrossings cross h₁ :=
    pow_nonneg (by norm_num) _
  have h2_pow_nonneg : 0 ≤ (2 : ℝ) ^ numberCrossings cross h₂ :=
    pow_nonneg (by norm_num) _
  have h2_nonneg : 0 ≤ (H.card : ℝ) * (1 + α) ^ J := le_trans h1_nonneg h1
  calc
    (2 : ℝ) ^ (Finset.univ.filter fun j : Fin J => cross j h₁ ∨ cross j h₂).card
      ≤ (2 : ℝ) ^ (numberCrossings cross h₁ + numberCrossings cross h₂) :=
          pow_le_pow_right₀ (by norm_num) hcard
    _ = (2 : ℝ) ^ numberCrossings cross h₁ * (2 : ℝ) ^ numberCrossings cross h₂ :=
          pow_add _ _ _
    _ ≤ ((H.card : ℝ) * (1 + α) ^ J) * ((H.card : ℝ) * (1 + α) ^ J) :=
          mul_le_mul h1 h2 h2_pow_nonneg h2_nonneg
    _ = ((H.card : ℝ) * (1 + α) ^ J) ^ 2 := by ring

/-! ### Part 2: Finite averaging and simultaneous choice of two groups -/

/-- Finite averaging principle: on a nonempty finite set `S`, some element is at most the mean. -/
theorem exists_le_avg {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) {B : ℝ}
    (havg : (∑ i ∈ S, f i) / (S.card : ℝ) ≤ B) :
    ∃ i ∈ S, f i ≤ B := by
  by_contra h
  push_neg at h
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_le : ∑ i ∈ S, f i ≤ B * (S.card : ℝ) := (div_le_iff₀ hcard_pos).mp havg
  have hsum_lt : (S.card : ℝ) * B < ∑ i ∈ S, f i := by
    calc
      (S.card : ℝ) * B = ∑ _i ∈ S, B := by simp [nsmul_eq_mul]
      _ < ∑ i ∈ S, f i := Finset.sum_lt_sum_of_nonempty hS h
  linarith

/-- Finite averaging principle over a nonempty `Fintype`. -/
theorem exists_le_fintype_avg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) {B : ℝ}
    (havg : (∑ i : ι, f i) / (Fintype.card ι : ℝ) ≤ B) :
    ∃ i : ι, f i ≤ B := by
  have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have havg' : (∑ i ∈ (Finset.univ : Finset ι), f i) /
      ((Finset.univ : Finset ι).card : ℝ) ≤ B := by
    simpa using havg
  rcases exists_le_avg Finset.univ huniv f havg' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Uniform probability of a decidable event over a finite type `ι`. -/
def eventProb {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card ι : ℝ)

lemma eventProb_eq_sum_div {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    eventProb P = (∑ i : ι, if P i then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) := by
  simp [eventProb, Finset.sum_boole]

/-- Fraction of ordered pairs `(a, b) ∈ S × S` satisfying `P a b`. -/
def badPairFrac {γ : Type*} (S : Finset γ) (P : γ → γ → Prop)
    [∀ a b, Decidable (P a b)] : ℝ :=
  (∑ a ∈ S, ∑ b ∈ S, if P a b then (1 : ℝ) else 0) / ((S.card : ℝ) * (S.card : ℝ))

lemma badPairFrac_nonneg {γ : Type*} (S : Finset γ) (P : γ → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    0 ≤ badPairFrac S P := by
  unfold badPairFrac
  refine div_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs <;> norm_num

/-- Expected bad-pair fraction over a finite tape space `Ω` with probability weights `w`. -/
def weightedExpectedBadFrac {γ Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] : ℝ :=
  ∑ ω : Ω, w ω * badPairFrac S (fun a b => bad a b ω)

lemma weightedExpectedBadFrac_nonneg {γ Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] :
    0 ≤ weightedExpectedBadFrac w S bad :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (badPairFrac_nonneg S _)

/-- Uniform expected bad-pair fraction over a finite tape family `Ω`. -/
def expectedBadFrac {γ Ω : Type*} [Fintype Ω]
    (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] : ℝ :=
  (∑ ω : Ω, badPairFrac S (fun a b => bad a b ω)) / (Fintype.card Ω : ℝ)

lemma expectedBadFrac_nonneg {γ Ω : Type*} [Fintype Ω]
    (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] :
    0 ≤ expectedBadFrac S bad :=
  div_nonneg (Finset.sum_nonneg fun _ω _ => badPairFrac_nonneg S _) (Nat.cast_nonneg _)

lemma expectedBadFrac_eq_weighted {γ Ω : Type*} [Fintype Ω]
    (S : Finset γ) (bad : γ → γ → Ω → Prop)
    [∀ a b ω, Decidable (bad a b ω)] :
    expectedBadFrac S bad =
      weightedExpectedBadFrac (fun _ => (Fintype.card Ω : ℝ)⁻¹) S bad := by
  unfold expectedBadFrac weightedExpectedBadFrac
  rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]

/-- One-directional conditional averaging: for a fixed opposite slot set `S` and weighted tape
space `Ω`, if each test `(a, b, ω)` has crossing probability at most `δ` over `G`, then the mean
over `g : G` of the expected bad-pair fraction is at most `δ`. -/
theorem avg_weightedExpectedBadFrac_le {G γ Ω : Type*} [Fintype G] [Nonempty G] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (S : Finset γ) (hS : S.Nonempty)
    (bad : G → γ → γ → Ω → Prop) [∀ g a b ω, Decidable (bad g a b ω)] {δ : ℝ}
    (hbad : ∀ a ∈ S, ∀ b ∈ S, ∀ ω : Ω, eventProb (fun g : G => bad g a b ω) ≤ δ) :
    (∑ g : G, weightedExpectedBadFrac w S (bad g)) / (Fintype.card G : ℝ) ≤ δ := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) * (S.card : ℝ) := by
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    exact mul_pos hpos hpos
  have hswap :
      (∑ g : G, weightedExpectedBadFrac w S (bad g)) / (Fintype.card G : ℝ) =
        ∑ ω : Ω, w ω *
          ((∑ a ∈ S, ∑ b ∈ S, eventProb (fun g : G => bad g a b ω)) /
            ((S.card : ℝ) * (S.card : ℝ))) := by
    unfold weightedExpectedBadFrac badPairFrac
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [← Finset.sum_div, div_div, mul_comm ((S.card : ℝ) * (S.card : ℝ)), ← div_div]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [eventProb_eq_sum_div]
  rw [hswap]
  calc
    ∑ ω : Ω, w ω *
        ((∑ a ∈ S, ∑ b ∈ S, eventProb (fun g : G => bad g a b ω)) /
          ((S.card : ℝ) * (S.card : ℝ)))
      ≤ ∑ ω : Ω, w ω * δ := by
          refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
          rw [div_le_iff₀ hSpos]
          calc
            ∑ a ∈ S, ∑ b ∈ S, eventProb (fun g : G => bad g a b ω)
              ≤ ∑ _a ∈ S, ∑ _b ∈ S, δ :=
                  Finset.sum_le_sum fun a ha =>
                    Finset.sum_le_sum fun b hb => hbad a ha b hb ω
            _ = δ * ((S.card : ℝ) * (S.card : ℝ)) := by
                  simp [nsmul_eq_mul]
                  ring
    _ = (∑ ω : Ω, w ω) * δ := by rw [← Finset.sum_mul]
    _ = δ := by rw [hsum, one_mul]

/-- Simultaneous choice of two groups across both directions (general weighted tapes and
group-dependent slot sets, with separate bounds `δX`, `δY`). -/
theorem exists_joint_good_groups_weighted
    {GX GY α β Ω : Type*} [Fintype GX] [Nonempty GX] [Fintype GY] [Nonempty GY] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (slotsX : GX → Finset α) (hX : ∀ gx, (slotsX gx).Nonempty)
    (slotsY : GY → Finset β) (hY : ∀ gy, (slotsY gy).Nonempty)
    (badX : GX → GY → β → β → Ω → Prop) [∀ gx gy y₁ y₂ ω, Decidable (badX gx gy y₁ y₂ ω)]
    (badY : GY → GX → α → α → Ω → Prop) [∀ gy gx x₁ x₂ ω, Decidable (badY gy gx x₁ x₂ ω)]
    {δX δY : ℝ}
    (hbadX : ∀ gy : GY, ∀ y₁ ∈ slotsY gy, ∀ y₂ ∈ slotsY gy, ∀ ω : Ω,
      eventProb (fun gx : GX => badX gx gy y₁ y₂ ω) ≤ δX)
    (hbadY : ∀ gx : GX, ∀ x₁ ∈ slotsX gx, ∀ x₂ ∈ slotsX gx, ∀ ω : Ω,
      eventProb (fun gy : GY => badY gy gx x₁ x₂ ω) ≤ δY) :
    ∃ gx : GX, ∃ gy : GY,
      weightedExpectedBadFrac w (slotsY gy) (badX gx gy) +
        weightedExpectedBadFrac w (slotsX gx) (badY gy gx) ≤ δX + δY := by
  have hGXpos : (0 : ℝ) < (Fintype.card GX : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hGYpos : (0 : ℝ) < (Fintype.card GY : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havgX :
      (∑ p : GX × GY, weightedExpectedBadFrac w (slotsY p.2) (badX p.1 p.2)) /
        (Fintype.card (GX × GY) : ℝ) ≤ δX := by
    rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← div_div, Finset.sum_div]
    rw [div_le_iff₀ hGYpos]
    calc
      ∑ gy : GY, (∑ gx : GX, weightedExpectedBadFrac w (slotsY gy) (badX gx gy)) /
          (Fintype.card GX : ℝ)
        ≤ ∑ _gy : GY, δX :=
            Finset.sum_le_sum fun gy _ =>
              avg_weightedExpectedBadFrac_le hw hsum (slotsY gy) (hY gy)
                (fun gx y₁ y₂ ω => badX gx gy y₁ y₂ ω) (hbadX gy)
      _ = δX * (Fintype.card GY : ℝ) := by
            simp [nsmul_eq_mul, mul_comm]
  have havgY :
      (∑ p : GX × GY, weightedExpectedBadFrac w (slotsX p.1) (badY p.2 p.1)) /
        (Fintype.card (GX × GY) : ℝ) ≤ δY := by
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm, ← div_div,
      Finset.sum_div]
    rw [div_le_iff₀ hGXpos]
    calc
      ∑ gx : GX, (∑ gy : GY, weightedExpectedBadFrac w (slotsX gx) (badY gy gx)) /
          (Fintype.card GY : ℝ)
        ≤ ∑ _gx : GX, δY :=
            Finset.sum_le_sum fun gx _ =>
              avg_weightedExpectedBadFrac_le hw hsum (slotsX gx) (hX gx)
                (fun gy x₁ x₂ ω => badY gy gx x₁ x₂ ω) (hbadY gx)
      _ = δY * (Fintype.card GX : ℝ) := by
            simp [nsmul_eq_mul, mul_comm]
  have havgSum :
      (∑ p : GX × GY,
          (weightedExpectedBadFrac w (slotsY p.2) (badX p.1 p.2) +
            weightedExpectedBadFrac w (slotsX p.1) (badY p.2 p.1))) /
        (Fintype.card (GX × GY) : ℝ) ≤ δX + δY := by
    rw [Finset.sum_add_distrib, add_div]
    exact add_le_add havgX havgY
  rcases exists_le_fintype_avg _ havgSum with ⟨⟨gx, gy⟩, hle⟩
  exact ⟨gx, gy, hle⟩

/-- Simultaneous choice of two groups across both directions over a uniform finite tape family `Ω`:
if every test specified by an ordered pair of slots in an opposite group and a tape has crossing
probability at most `δ` over the own group family, then some pair `(gx, gy)` jointly has sum of
expected bad-pair fractions across both directions at most `2 * δ` (hence each direction is at
most `2 * δ`). -/
theorem exists_joint_good_groups
    {GX GY α β Ω : Type*} [Fintype GX] [Nonempty GX] [Fintype GY] [Nonempty GY]
    [Fintype Ω] [Nonempty Ω]
    (slotsX : GX → Finset α) (hX : ∀ gx, (slotsX gx).Nonempty)
    (slotsY : GY → Finset β) (hY : ∀ gy, (slotsY gy).Nonempty)
    (badX : GX → GY → β → β → Ω → Prop) [∀ gx gy y₁ y₂ ω, Decidable (badX gx gy y₁ y₂ ω)]
    (badY : GY → GX → α → α → Ω → Prop) [∀ gy gx x₁ x₂ ω, Decidable (badY gy gx x₁ x₂ ω)]
    {δ : ℝ}
    (hbadX : ∀ gy : GY, ∀ y₁ ∈ slotsY gy, ∀ y₂ ∈ slotsY gy, ∀ ω : Ω,
      eventProb (fun gx : GX => badX gx gy y₁ y₂ ω) ≤ δ)
    (hbadY : ∀ gx : GX, ∀ x₁ ∈ slotsX gx, ∀ x₂ ∈ slotsX gx, ∀ ω : Ω,
      eventProb (fun gy : GY => badY gy gx x₁ x₂ ω) ≤ δ) :
    ∃ gx : GX, ∃ gy : GY,
      expectedBadFrac (slotsY gy) (badX gx gy) +
        expectedBadFrac (slotsX gx) (badY gy gx) ≤ 2 * δ := by
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ _ω : Ω, 0 ≤ (Fintype.card Ω : ℝ)⁻¹ := fun _ => inv_nonneg.mpr (le_of_lt hΩpos)
  have hsum : ∑ _ω : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by
    simp [nsmul_eq_mul, ne_of_gt hΩpos]
  rcases exists_joint_good_groups_weighted hw hsum slotsX hX slotsY hY badX badY hbadX hbadY with
    ⟨gx, gy, hle⟩
  refine ⟨gx, gy, ?_⟩
  rw [expectedBadFrac_eq_weighted, expectedBadFrac_eq_weighted]
  linarith

/-- Specialization of `exists_joint_good_groups` to two separate nonempty finite slot types
`SX` and `SY` (allowing separate group counts `|GX|, |GY|` and separate slot counts `|SX|, |SY|`). -/
theorem exists_joint_good_groups_slotTypes
    {GX GY SX SY Ω : Type*}
    [Fintype GX] [Nonempty GX] [Fintype GY] [Nonempty GY]
    [Fintype SX] [Nonempty SX] [Fintype SY] [Nonempty SY]
    [Fintype Ω] [Nonempty Ω]
    (badX : GX → GY → SY → SY → Ω → Prop) [∀ gx gy y₁ y₂ ω, Decidable (badX gx gy y₁ y₂ ω)]
    (badY : GY → GX → SX → SX → Ω → Prop) [∀ gy gx x₁ x₂ ω, Decidable (badY gy gx x₁ x₂ ω)]
    {δ : ℝ}
    (hbadX : ∀ gy : GY, ∀ y₁ y₂ : SY, ∀ ω : Ω,
      eventProb (fun gx : GX => badX gx gy y₁ y₂ ω) ≤ δ)
    (hbadY : ∀ gx : GX, ∀ x₁ x₂ : SX, ∀ ω : Ω,
      eventProb (fun gy : GY => badY gy gx x₁ x₂ ω) ≤ δ) :
    ∃ gx : GX, ∃ gy : GY,
      expectedBadFrac (Finset.univ : Finset SY) (badX gx gy) +
        expectedBadFrac (Finset.univ : Finset SX) (badY gy gx) ≤ 2 * δ ∧
      expectedBadFrac (Finset.univ : Finset SY) (badX gx gy) ≤ 2 * δ ∧
      expectedBadFrac (Finset.univ : Finset SX) (badY gy gx) ≤ 2 * δ := by
  rcases exists_joint_good_groups
      (slotsX := fun _ : GX => (Finset.univ : Finset SX))
      (hX := fun _ => Finset.univ_nonempty)
      (slotsY := fun _ : GY => (Finset.univ : Finset SY))
      (hY := fun _ => Finset.univ_nonempty)
      badX badY
      (fun gy y₁ _ y₂ _ ω => hbadX gy y₁ y₂ ω)
      (fun gx x₁ _ x₂ _ ω => hbadY gx x₁ x₂ ω) with
    ⟨gx, gy, hsum⟩
  have hXnn := expectedBadFrac_nonneg (Finset.univ : Finset SY) (badX gx gy)
  have hYnn := expectedBadFrac_nonneg (Finset.univ : Finset SX) (badY gy gx)
  exact ⟨gx, gy, hsum, by linarith, by linarith⟩

/-! ### Part 3: Markov pruning and public reference-list selection -/

/-- General finite Markov pruning: if nonnegative values `p` on a finite set `S` satisfy
`∑ y ∈ S, p y ≤ μ * S.card` and `c > 0`, then at most a `μ / c`-fraction exceeds `c`, so the
retained set `{y ∈ S | p y ≤ c}` has cardinality at least `(1 - μ / c) * S.card`. -/
theorem markov_prune_general {γ : Type*} (S : Finset γ) (p : γ → ℝ)
    (hp : ∀ y ∈ S, 0 ≤ p y) {μ c : ℝ} (hc : 0 < c)
    (hmean : ∑ y ∈ S, p y ≤ μ * (S.card : ℝ)) :
    (1 - μ / c) * (S.card : ℝ) ≤ ((S.filter fun y => p y ≤ c).card : ℝ) := by
  have hbad_bound : c * ((S.filter fun y => ¬ p y ≤ c).card : ℝ) ≤ ∑ y ∈ S, p y := by
    calc
      c * ((S.filter fun y => ¬ p y ≤ c).card : ℝ)
        = ∑ _y ∈ S.filter (fun y => ¬ p y ≤ c), c := by
            simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ S.filter (fun y => ¬ p y ≤ c), p y := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hlt : c < p y := lt_of_not_ge (Finset.mem_filter.mp hy).2
            exact le_of_lt hlt
      _ ≤ ∑ y ∈ S, p y :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun y hy _ => hp y hy
  have hbad_div : ((S.filter fun y => ¬ p y ≤ c).card : ℝ) ≤ (μ / c) * (S.card : ℝ) := by
    have h1 : c * ((S.filter fun y => ¬ p y ≤ c).card : ℝ) ≤ μ * (S.card : ℝ) :=
      le_trans hbad_bound hmean
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hpart :
      ((S.filter fun y => p y ≤ c).card : ℝ) +
        ((S.filter fun y => ¬ p y ≤ c).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun y => p y ≤ c)
  linarith

/-- Half-size Markov pruning (`c = δ`, mean `≤ δ / 2`, valid for all `δ ≥ 0`): discarding elements
with `p y > δ` retains a subset `S' ⊆ S` with `S.card ≤ 2 * S'.card` (hence `|S'| ≥ |S| / 2`). -/
theorem markov_prune_half {γ : Type*} (S : Finset γ) (p : γ → ℝ)
    (hp : ∀ y ∈ S, 0 ≤ p y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmean : ∑ y ∈ S, p y ≤ (δ / 2) * (S.card : ℝ)) :
    S.card ≤ 2 * (S.filter fun y => p y ≤ δ).card := by
  rcases lt_or_eq_of_le hδ with hδpos | rfl
  · have hreal := markov_prune_general S p hp hδpos hmean
    have hhalf : (1 - (δ / 2) / δ) = (1 / 2 : ℝ) := by
      have hne : δ ≠ 0 := ne_of_gt hδpos
      rw [div_div, mul_comm (2 : ℝ) δ, ← div_div, div_self hne]
      norm_num
    rw [hhalf] at hreal
    have h2 : (S.card : ℝ) ≤ (2 * (S.filter fun y => p y ≤ δ).card : ℝ) := by linarith
    exact_mod_cast h2
  · have hsum_zero : ∑ y ∈ S, p y = 0 := by
      have hle : ∑ y ∈ S, p y ≤ 0 := by simpa using hmean
      have hge : 0 ≤ ∑ y ∈ S, p y := Finset.sum_nonneg hp
      linarith
    have hall : ∀ y ∈ S, p y ≤ 0 := by
      intro y hy
      have hzero : p y = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hsum_zero y hy
      linarith
    have hfilt : (S.filter fun y => p y ≤ 0) = S := Finset.filter_true_of_mem hall
    rw [hfilt]
    omega

/-- Tape failure probability of an event `fail ℓ y ω` under tape weights `w`. -/
def tapeFailProb {L γ Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)] (ℓ : L) (y : γ) : ℝ :=
  ∑ ω : Ω, if fail ℓ y ω then w ω else 0

lemma tapeFailProb_nonneg {L γ Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)] (ℓ : L) (y : γ) :
    0 ≤ tapeFailProb w fail ℓ y := by
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact hw ω
  · exact le_rfl

/-- List-averaging plus Markov pruning (weighted tapes): if the average failure probability over
lists `ℓ : L`, symbols `y ∈ S`, and tapes `ω : Ω` is at most `δ / 2`, then there exist a fixed
list `ℓ : L` and a subset `S' ⊆ S` with `S.card ≤ 2 * S'.card` such that every `y ∈ S'` fails with
tape probability at most `δ`. -/
theorem exists_list_and_pruned_subset_weighted
    {L γ Ω : Type*} [Fintype L] [Nonempty L] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset γ) (hS : S.Nonempty)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : (∑ ℓ : L, (∑ y ∈ S, tapeFailProb w fail ℓ y) / (S.card : ℝ)) /
      (Fintype.card L : ℝ) ≤ δ / 2) :
    ∃ ℓ : L, ∃ S' ⊆ S,
      S.card ≤ 2 * S'.card ∧
      ∀ y ∈ S', tapeFailProb w fail ℓ y ≤ δ := by
  rcases exists_le_fintype_avg _ havg with ⟨ℓ, hℓ⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ y ∈ S, tapeFailProb w fail ℓ y ≤ (δ / 2) * (S.card : ℝ) :=
    (div_le_iff₀ hSpos).mp hℓ
  refine ⟨ℓ, S.filter (fun y => tapeFailProb w fail ℓ y ≤ δ),
    Finset.filter_subset _ S, ?_, ?_⟩
  · exact markov_prune_half S (tapeFailProb w fail ℓ)
      (fun y _ => tapeFailProb_nonneg hw fail ℓ y) hδ hsum
  · intro y hy
    exact (Finset.mem_filter.mp hy).2

/-- Uniform-tape specialization of `exists_list_and_pruned_subset_weighted`. -/
theorem exists_list_and_pruned_subset
    {L γ Ω : Type*} [Fintype L] [Nonempty L] [Fintype Ω] [Nonempty Ω]
    (S : Finset γ) (hS : S.Nonempty)
    (fail : L → γ → Ω → Prop) [∀ ℓ y ω, Decidable (fail ℓ y ω)]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : (∑ ℓ : L, (∑ y ∈ S, eventProb (fun ω : Ω => fail ℓ y ω)) / (S.card : ℝ)) /
      (Fintype.card L : ℝ) ≤ δ / 2) :
    ∃ ℓ : L, ∃ S' ⊆ S,
      S.card ≤ 2 * S'.card ∧
      ∀ y ∈ S', eventProb (fun ω : Ω => fail ℓ y ω) ≤ δ := by
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ _ω : Ω, 0 ≤ (Fintype.card Ω : ℝ)⁻¹ := fun _ => inv_nonneg.mpr (le_of_lt hΩpos)
  have hprob : ∀ ℓ y,
      tapeFailProb (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) fail ℓ y =
        eventProb (fun ω : Ω => fail ℓ y ω) := by
    intro ℓ y
    unfold tapeFailProb
    rw [eventProb_eq_sum_div, div_eq_mul_inv, mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  have havg' :
      (∑ ℓ : L, (∑ y ∈ S, tapeFailProb (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) fail ℓ y) /
        (S.card : ℝ)) / (Fintype.card L : ℝ) ≤ δ / 2 := by
    simpa only [hprob] using havg
  rcases exists_list_and_pruned_subset_weighted hw S hS fail hδ havg' with
    ⟨ℓ, S', hsub, hcard, hbound⟩
  refine ⟨ℓ, S', hsub, hcard, fun y hy => ?_⟩
  simpa only [hprob] using hbound y hy

/-- Splitting a tuple `Fin T → SY` at coordinate `i` into its `i`-th entry and the remaining
coordinates. -/
private def splitTuple {T : ℕ} {SY : Type*} (i : Fin T) :
    (Fin T → SY) ≃ SY × ({j : Fin T // j ≠ i} → SY) where
  toFun ℓ := (ℓ i, fun j => ℓ j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv ℓ := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j
      simp [j.2]

/-- Uniform average of a coordinate evaluation `f (ℓ i)` over `ℓ : Fin T → SY` equals the uniform
average of `f` over `SY`. -/
lemma avg_tuple_coord {T : ℕ} {SY : Type*} [Fintype SY] [Nonempty SY]
    (i : Fin T) (f : SY → ℝ) :
    (∑ ℓ : Fin T → SY, f (ℓ i)) / (Fintype.card (Fin T → SY) : ℝ) =
      (∑ s : SY, f s) / (Fintype.card SY : ℝ) := by
  let e := splitTuple (SY := SY) i
  have hsum : ∑ ℓ : Fin T → SY, f (ℓ i) =
      (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) * ∑ s : SY, f s := by
    calc
      ∑ ℓ : Fin T → SY, f (ℓ i)
        = ∑ p : SY × ({j : Fin T // j ≠ i} → SY), f p.1 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ s : SY, ∑ _r : {j : Fin T // j ≠ i} → SY, f s := Fintype.sum_prod_type _
      _ = ∑ s : SY, (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) * f s := by
            simp [nsmul_eq_mul]
      _ = (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) * ∑ s : SY, f s := by
            rw [Finset.mul_sum]
  have hcard : (Fintype.card (Fin T → SY) : ℝ) =
      (Fintype.card SY : ℝ) * (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) := by
    have hc : Fintype.card (Fin T → SY) =
        Fintype.card SY * Fintype.card ({j : Fin T // j ≠ i} → SY) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    exact_mod_cast hc
  have hrest_ne : (Fintype.card ({j : Fin T // j ≠ i} → SY) : ℝ) ≠ 0 := by
    haveI : Nonempty ({j : Fin T // j ≠ i} → SY) := ⟨fun _ => Classical.arbitrary SY⟩
    exact Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  rw [hsum, hcard, mul_comm (Fintype.card SY : ℝ), mul_div_mul_left _ _ hrest_ne]

/-- Union bound over a uniform `T`-list of symbols from `SY`: the average probability that an
independent symbol `y : SY` has a bad pair with at least one listed symbol `ℓ i` is at most
`T * weightedExpectedBadFrac w Finset.univ bad`. -/
theorem avg_list_anyBad_le {T : ℕ} {SY Ω : Type*} [Fintype SY] [Nonempty SY] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (bad : SY → SY → Ω → Prop) [∀ s y ω, Decidable (bad s y ω)] :
    (∑ ℓ : Fin T → SY,
        (∑ y : SY, tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y) /
          (Fintype.card SY : ℝ)) /
      (Fintype.card (Fin T → SY) : ℝ) ≤
      (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad := by
  have hSYpos : (0 : ℝ) < (Fintype.card SY : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  haveI : Nonempty (Fin T → SY) := ⟨fun _ => Classical.arbitrary SY⟩
  have hLpos : (0 : ℝ) < (Fintype.card (Fin T → SY) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpoint : ∀ ℓ : Fin T → SY, ∀ y : SY, ∀ ω : Ω,
      (if ∃ i : Fin T, bad (ℓ i) y ω then w ω else 0) ≤
        ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0 := by
    intro ℓ y ω
    by_cases h : ∃ i : Fin T, bad (ℓ i) y ω
    · rcases h with ⟨i₀, hi₀⟩
      rw [if_pos ⟨i₀, hi₀⟩]
      calc
        w ω = if bad (ℓ i₀) y ω then w ω else 0 := by rw [if_pos hi₀]
        _ ≤ ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0 :=
            Finset.single_le_sum (f := fun i : Fin T => if bad (ℓ i) y ω then w ω else 0)
              (fun i _ => by dsimp only; split_ifs <;> [exact hw ω; exact le_rfl])
              (Finset.mem_univ i₀)
    · rw [if_neg h]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hw ω; exact le_rfl]
  have hle1 :
      (∑ ℓ : Fin T → SY,
          (∑ y : SY, tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y) /
            (Fintype.card SY : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) ≤
      (∑ ℓ : Fin T → SY,
          (∑ y : SY, ∑ ω : Ω, ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0) /
            (Fintype.card SY : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hLpos)
    refine Finset.sum_le_sum fun ℓ _ => div_le_div_of_nonneg_right ?_ (le_of_lt hSYpos)
    exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun ω _ => hpoint ℓ y ω
  have heq :
      (∑ ℓ : Fin T → SY,
          (∑ y : SY, ∑ ω : Ω, ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0) /
            (Fintype.card SY : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) =
      (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad := by
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card SY : ℝ), ← div_div]
    have hinner :
        (∑ ℓ : Fin T → SY, ∑ y : SY, ∑ ω : Ω, ∑ i : Fin T, if bad (ℓ i) y ω then w ω else 0) /
          (Fintype.card (Fin T → SY) : ℝ) =
        ∑ i : Fin T, ∑ ω : Ω, w ω *
          ∑ s : SY, ∑ y : SY, (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ) := by
      have hcomm :
          (∑ ℓ : Fin T → SY, ∑ y : SY, ∑ ω : Ω, ∑ i : Fin T,
              if bad (ℓ i) y ω then w ω else 0) =
            ∑ i : Fin T, ∑ ω : Ω, ∑ y : SY, ∑ ℓ : Fin T → SY,
              if bad (ℓ i) y ω then w ω else 0 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → SY)))
          (t := (Finset.univ : Finset Ω))]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T → SY)))
          (t := (Finset.univ : Finset (Fin T)))]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset SY))
          (t := (Finset.univ : Finset (Fin T)))]
        rw [Finset.sum_comm]
      rw [hcomm, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_div]
      calc
        ∑ y : SY, (∑ ℓ : Fin T → SY, if bad (ℓ i) y ω then w ω else 0) /
            (Fintype.card (Fin T → SY) : ℝ)
          = ∑ y : SY, (∑ s : SY, if bad s y ω then w ω else 0) / (Fintype.card SY : ℝ) := by
              refine Finset.sum_congr rfl fun y _ =>
                avg_tuple_coord i (fun s => if bad s y ω then w ω else 0)
        _ = ∑ y : SY, ∑ s : SY, (if bad s y ω then w ω else 0) / (Fintype.card SY : ℝ) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_div _ _ _
        _ = ∑ s : SY, ∑ y : SY, (if bad s y ω then w ω else 0) / (Fintype.card SY : ℝ) :=
              Finset.sum_comm
        _ = w ω * ∑ s : SY, ∑ y : SY,
              (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              split_ifs <;> ring
    rw [hinner, Finset.sum_div]
    calc
      ∑ _i : Fin T, (∑ ω : Ω, w ω *
            ∑ s : SY, ∑ y : SY, (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ)) /
          (Fintype.card SY : ℝ)
        = (T : ℝ) * ((∑ ω : Ω, w ω *
            ∑ s : SY, ∑ y : SY, (if bad s y ω then (1 : ℝ) else 0) / (Fintype.card SY : ℝ)) /
            (Fintype.card SY : ℝ)) := by
            simp [nsmul_eq_mul]
      _ = (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad := by
            congr 1
            unfold weightedExpectedBadFrac badPairFrac
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [mul_div_assoc]
            congr 1
            simp only [Finset.card_univ, ← Finset.sum_div, div_div]
  exact le_of_le_of_eq hle1 heq

/-- Full public-list extraction and Markov pruning step: combining the `T`-list bad-pair union
bound with an auxiliary failure event `extraFail` of average probability at most `η`, if
`T * weightedExpectedBadFrac + η ≤ δ / 2`, then there exist a fixed list `ℓ : Fin T → SY` and a
retained subset `Y' : Finset SY` with `Fintype.card SY ≤ 2 * Y'.card` such that every `y ∈ Y'`
satisfies both properties except on a set of tapes of weight at most `δ`. -/
theorem exists_public_list_and_pruned_subset
    {T : ℕ} {SY Ω : Type*} [Fintype SY] [Nonempty SY] [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (bad : SY → SY → Ω → Prop) [∀ s y ω, Decidable (bad s y ω)]
    (extraFail : (Fin T → SY) → SY → Ω → Prop) [∀ ℓ y ω, Decidable (extraFail ℓ y ω)]
    {η δ : ℝ} (hδ : 0 ≤ δ)
    (hextra : (∑ ℓ : Fin T → SY,
        (∑ y : SY, tapeFailProb w extraFail ℓ y) / (Fintype.card SY : ℝ)) /
      (Fintype.card (Fin T → SY) : ℝ) ≤ η)
    (hbudget : (T : ℝ) * weightedExpectedBadFrac w (Finset.univ : Finset SY) bad + η ≤ δ / 2) :
    ∃ ℓ : Fin T → SY, ∃ Y' : Finset SY,
      Fintype.card SY ≤ 2 * Y'.card ∧
      ∀ y ∈ Y',
        tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y ≤ δ := by
  haveI : Nonempty (Fin T → SY) := ⟨fun _ => Classical.arbitrary SY⟩
  have hSYpos : (0 : ℝ) < (Fintype.card SY : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hLpos : (0 : ℝ) < (Fintype.card (Fin T → SY) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpair := avg_list_anyBad_le (T := T) hw bad
  have hunion :
      (∑ ℓ : Fin T → SY,
          (∑ y ∈ (Finset.univ : Finset SY),
            tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y) /
            ((Finset.univ : Finset SY).card : ℝ)) /
        (Fintype.card (Fin T → SY) : ℝ) ≤ δ / 2 := by
    have hsplit : ∀ ℓ y,
        tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y ≤
          tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y +
            tapeFailProb w extraFail ℓ y := by
      intro ℓ y
      unfold tapeFailProb
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h1 : ∃ i : Fin T, bad (ℓ i) y ω
      · rw [if_pos (Or.inl h1), if_pos h1]
        by_cases h2 : extraFail ℓ y ω
        · rw [if_pos h2]; linarith [hw ω]
        · rw [if_neg h2, add_zero]
      · rw [if_neg h1, zero_add]
        by_cases h2 : extraFail ℓ y ω
        · rw [if_pos (Or.inr h2), if_pos h2]
        · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h2]
    have hle :
        (∑ ℓ : Fin T → SY,
            (∑ y : SY,
              tapeFailProb w (fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω) ℓ y) /
              (Fintype.card SY : ℝ)) /
          (Fintype.card (Fin T → SY) : ℝ) ≤
        (∑ ℓ : Fin T → SY,
            (∑ y : SY, tapeFailProb w (fun ℓ y ω => ∃ i : Fin T, bad (ℓ i) y ω) ℓ y) /
              (Fintype.card SY : ℝ)) /
          (Fintype.card (Fin T → SY) : ℝ) +
        (∑ ℓ : Fin T → SY,
            (∑ y : SY, tapeFailProb w extraFail ℓ y) / (Fintype.card SY : ℝ)) /
          (Fintype.card (Fin T → SY) : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hLpos)
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hsplit ℓ y) (le_of_lt hSYpos)
    rw [Finset.card_univ]
    exact le_trans hle (le_trans (add_le_add hpair hextra) hbudget)
  have hres := exists_list_and_pruned_subset_weighted (L := Fin T → SY)
      (S := (Finset.univ : Finset SY))
      (fail := fun ℓ y ω => (∃ i : Fin T, bad (ℓ i) y ω) ∨ extraFail ℓ y ω)
      hw Finset.univ_nonempty hδ hunion
  rcases hres with ⟨ℓ, Y', _, hcard, hbound⟩
  rw [Finset.card_univ] at hcard
  exact ⟨ℓ, Y', hcard, hbound⟩

end CrossGroups

end UnitCrossGroups

-- ===== ReportingAudit.lean =====
section UnitReportingAudit
#print axioms CrossGroups.two_pow_numberCrossings_le
#print axioms CrossGroups.two_pow_pairUnionCrossings_le
#print axioms CrossGroups.exists_joint_good_groups_weighted
#print axioms CrossGroups.exists_joint_good_groups_slotTypes
#print axioms CrossGroups.exists_list_and_pruned_subset_weighted
#print axioms CrossGroups.exists_public_list_and_pruned_subset

#print axioms ThinColumns.abs_det_mul_le_of_mul_col_bounds
#print axioms ThinColumns.prod_abs_le_abs_det_of_int_minor_ne_zero
#print axioms ThinColumns.abs_det_mul_prod_abs_le_of_scaled_int_cols
#print axioms ThinColumns.card_lt_of_scaled_int_cols_bound_lt
#print axioms RankCover.det_add_eq_sum_rowSelect
#print axioms RankCover.abs_det_add_le_min
#print axioms RankCover.det_add_eq_zero_of_rank_le_uniform
#print axioms RankCover.exists_int_mulVec_eq_zero_of_rank_le
#print axioms CountForcing.card_le_succ_of_filler_inj
#print axioms CountForcing.card_smallStatSet_le_of_singleColumn
#print axioms CountForcing.card_smallStatSet_le_of_pairedColumns
#print axioms CountForcing.card_ratAffineSmallStatSet_le
#print axioms CountForcing.density_familySmallStatSet_le_vectorDepth
#print axioms ExpEliminate.elimination_identity
#print axioms ExpEliminate.exp_elimination_identity
#print axioms ExpEliminate.kernel_two_block_dichotomy
#print axioms ExpEliminate.exp_two_block_dichotomy
#print axioms PositiveCycle.exists_positive_weights_dom
#print axioms PositiveCycle.not_le_mul_sum_of_tp2
#print axioms PositiveCycle.relKernelLowerBound_of_transpose_abs_inv_mul
#print axioms PositiveCycle.relKernelLowerBound_inv_card_mul

#print axioms MobiusDivisors.signed_divisor_identity
#print axioms MobiusDivisors.card_le_two_mul_divisors_of_three_hits
#print axioms MobiusDivisors.card_le_two_mul_divisors_of_det_zero
#print axioms MobiusDivisors.cramer_discriminant_ne_zero
#print axioms NearMobius.realHitMatrix_det_eq_zero_of_affine_mobius
#print axioms NearMobius.abs_realHitMatrix_det_sub_le
#print axioms NearMobius.hitMatrix4_det_eq_zero_of_near_exact
#print axioms NearMobius.card_le_two_mul_divisors_of_near_affine_mobius

#print axioms PlaneMarks.exists_pair_dom
#print axioms PlaneMarks.card_marked_le_one_of_det_eq_zero
#print axioms PlaneMarks.card_marked_le_two
#print axioms PlaneMarks.clipped_energy_univ_le_five
#print axioms PlaneMarks.light_energy_univ_of_not_marked_le_five
#print axioms SignDirections.avg_sq_rademacher
#print axioms SignDirections.avg_pow_four_rademacher_le
#print axioms SignDirections.card_good_rademacher
#print axioms SignDirections.pairing_sq_diff_le
#print axioms SignDirections.avg_sq_balancedSigns
#print axioms SignDirections.avg_pow_four_balancedSigns_le
#print axioms SignDirections.card_good_balancedSigns
#print axioms SignDirections.card_bad_balancedSigns_tuples

#print axioms SignedColumns.card_bound
#print axioms SignedColumns.relation_of_not_dissociated
#print axioms SignedColumns.exists_dissociated
#print axioms SignedColumns.sum_sign_eq_one
#print axioms SignedColumns.transfer_of_leaf_rep
#print axioms SignedColumns.exists_signed_combination

#print axioms CheckerEnergy.cancellation_charging_sharp
#print axioms CheckerEnergy.cancellation_charging_sharp_tight
#print axioms CheckerEnergy.factorial_deletion
#print axioms CheckerEnergy.factorial_deletion_proper
#print axioms CheckerEnergy.passing_implies_bias
#print axioms CheckerEnergy.abs_condParityMean_le_one

#print axioms MarkPacking.infrequent_pairs_mul_le
#print axioms MarkPacking.infrequent_pairs_le
#print axioms MarkPopular.popular_biUnion_card_le
#print axioms MarkPopular.exists_popular_cover
#print axioms MarkPairs.decompose
#print axioms MarkPairs.paired_bound
#print axioms MarkPairs.capacity_needed
#check @GTCorruption.acceptSum_univ_le
#check @DirectTags.qIdx_has_match_iff
#check @WorkerBits.quartic
#check @RandomReport.GoodHalf
#check @RandomReport.Certifies
#check @RandomReport.Names
#check @RandomReport.quartic
#print axioms OneSided.mass
#print axioms FirstState.persists
#print axioms FirstState.rare
#print axioms GridRare.bound
#print axioms FirstState.sections
#print axioms FirstState.union_bound
#print axioms WorkerBits.capacity
#print axioms WorkerBits.reporting
#print axioms WorkerBits.quartic
#print axioms RandomReport.reporting
#print axioms RandomReport.quartic
#print axioms RandomReport.nonvacuous_two_sided
#print axioms RandomReport.of_deterministic
#print axioms DirectTags.encode_aIdx
#print axioms DirectTags.encode_bIdx
#print axioms DirectTags.encode_qIdx
#print axioms DirectTags.encode_padIdx
#print axioms DirectTags.encode_lt
#print axioms DirectTags.encode_injective
#print axioms DirectTags.encode_zmod_injective
#print axioms DirectTags.qIdx_match_iff
#print axioms DirectTags.qIdx_has_match_iff
#print axioms DirectTags.zmod_triple_eq_zero_iff
#print axioms DirectTags.qIdx_match_zmod_iff
#print axioms DirectTags.qIdx_has_match_zmod_iff
#print axioms DirectTags.triple_zero_characterization
#print axioms DirectTags.triple_zero_distinct
#print axioms GTCorruption.acceptSum_cap
#print axioms GTCorruption.acceptSum_le
#print axioms GTCorruption.acceptSum_density_le
#print axioms GTCorruption.acceptSum_univ_le

end UnitReportingAudit
