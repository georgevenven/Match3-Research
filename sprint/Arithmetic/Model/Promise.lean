import Physical
import Cycle
import Reject
/-!
An actual position-free two-block transformer for a Cartesian family
whose rejection tensor has an exponentially large tripartite diagonal.
-/
noncomputable section
namespace CycleNet
open ArithmeticCycle BucketNet PosFree
open scoped Classical

variable {n l L : ℕ}
private instance : Nonempty (Label n l) := ⟨.T⟩

def index : Label n l → ℕ
  | .A u | .B u => u.val
  | .T => 3*n
  | .P _ => 3*n+1

def role : Label n l → C
  | .A _ => 0
  | .B _ => 1
  | .T => 2
  | .P _ => 3

def table (n l : ℕ) : Labels where
  key u := index (Function.invFun (tag n l) u)
  color u := role (Function.invFun (tag n l) u)

theorem key_bound (n l u : ℕ) : (table n l).key u ≤ N n l := by
  dsimp [table]
  cases Function.invFun (tag n l) u <;> dsimp [index,N] <;> omega

variable (hN : 10 ≤ N n l) (hl : l ≤ 2) (X Y Z : Fin n → Bool)

private theorem at_row (s : Slot n l) :
    numericRowLabel X Y Z (slotEquivFin n l s) = tag n l (slotLabel X Y Z s) := by
  simp [numericRowLabel,numericSlotLabel]

include hN hl in
private theorem seen_iff (s : Slot n l) (c : C) :
    Seen (table n l) (numericRowLabel X Y Z) (slotEquivFin n l s) c ↔
      ∃ r : Slot n l, index (slotLabel X Y Z r) = index (slotLabel X Y Z s) ∧
        role (slotLabel X Y Z r) = c := by
  have hi := Function.leftInverse_invFun (tag_injective hN hl)
  have hi' (a : Label n l) : Function.invFun (tag n l) (tag n l a) = a := hi a
  rw [Seen, ← (slotEquivFin n l).exists_congr_right]
  simp only [at_row,table,hi']

private theorem indexSome (u : Fin (3*n)) (a : Label n l) :
    u.val = index a ↔ labelBucket a = some u := by
  cases a <;> simp [index,labelBucket,Fin.ext_iff] <;> omega

private theorem of_A (a : Label n l) (ha : role a = 0) :
    ∃ u, a = .A u := by
  cases a <;> simp_all [role]

private theorem of_B (a : Label n l) (ha : role a = 1) :
    ∃ u, a = .B u := by
  cases a <;> simp_all [role]

private theorem of_T (a : Label n l) (ha : role a = 2) :
    a = .T := by
  cases a <;> simp_all [role]

private theorem indexT (a : Label n l) (ha : index (.T : Label n l) = index a) :
    a = .T := by
  cases a <;> simp [index] at * <;> omega

include hN hl in
theorem mixed_iff (s : Slot n l) :
    Mixed (table n l) (numericRowLabel X Y Z) (slotEquivFin n l s) ↔
      IsActiveSlot X Y Z s := by
  rw [Mixed,seen_iff hN hl,seen_iff hN hl]
  constructor
  · rintro ⟨⟨j,hj,cj⟩,⟨k,hk,ck⟩⟩
    obtain ⟨u,ej⟩ := of_A _ cj
    obtain ⟨v,ek⟩ := of_B _ ck
    rw [ej] at hj
    rw [ek] at hk
    have huv : u = v := Fin.ext (hj.trans hk.symm)
    subst v
    exact ⟨u,⟨⟨j,ej⟩,⟨k,ek⟩⟩,(indexSome u _).mp hj⟩
  · rintro ⟨u,⟨⟨j,hj⟩,⟨k,hk⟩⟩,hu⟩
    have hu' := (indexSome u _).mpr hu
    exact ⟨⟨j,by rw [hj]; exact hu',by rw [hj]; rfl⟩,
      ⟨k,by rw [hk]; exact hu',by rw [hk]; rfl⟩⟩

include hN hl in
theorem driver_iff (s : Slot n l) :
    Seen (table n l) (numericRowLabel X Y Z) (slotEquivFin n l s) 2 ↔
      s = .target := by
  rw [seen_iff hN hl]
  constructor
  · rintro ⟨j,hj,cj⟩
    rw [of_T _ cj] at hj
    exact (slotLabel_eq_T_iff X Y Z s).mp (indexT _ hj)
  · rintro rfl
    exact ⟨.target,rfl,rfl⟩

include hN hl in
theorem any_iff :
    (∃ i, Mixed (table n l) (numericRowLabel (l := l) X Y Z) i) ↔
      HasMixedBucket (l := l) X Y Z := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨s,rfl⟩ := (slotEquivFin n l).surjective i
    obtain ⟨u,m,_⟩ := (mixed_iff hN hl X Y Z s).mp h
    exact ⟨u,m⟩
  · rintro ⟨u,h⟩
    obtain ⟨s,hs⟩ := h.1
    refine ⟨slotEquivFin n l s,(mixed_iff hN hl X Y Z s).mpr ⟨u,h,?_⟩⟩
    rw [hs]
    rfl

include hN hl in
theorem answer_iff (s : Slot n l) :
    Answer (table n l) (numericRowLabel X Y Z) (slotEquivFin n l s) ↔
      InHitTriple X Y Z s := by
  rw [Answer,mixed_iff hN hl,driver_iff hN hl,any_iff hN hl,inHitTriple_iff]

include hN hl in
theorem match_iff (strict : Bool) (s : Slot n l) :
    Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z)
      (slotEquivFin n l s) ↔ InHitTriple X Y Z s := by
  constructor
  · rintro ⟨i,j,_,hz⟩
    obtain ⟨r,rfl⟩ := (slotEquivFin n l).surjective i
    obtain ⟨q,rfl⟩ := (slotEquivFin n l).surjective j
    simp only [at_row] at hz
    exact ⟨r,q,(tag_sum_dvd_M_iff hN hl _ _ _).mp (Nat.dvd_of_mod_eq_zero hz)⟩
  · rintro ⟨r,q,h⟩
    have hd := (tag_sum_dvd_M_iff hN hl _ _ _).mpr h
    obtain ⟨hsr,hsq,hrq⟩ := isHitTriple_slots_pairwise_ne h
    refine ⟨slotEquivFin n l r,slotEquivFin n l q,?_,?_⟩
    · intro _
      simpa using And.intro (Ne.symm hsr) (And.intro (Ne.symm hsq) hrq)
    · simp only [at_row]
      exact Nat.mod_eq_zero_of_dvd hd

def model (n l L : ℕ) := physical (table n l) (N n l) L

theorem cost_exact (n l L p : ℕ) : cost (model n l L) p = 12*p := size _ _ _ _

variable {P : Primitive} (hp : EitherGrid P L) (hL : 2 ≤ L) (hn : N n l ≤ 2^L)

include hp hL hn hN hl in
theorem all_outputs (strict : Bool) (i : Fin (N n l)) :
    output P (model n l L) (numericRowLabel X Y Z) i =
      if Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i then 1 else 0 := by
  obtain ⟨s,rfl⟩ := (slotEquivFin n l).surjective i
  unfold model
  rw [physical_eq hp hL hn]
  simp only [answer_iff hN hl,match_iff hN hl]

include hp hL hn hN hl in
theorem rejection_diagonal :
    output P (model n l L) (numericRowLabel X Y Z) (slotEquivFin n l .target) = 0 ↔
    X = Y ∧ X = Z := by
  unfold model
  rw [physical_eq hp hL hn]
  have h := not_isActiveSlot_target (l := l) X Y Z
  simp [Answer,mixed_iff hN hl,driver_iff hN hl,any_iff hN hl,h,noMixedBucket_iff_diag]

#print axioms key_bound
#print axioms cost_exact
#print axioms all_outputs
#print axioms rejection_diagonal

end CycleNet
