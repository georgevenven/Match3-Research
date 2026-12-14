import FixedSeeds
import Opposite
import SupportFill

/-!
For any list of queries (multiplier seed, required high-digit sum)
there is a small symmetric support of odd residues. For each query
it provides the complementary high digit for every opposite pair.
The same answers persist when the symbol 0 is added to the support.
-/
noncomputable section
namespace HashSupport
open Finset Carry HashCollision
variable {M B K r N : ℕ} [NeZero M] [NeZero B]

abbrev Query (M B : ℕ) := ZMod M × ZMod B

def choose (K : ℕ) (u : ZMod M) (y : ZMod B) : ZMod M :=
  (mult u)⁻¹ * ((K*y.val+1 : ℕ) : ZMod M)

theorem high_choose (s : Size M B K) (hk : 2 ≤ K) (u : ZMod M) (y : ZMod B) :
    (high K u (choose K u y) : ZMod B) = y := by
  have hl : K*y.val+1 < M := by
    have h := Nat.mul_le_mul_left K (ZMod.val_lt y)
    rw [Nat.mul_succ,← s.product] at h
    omega
  unfold high choose
  rw [← mul_assoc,ZMod.mul_inv_of_unit (mult u) (DyadicShift.unit s.modulus _),
    one_mul,ZMod.val_natCast_of_lt hl, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega : 1 < K),zero_add,ZMod.natCast_zmod_val]

omit [NeZero M] [NeZero B] in
theorem parity (s : Size M B K) (hk : 2 ≤ K) : 2 ∣ K ∧ 2 ∣ M := by
  obtain ⟨a,ha⟩ := s.radix
  have hp : 1 ≤ a := by
    by_contra! hl
    rw [show a = 0 by omega,pow_zero] at ha
    omega
  have h2 : 2 ∣ K := by rw [ha]; exact Nat.pow_dvd_pow 2 hp
  exact ⟨h2,dvd_trans h2 ⟨B,s.product⟩⟩

omit [NeZero B] in
theorem odd_choose (s : Size M B K) (hk : 2 ≤ K) (h2 : 2 ∣ M) (u : ZMod M) (y : ZMod B) :
    ZMod.castHom h2 (ZMod 2) (choose K u y) = 1 := by
  let f := ZMod.castHom h2 (ZMod 2)
  have htwo : (2:ZMod 2) = 0 := by decide
  have hi : f (mult u) = 1 := by rw [mult,map_add,map_mul,map_ofNat,map_one,htwo,zero_mul,zero_add]
  have he := congrArg f (ZMod.inv_mul_of_unit (mult u) (DyadicShift.unit s.modulus u))
  rw [map_mul,hi,mul_one,map_one] at he
  change f _ = _
  rw [choose,map_mul,he,one_mul,map_natCast,Nat.cast_add,Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff K 2).mpr (parity s hk).1,zero_mul,zero_add,Nat.cast_one]

def values (K : ℕ) (Q : Fin r → Query M B) := insert (1:ZMod M)
  ((univ : Finset (Fin r × Bool)).image (fun p =>
    choose K (Q p.1).1 ((Q p.1).2 + if p.2 then 1 else 0)))

def support (K : ℕ) (Q : Fin r → Query M B) :=
  values K Q ∪ (values K Q).image (fun x => -x)

omit [NeZero M] [NeZero B] in
theorem bound (K : ℕ) (Q : Fin r → Query M B) : #(support K Q) ≤ 4*r+2 := by
  have hv : #(values K Q) ≤ r*2+1 := by
    unfold values
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
    simp
  exact (card_union_le _ _).trans ((Nat.add_le_add hv (card_image_le.trans hv)).trans (by omega))

omit [NeZero M] [NeZero B] in
theorem one (K : ℕ) (Q : Fin r → Query M B) : 1 ∈ support K Q :=
  mem_union.mpr (Or.inl (mem_insert_self _ _))

omit [NeZero M] [NeZero B] in
theorem neg (K : ℕ) (Q : Fin r → Query M B) (x : ZMod M) (hx : x ∈ support K Q) :
    -x ∈ support K Q := by
  rcases mem_union.mp hx with h|h
  · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_,h,rfl⟩))
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_union.mpr (Or.inl (by simpa using hy))

omit [NeZero B] in
theorem odd (s : Size M B K) (hk : 2 ≤ K) (h2 : 2 ∣ M) (Q : Fin r → Query M B) (x : ZMod M)
    (hx : x ∈ support K Q) : ZMod.castHom h2 (ZMod 2) x = 1 := by
  have hv (a : ZMod M) (ha : a ∈ values K Q) : ZMod.castHom h2 (ZMod 2) a = 1 := by
    rcases mem_insert.mp ha with rfl|h
    · exact map_one _
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact odd_choose s hk h2 _ _
  rcases mem_union.mp hx with h|h
  · exact hv _ h
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [map_neg,hv y hy]
    decide

theorem witness (s : Size M B K) (hk : 2 ≤ K) (Q : Fin r → Query M B)
    (j : Fin r) (x : ZMod M) :
    ∃ z ∈ support K Q, (high K (Q j).1 x : ZMod B) + high K (Q j).1 (-x) +
      high K (Q j).1 z = (Q j).2 := by
  have hc (b : Bool) : choose K (Q j).1 ((Q j).2 + if b then 1 else 0) ∈ support K Q := by
    exact mem_union.mpr (Or.inl (mem_insert_of_mem (mem_image.mpr ⟨(j,b),mem_univ _,rfl⟩)))
  rcases Opposite.pair s (Q j).1 x with he|he
  · exact ⟨_,hc false,by rw [he,high_choose s hk]; simp⟩
  · exact ⟨_,hc true,by rw [he,high_choose s hk]; simp⟩

end HashSupport
