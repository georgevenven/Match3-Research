import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd multiply-shift reduction for Match3

Standalone file for Lean 4.24.0 and mathlib v4.24.0.
The oracle at B is a premise. This is a reduction, not a cubic solver.
HashReduction.cubic uses B=N^3, M=N^4 and K=N, for dyadic N.
HashReduction.probability treats arbitrary dyadic sizes and both policies.
FixedSeeds.obstruction and HashAdaptive.lower concern restricted black-box
schemes. UniversalList.exists_list is a nonconstructive linear upper bound.
The last section prints signatures and dependencies.
-/

-- ===== DyadicShift.lean =====
section UnitDyadicShift
namespace DyadicShift

/-- Any positive integer at most a power of two `K` has a multiple congruent to `K`
modulo any power of two `M`. -/
theorem exists_mul {M K y : ℕ} [NeZero M] (hm : ∃ a : ℕ, M = 2^a) (hk : ∃ b : ℕ, K = 2^b)
    (hy : 0 < y) (hs : y ≤ K) : ∃ a : ZMod M, (y : ZMod M)*a = (K : ZMod M) := by
  rcases hm with ⟨m, rfl⟩
  rcases hk with ⟨k, rfl⟩
  let g := Nat.gcd (2 ^ m) y
  have hgdvdM : g ∣ 2 ^ m := Nat.gcd_dvd_left (2 ^ m) y
  have hgdvdy : g ∣ y := Nat.gcd_dvd_right (2 ^ m) y
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hgdvdM with ⟨j, _, hj⟩
  have hgle : g ≤ y := Nat.le_of_dvd hy hgdvdy
  have hjk : j ≤ k := by
    have hpow : 2 ^ j ≤ 2 ^ k := by omega
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hgdvdK : g ∣ 2 ^ k := by
    rw [hj]
    exact Nat.pow_dvd_pow 2 hjk
  rcases hgdvdK with ⟨q, hq⟩
  have hbez : (g : ℤ) = (2 ^ m : ℕ) * Nat.gcdA (2 ^ m) y + y * Nat.gcdB (2 ^ m) y :=
    Nat.gcd_eq_gcd_ab (2 ^ m) y
  have hcast : ((g : ℕ) : ZMod (2 ^ m)) =
      (y : ZMod (2 ^ m)) * (Nat.gcdB (2 ^ m) y : ZMod (2 ^ m)) := by
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ m)) hbez
    push_cast at h
    rw [show ((2 : ZMod (2 ^ m)) ^ m) = ((2 ^ m : ℕ) : ZMod (2 ^ m)) by push_cast; rfl,
      ZMod.natCast_self, zero_mul, zero_add] at h
    exact h
  refine ⟨(Nat.gcdB (2 ^ m) y : ZMod (2 ^ m)) * (q : ZMod (2 ^ m)), ?_⟩
  rw [← mul_assoc, ← hcast, ← Nat.cast_mul, ← hq]

/-- Every odd residue modulo a power of two is a unit. -/
theorem unit {M : ℕ} [NeZero M] (hm : ∃ a : ℕ, M = 2^a) (u : ZMod M) : IsUnit (2*u+1) := by
  rcases hm with ⟨a, rfl⟩
  have hnil : IsNilpotent ((2 : ZMod (2 ^ a)) * u) := by
    refine ⟨a, ?_⟩
    rw [mul_pow, show ((2 : ZMod (2 ^ a)) ^ a) = ((2 ^ a : ℕ) : ZMod (2 ^ a)) by push_cast; rfl,
      ZMod.natCast_self, zero_mul]
  exact hnil.isUnit_add_one

/-- `3` is a unit modulo any power of two. -/
theorem unitThree {M : ℕ} [NeZero M] (hm : ∃ a : ℕ, M = 2^a) : IsUnit (3 : ZMod M) := by
  have h := unit hm (1 : ZMod M)
  have h3 : (2 : ZMod M) * 1 + 1 = 3 := by ring
  rwa [h3] at h

end DyadicShift

end UnitDyadicShift

-- ===== Carry.lean =====
/-!
Multiply by a common odd residue modulo M=B*K and drop the low digit
in radix K. Three translations of the truncated input account for all
possible carries. The real witness is preserved, including its indices.
-/
noncomputable section UnitCarry
namespace Carry
variable {M B K : ℕ} [NeZero M] [NeZero B]

def mult (u : ZMod M) := 2*u+1
def high (K : ℕ) (u x : ZMod M) := (mult u * x).val / K
def low (K : ℕ) (u x : ZMod M) := (mult u * x).val % K

def hashed (B K : ℕ) (u : ZMod M) (c : Fin 3) (x : ZMod M) : ZMod B :=
  (high K u x : ZMod B) + (c.val : ZMod B) * (3 : ZMod B)⁻¹

def test (B K : ℕ) (u x y z : ZMod M) :=
  ∃ c : Fin 3, hashed B K u c x + hashed B K u c y + hashed B K u c z = 0

def top (K : ℕ) (u x y z : ZMod M) := high K u x + high K u y + high K u z
def tailSum (K : ℕ) (u x y z : ZMod M) := low K u x + low K u y + low K u z

omit [NeZero M] in
theorem test_iff (hb : ∃ b : ℕ, B = 2^b) (K : ℕ) (u x y z : ZMod M) :
    test B K u x y z ↔ ∃ c : Fin 3, B ∣ top K u x y z + c.val := by
  unfold test
  apply exists_congr
  intro c
  have he := ZMod.mul_inv_of_unit 3 (DyadicShift.unitThree hb)
  have h : hashed B K u c x + hashed B K u c y + hashed B K u c z =
      ((top K u x y z + c.val : ℕ) : ZMod B) := by
    unfold hashed top
    push_cast
    linear_combination (c.val : ZMod B) * he
  rw [h, ZMod.natCast_eq_zero_iff]

theorem expand (K : ℕ) (u x y z : ZMod M) :
    mult u * (x+y+z) = ((K*top K u x y z + tailSum K u x y z : ℕ) : ZMod M) := by
  have hp (a : ZMod M) : mult u*a = ((K*high K u a + low K u a : ℕ) : ZMod M) := by
    unfold high low
    rw [Nat.div_add_mod,ZMod.natCast_zmod_val]
  rw [mul_add,mul_add,hp x,hp y,hp z]
  unfold top tailSum
  push_cast
  ring

omit [NeZero M] in
theorem tail_lt (hk : 0 < K) (u x y z : ZMod M) : tailSum K u x y z < 3*K := by
  have hl (a : ZMod M) : low K u a < K := Nat.mod_lt _ hk
  unfold tailSum
  have := hl x
  have := hl y
  have := hl z
  omega

/-- The slightly stronger premise covers the fixed-list obstruction. -/
theorem survives (hb : ∃ b : ℕ, B = 2^b) (hm : M = K*B)
    (u x y z : ZMod M) {s : ℕ} (hs : s < K) (he : mult u * (x+y+z) = (s : ZMod M)) :
    test B K u x y z := by
  let q := top K u x y z
  let v := tailSum K u x y z
  have hk : 0 < K := by omega
  rw [expand K] at he
  change ((K*q+v : ℕ) : ZMod M) = _ at he
  have hd : K ∣ M := ⟨B,hm⟩
  have hv : v % K = s := by
    have h := Nat.ModEq.of_dvd hd ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
    change (K*q+v) % K = s % K at h
    rwa [Nat.mul_add_mod,Nat.mod_eq_of_lt hs] at h
  let c := v/K
  have hc : c < 3 := (Nat.div_lt_iff_lt_mul hk).mpr (tail_lt hk u x y z)
  have hr : K*q+v = K*(q+c)+s := by
    rw [mul_add,add_assoc]
    have hz := Nat.div_add_mod v K
    rw [hv] at hz
    exact congrArg (K*q+·) hz.symm
  rw [hr,Nat.cast_add,add_eq_right] at he
  have hd' := (ZMod.natCast_eq_zero_iff _ _).mp he
  rw [hm,Nat.mul_dvd_mul_iff_left hk] at hd'
  exact (test_iff hb K u x y z).mpr ⟨⟨c,hc⟩,hd'⟩

theorem complete (hb : ∃ b : ℕ, B = 2^b) (hm : M = K*B) (hk : 0 < K)
    (u x y z : ZMod M) (he : x+y+z = 0) : test B K u x y z :=
  survives hb hm u x y z hk (by rw [he,mul_zero,Nat.cast_zero])

/-- The multiplied sum is in the cyclic interval [-2K,3K). -/
theorem window (hb : ∃ b : ℕ, B = 2^b) (hm : M = K*B) (hk : 0 < K)
    (u x y z : ZMod M) (ht : test B K u x y z) :
    ∃ v : ℕ, v < 5*K ∧ mult u*(x+y+z) + (↑(2*K:ℕ) : ZMod M) = v := by
  obtain ⟨c,hc⟩ := (test_iff hb K u x y z).mp ht
  have hzero : ((K*(top K u x y z+c.val) : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_of_eq hm) (Nat.mul_dvd_mul_left K hc))
  refine ⟨(2-c.val)*K + tailSum K u x y z, ?_, ?_⟩
  · have hl : (2-c.val)*K ≤ 2*K := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have := tail_lt hk u x y z
    omega
  · rw [expand K]
    have hc2 : c.val ≤ 2 := by omega
    rw [Nat.cast_add (R:=ZMod M) ((2-c.val)*K),Nat.cast_mul (2-c.val),Nat.cast_sub hc2]
    push_cast at hzero ⊢
    linear_combination hzero

end Carry

end UnitCarry

-- ===== OrbitPacking.lean =====
/-!
A counting lemma for odd multiply-shift. Translating the seed by a
moves its product by exactly S. Each interval of length S contains at
most one product among D translations, even if the product is not
uniform on ZMod M. The proof works by an explicit injection.
-/
noncomputable section UnitOrbitPacking
namespace OrbitPacking
open Finset Carry
variable {M S D L : ℕ} [NeZero M]

omit [NeZero M] in
theorem inject (z o a : ZMod M) (ha : 2*z*a = (S:ZMod M)) (hs : 0 < S) (hm : M = S*D)
    (u u' : ZMod M) (r r' : Fin D) (v v' : ℕ)
    (hv : mult u*z+o = (v:ZMod M)) (hv' : mult u'*z+o = (v':ZMod M))
    (he : u + (r.val:ZMod M)*a = u' + (r'.val:ZMod M)*a)
    (hh : v/S = v'/S) : u = u' ∧ r = r' := by
  have h : ((S*r.val+v : ℕ) : ZMod M) = ((S*r'.val+v' : ℕ) : ZMod M) := by
    push_cast
    rw [← ha,← hv,← hv']
    unfold mult
    linear_combination 2*z*he
  have hh' := Nat.ModEq.of_dvd (show S ∣ M from ⟨D,hm⟩)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  change (S*r.val+v)%S = (S*r'.val+v')%S at hh'
  rw [Nat.mul_add_mod,Nat.mul_add_mod] at hh'
  have hev : v = v' := by
    have h₁ := Nat.div_add_mod v S
    rw [hh,hh'] at h₁
    exact h₁.symm.trans (Nat.div_add_mod v' S)
  subst v'
  rw [Nat.cast_add,Nat.cast_add,add_left_inj] at h
  have ht (i : Fin D) : S*i.val < M := (Nat.mul_lt_mul_of_pos_left i.isLt hs).trans_eq hm.symm
  have hr : r = r' := by
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hs
    simpa only [ZMod.val_natCast_of_lt (ht r),ZMod.val_natCast_of_lt (ht r')] using
      congrArg ZMod.val h
  subst r'
  exact ⟨add_right_cancel he,rfl⟩

theorem count (A : Finset (ZMod M)) (z o a : ZMod M)
    (ha : 2*z*a = (S:ZMod M)) (hs : 0 < S) (hm : M = S*D)
    (hA : ∀ u ∈ A, ∃ v : ℕ, v < L*S ∧ mult u*z+o = (v:ZMod M)) :
    #A * D ≤ L * M := by
  choose v hv hv' using fun u : ↥A => hA u u.property
  let f : ↥A × Fin D → ZMod M × Fin L :=
    fun p => (p.1.val + (p.2.val:ZMod M)*a,⟨v p.1/S,(Nat.div_lt_iff_lt_mul hs).mpr (hv p.1)⟩)
  have hf : Function.Injective f := by
    rintro ⟨u,r⟩ ⟨u',r'⟩ he
    obtain ⟨hu,hr⟩ := inject z o a ha hs hm u.val u'.val r r' (v u) (v u')
      (hv' u) (hv' u') (congrArg Prod.fst he) (congrArg (fun p => p.2.val) he)
    exact Prod.ext (Subtype.ext hu) hr
  rw [mul_comm L]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ZMod.card]
    using Fintype.card_le_of_injective f hf

end OrbitPacking

end UnitOrbitPacking

-- ===== DyadicSplit.lean =====
noncomputable section UnitDyadicSplit
namespace DyadicSplit

/-- For powers of two `M` and `K` and any residue `z : ZMod M`, either `2 * z` has a multiple
congruent to `K` modulo `M`, or `K` divides `z.val`. -/
theorem split {M K : ℕ} [NeZero M] (hm : ∃ m : ℕ, M = 2^m) (hk : ∃ k : ℕ, K = 2^k)
    (z : ZMod M) : (∃ a : ZMod M, 2*z*a = (K:ZMod M)) ∨ K ∣ z.val := by
  rcases hm with ⟨m, rfl⟩
  rcases hk with ⟨k, rfl⟩
  let g := Nat.gcd z.val (2 ^ m)
  have hgdvdz : g ∣ z.val := Nat.gcd_dvd_left z.val (2 ^ m)
  have hgdvdM : g ∣ 2 ^ m := Nat.gcd_dvd_right z.val (2 ^ m)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hgdvdM with ⟨j, _, hj⟩
  by_cases hkj : k ≤ j
  · right
    have hKdvdg : 2 ^ k ∣ g := by
      rw [hj]
      exact Nat.pow_dvd_pow 2 hkj
    exact dvd_trans hKdvdg hgdvdz
  · left
    have h2gdvdK : 2 * g ∣ 2 ^ k := by
      have h1 : 2 * g = 2 ^ (j + 1) := by
        rw [hj, pow_succ, mul_comm]
      rw [h1]
      exact Nat.pow_dvd_pow 2 (by omega)
    rcases h2gdvdK with ⟨q, hq⟩
    have hbez : (g : ℤ) = (z.val : ℕ) * Nat.gcdA z.val (2 ^ m) +
        (2 ^ m : ℕ) * Nat.gcdB z.val (2 ^ m) :=
      Nat.gcd_eq_gcd_ab z.val (2 ^ m)
    have hcast : ((g : ℕ) : ZMod (2 ^ m)) =
        z * (Nat.gcdA z.val (2 ^ m) : ZMod (2 ^ m)) := by
      have h := congrArg (Int.cast : ℤ → ZMod (2 ^ m)) hbez
      push_cast at h
      rw [ZMod.natCast_zmod_val,
        show ((2 : ZMod (2 ^ m)) ^ m) = ((2 ^ m : ℕ) : ZMod (2 ^ m)) by push_cast; rfl,
        ZMod.natCast_self, zero_mul, add_zero] at h
      exact h
    refine ⟨(Nat.gcdA z.val (2 ^ m) : ZMod (2 ^ m)) * (q : ZMod (2 ^ m)), ?_⟩
    rw [hq]
    push_cast
    rw [hcast]
    ring

end DyadicSplit

end UnitDyadicSplit

-- ===== TagArithmetic.lean =====
section UnitTagArithmetic
namespace TagArithmetic

/-- Separation by at most one modulus in either direction forces equality. -/
theorem lift_eq {a b M : ℕ} (h : (a:ZMod M) = b) (ha : a < M+b) (hb : b < M+a) :
    a = b := by
  have hmod := (ZMod.natCast_eq_natCast_iff a b M).mp h
  rcases lt_trichotomy a b with hl | he | hg
  · have := Nat.le_of_dvd (by omega : 0 < b-a) ((Nat.modEq_iff_dvd' hl.le).mp hmod)
    omega
  · exact he
  · have := Nat.le_of_dvd (by omega : 0 < a-b) ((Nat.modEq_iff_dvd' hg.le).mp hmod.symm)
    omega

/-- The sharp uniform modulus condition for the chosen tag family. -/
theorem force {d n M : ℕ} (hd : 2 ≤ d) (hm : 2*d*d*n ≤ M)
    (l h v : ℕ) (hl : l+d ≤ d*(2*n)) (hh : h+d ≤ d*(2*n)) (hv : v ≤ d)
    (he : ((d:ZMod M)+1) + (d:ZMod M)*l - (d:ZMod M)*h - ((d:ZMod M)+1)*v = 0) :
    v = 1 ∧ l = h := by
  have hcast : (((d + 1) + d * l : ℕ) : ZMod M) = ((d * h + (d + 1) * v : ℕ) : ZMod M) := by
    push_cast
    linear_combination he
  have hvd := Nat.mul_le_mul_left (d + 1) hv
  have hdd : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hdl := Nat.mul_le_mul_left d hl
  have hdh := Nat.mul_le_mul_left d hh
  have hmodM := lift_eq hcast (by nlinarith) (by nlinarith)
  have hmodd : ((d + 1) + d * l) % d = (d * h + (d + 1) * v) % d :=
    congrArg (· % d) hmodM
  have h1 : ((d + 1) + d * l) % d = 1 := by
    have hrw : (d + 1) + d * l = 1 + d * (1 + l) := by ring
    rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (d * h + (d + 1) * v) % d = v % d := by
    have hrw : d * h + (d + 1) * v = v + d * (h + v) := by ring
    rw [hrw, Nat.add_mul_mod_self_left]
  rw [h1, h2] at hmodd
  have hvlt : v < d := by
    rcases lt_or_eq_of_le hv with hlt | rfl
    · exact hlt
    · rw [Nat.mod_self] at hmodd
      omega
  rw [Nat.mod_eq_of_lt hvlt] at hmodd
  have hv1 : v = 1 := hmodd.symm
  subst hv1
  have hmul : d * l = d * h := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) hmul⟩

end TagArithmetic

end UnitTagArithmetic

-- ===== CarryExceptional.lean =====
/-!
If K divides the triple sum, the discarded digits have sum 0, K or
2K. The first case holds for all odd multipliers or for none of them.
In either event all hits fit in a single cyclic interval of length 4K.
-/
noncomputable section UnitCarryExceptional
namespace CarryExceptional
open Carry
variable {M B K : ℕ} [NeZero M] [NeZero B]

omit [NeZero M] in
theorem multiple (hd : K ∣ M) (x y : ZMod M) (hy : K ∣ y.val) : K ∣ (x*y).val := by
  rw [ZMod.val_mul, Nat.dvd_mod_iff hd]
  exact dvd_mul_of_dvd_right hy _

theorem low_eq_zero (hm : ∃ a, M = 2^a) (hd : K ∣ M) (x u : ZMod M) :
    low K u x = 0 ↔ K ∣ x.val := by
  unfold low
  rw [← Nat.dvd_iff_mod_eq_zero]
  refine ⟨fun h => ?_,multiple hd _ _⟩
  have he := multiple hd (mult u)⁻¹ _ h
  rw [← mul_assoc,ZMod.inv_mul_of_unit (mult u) (DyadicShift.unit hm u),one_mul] at he
  exact he

theorem all_zero (hm : ∃ a, M = 2^a) (hd : K ∣ M)
    (x y z u : ZMod M) : tailSum K u x y z = 0 ↔ K ∣ x.val ∧ K ∣ y.val ∧ K ∣ z.val := by
  simp only [tailSum,Nat.add_eq_zero_iff,low_eq_zero hm hd,and_assoc]

theorem tail_multiple (hd : K ∣ M) (x y z u : ZMod M) (h : K ∣ (x+y+z).val) :
    K ∣ tailSum K u x y z := by
  have he := multiple hd (mult u) _ h
  rw [expand K,ZMod.val_natCast,Nat.dvd_mod_iff hd] at he
  exact (Nat.dvd_add_iff_right (dvd_mul_right K _)).mpr he

theorem short (hm : ∃ a, M = 2^a) (hb : ∃ b, B = 2^b) (h : M = K*B)
    (hk : 0 < K) (x y z : ZMod M) (hz : K ∣ (x+y+z).val) :
    ∃ o : ZMod M, ∀ u : ZMod M, test B K u x y z →
      ∃ v : ℕ, v < 4*K ∧ mult u*(x+y+z)+o = (v:ZMod M) := by
  have hd : K ∣ M := ⟨B,h⟩
  have hi (u : ZMod M) (ht : test B K u x y z) : ∃ c : Fin 3,
      mult u * (x+y+z) + (c.val:ZMod M)*K = (tailSum K u x y z : ZMod M) := by
    obtain ⟨c,hc⟩ := (test_iff hb K u x y z).mp ht
    have hzero : ((K*(top K u x y z+c.val) : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_of_eq h) (Nat.mul_dvd_mul_left K hc))
    refine ⟨c,?_⟩
    rw [expand K]
    push_cast at hzero ⊢
    linear_combination hzero
  by_cases h0 : K ∣ x.val ∧ K ∣ y.val ∧ K ∣ z.val
  · refine ⟨2*(K:ZMod M),?_⟩
    intro u ht
    obtain ⟨c,he⟩ := hi u ht
    rw [(all_zero hm hd x y z u).mpr h0,Nat.cast_zero] at he
    refine ⟨(2-c.val)*K,lt_of_le_of_lt (Nat.mul_le_mul_right K (Nat.sub_le 2 c.val))
      (by omega : 2*K < 4*K),?_⟩
    rw [Nat.cast_mul,Nat.cast_sub (show c.val ≤ 2 by omega)]
    push_cast
    linear_combination he
  · refine ⟨(K:ZMod M),?_⟩
    intro u ht
    obtain ⟨c,he⟩ := hi u ht
    have hl := tail_lt hk u x y z
    have hm' := tail_multiple hd x y z u hz
    have hpos : 0 < tailSum K u x y z := Nat.pos_of_ne_zero
      (fun hzero => h0 ((all_zero hm hd x y z u).mp hzero))
    have hle := Nat.le_of_dvd hpos hm'
    have hc : c.val*K ≤ 2*K := Nat.mul_le_mul_right _ (by omega)
    refine ⟨tailSum K u x y z + K - c.val*K,by omega,?_⟩
    rw [Nat.cast_sub (by omega : c.val*K ≤ tailSum K u x y z + K)]
    push_cast
    linear_combination he

theorem avoid (hm : ∃ a, M = 2^a) (hb : ∃ b, B = 2^b) (h : M = K*B)
    (hk : 0 < K) (h4 : 4 ∣ B) (x y z : ZMod M) (hx : x+y+z ≠ 0)
    (hd : 4*K ∣ (x+y+z).val) (u : ZMod M) : ¬ test B K u x y z := by
  intro ht
  obtain ⟨v,hv,he⟩ := window hb h hk u x y z ht
  let p := mult u*(x+y+z)
  have h4' : 4*K ∣ M :=
    dvd_trans (Nat.mul_dvd_mul_right h4 K) (dvd_of_eq (by rw [h,mul_comm]))
  have hd' : 4*K ∣ p.val := multiple h4' _ _ hd
  have he' : ((p.val + 2*K : ℕ) : ZMod M) = (v:ZMod M) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
    exact he
  have hh := Nat.ModEq.of_dvd h4' ((ZMod.natCast_eq_natCast_iff _ _ _).mp he')
  have hz : p.val ≡ 0 [MOD 4*K] := Nat.modEq_zero_iff_dvd.mpr hd'
  have eq : 2*K = v := by
    apply TagArithmetic.lift_eq (M:=4*K) _ (by omega) (by omega)
    rw [ZMod.natCast_eq_natCast_iff]
    simpa only [zero_add] using (hz.add_right (2*K)).symm.trans hh
  rw [← eq, add_eq_right] at he
  apply hx
  exact (DyadicShift.unit hm u).mul_left_cancel (by rw [mul_zero]; exact he)

end CarryExceptional

end UnitCarryExceptional

-- ===== HashCollision.lean =====
/-!
Every false ordered triple passes at most a 5/B fraction of the seeds.
A uniform seed u in ZMod M selects 2u+1, sampling each odd multiplier
twice. No independence between the witnesses is used.
-/
noncomputable section UnitHashCollision
namespace HashCollision
open Finset Carry
open scoped Classical
variable {M B K : ℕ} [NeZero M] [NeZero B]

def hits (B K : ℕ) (x y z : ZMod M) : Finset (ZMod M) :=
  univ.filter (fun u => test B K u x y z)

omit [NeZero B] in
theorem mem (u x y z : ZMod M) : u ∈ hits B K x y z ↔ test B K u x y z := by
  simp [hits]

structure Size (M B K : ℕ) : Prop where
  base : ∃ b : ℕ, B = 2^b
  radix : ∃ k : ℕ, K = 2^k
  product : M = K*B

omit [NeZero M] [NeZero B] in
theorem Size.modulus (s : Size M B K) : ∃ m : ℕ, M = 2^m := by
  obtain ⟨b,hb⟩ := s.base
  obtain ⟨k,hk⟩ := s.radix
  exact ⟨k+b,by rw [s.product,hk,hb,pow_add]⟩

omit [NeZero M] [NeZero B] in
theorem Size.positive (s : Size M B K) : 0 < K := by
  obtain ⟨k,hk⟩ := s.radix
  rw [hk]; positivity

theorem bound (s : Size M B K) (x y z : ZMod M) (h : x+y+z ≠ 0) :
    #(hits B K x y z) * B ≤ 5*M := by
  let A := hits B K x y z
  have hmem (u : ZMod M) (hu : u ∈ A) := (mem u x y z).mp hu
  have hk := s.positive
  rcases DyadicSplit.split s.modulus s.radix (x+y+z) with ⟨a,ha⟩ | hex
  · exact OrbitPacking.count A (x+y+z) (↑(2*K:ℕ)) a ha hk s.product
      (fun u hu => window s.base s.product hk u x y z (hmem u hu))
  by_cases h4 : 4 ∣ B
  · have hpow : ∃ k, 4*K = 2^k := by
      obtain ⟨k,hk'⟩ := s.radix
      exact ⟨2+k,by rw [hk',pow_add]; norm_num⟩
    rcases DyadicSplit.split s.modulus hpow (x+y+z) with ⟨a,ha⟩ | hdiv
    · obtain ⟨o,ho⟩ := CarryExceptional.short s.modulus s.base s.product hk x y z hex
      obtain ⟨D,hD⟩ := h4
      have he : M = 4*K*D := by rw [s.product,hD]; ring
      have hco := OrbitPacking.count (L:=1) A (x+y+z) o a ha (by omega) he
        (fun u hu => by simpa only [one_mul] using ho u (hmem u hu))
      change #A * B ≤ _
      calc
        _ = 4*(#A*D) := by rw [hD]; ring
        _ ≤ 5*M := by omega
    · have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
        CarryExceptional.avoid s.modulus s.base s.product hk h4 x y z h hdiv u (hmem u hu)
      change #A * B ≤ _
      simp [he]
  · have hb : B ≤ 5 := by
      obtain ⟨b,hb'⟩ := s.base
      have hsmall : b < 2 := by
        by_contra! h'
        exact h4 (by rw [hb']; exact Nat.pow_dvd_pow 2 h')
      rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> norm_num at hb' <;> omega
    have hc : #A ≤ M := (card_le_univ _).trans_eq (ZMod.card M)
    rw [mul_comm 5]
    exact Nat.mul_le_mul hc hb

end HashCollision

end UnitHashCollision

-- ===== RepeatBound.lean =====
noncomputable section UnitRepeatBound
namespace RepeatBound
open Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω]

def fail {N : ℕ} (bad : Fin N → Finset Ω) (r : ℕ) : Finset (Fin r → Ω) :=
  univ.filter (fun u => ∃ i, ∀ j, u j ∈ bad i)

theorem bound {N B D : ℕ} (bad : Fin N → Finset Ω) (r : ℕ)
    (h : ∀ i, #(bad i) * B ≤ D * Fintype.card Ω) :
    #(fail bad r) * B ^ r ≤ N * D ^ r * (Fintype.card Ω) ^ r := by
  have hfail : fail bad r = univ.biUnion (fun i : Fin N => Fintype.piFinset (fun _ : Fin r => bad i)) := by
    ext u
    simp [fail, Fintype.mem_piFinset]
  have hcard : #(fail bad r) ≤ ∑ i : Fin N, #(bad i) ^ r := by
    rw [hfail]
    refine (card_biUnion_le).trans ?_
    simp
  calc
    #(fail bad r) * B ^ r
        ≤ (∑ i : Fin N, #(bad i) ^ r) * B ^ r := Nat.mul_le_mul_right _ hcard
    _ = ∑ i : Fin N, (#(bad i) * B) ^ r := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_pow]
    _ ≤ ∑ _ : Fin N, (D * Fintype.card Ω) ^ r :=
        sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) r
    _ = N * D ^ r * (Fintype.card Ω) ^ r := by
        simp [mul_pow, mul_assoc]

theorem probability [Nonempty Ω] {N B D : ℕ} (bad : Fin N → Finset Ω) (r : ℕ)
    (hB : 0 < B) (h : ∀ i, #(bad i) * B ≤ D * Fintype.card Ω) :
    (#(fail bad r) : ℝ) / (Fintype.card Ω : ℝ) ^ r ≤ (N : ℝ) * ((D : ℝ) / B) ^ r := by
  have hnat : (#(fail bad r) * B ^ r : ℕ) ≤ N * D ^ r * (Fintype.card Ω) ^ r := bound bad r h
  have hreal : (#(fail bad r) : ℝ) * (B : ℝ) ^ r ≤
      (N : ℝ) * (D : ℝ) ^ r * (Fintype.card Ω : ℝ) ^ r := by
    exact_mod_cast hnat
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ r := by
    exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) r
  have hBpos : (0 : ℝ) < (B : ℝ) ^ r := by
    exact pow_pos (Nat.cast_pos.mpr hB) r
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hΩpos hBpos]
  exact hreal

end RepeatBound

end UnitRepeatBound

-- ===== WitnessPairs.lean =====
noncomputable section UnitWitnessPairs
namespace WitnessPairs
open Finset

def pairs (N : ℕ) := (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≤ p.2)

theorem twice (N : ℕ) : 2 * #(pairs N) = N * (N + 1) := by
  let swapped := (pairs N).image Prod.swap
  let diag := (univ : Finset (Fin N)).image (fun x => (x, x))
  have hswap : #swapped = #(pairs N) := card_image_of_injective _ Prod.swap_injective
  have hdiag : #diag = N := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    simp
  have hunion : pairs N ∪ swapped = univ := by
    ext ⟨a, b⟩
    simp only [pairs, swapped, mem_union, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq, iff_true]
    rcases le_total a b with h | h
    · exact Or.inl h
    · exact Or.inr ⟨b, a, h, rfl, rfl⟩
  have hinter : pairs N ∩ swapped = diag := by
    ext ⟨a, b⟩
    simp only [pairs, swapped, diag, mem_inter, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, c, d, h2, rfl, rfl⟩
      exact ⟨c, le_antisymm h2 h1, rfl⟩
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨le_rfl, x, x, le_rfl, rfl, rfl⟩
  have hcard := card_union_add_card_inter (pairs N) swapped
  rw [hunion, hinter, hswap, hdiag] at hcard
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  rw [mul_add, mul_one]
  omega

def strict {N : ℕ} (i : Fin N) :=
  (univ : Finset (Fin N × Fin N)).filter (fun p => i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 < p.2)

theorem twice_strict {N : ℕ} (i : Fin N) : 2 * #(strict i) = (N - 1) * (N - 2) := by
  let S : Finset (Fin N) := univ.erase i
  let swapped := (strict i).image Prod.swap
  let diag := S.image (fun x => (x, x))
  have hS : #S = N - 1 := by
    simp [S]
  have hswap : #swapped = #(strict i) := card_image_of_injective _ Prod.swap_injective
  have hdiag : #diag = N - 1 := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hS]
  have hdisj1 : Disjoint (strict i) swapped := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [strict, swapped, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨c, d, ⟨_, _, hlt⟩, rfl, rfl⟩
    exact lt_asymm h1.2.2 hlt
  have hdisj2 : Disjoint (strict i ∪ swapped) diag := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [strict, swapped, diag, mem_union, mem_filter, mem_univ, true_and, mem_image,
      Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨x, _, rfl, rfl⟩
    rcases h1 with ⟨_, _, hlt⟩ | ⟨c, d, ⟨_, _, hlt⟩, rfl, heq⟩
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ (heq ▸ hlt)
  have hunion : (strict i ∪ swapped) ∪ diag = S ×ˢ S := by
    ext ⟨a, b⟩
    simp only [strict, swapped, diag, S, mem_union, mem_filter, mem_univ, true_and, mem_image,
      mem_product, mem_erase, and_true, Prod.swap_prod_mk, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ((⟨ha, hb, _⟩ | ⟨c, d, ⟨hc, hd, _⟩, rfl, rfl⟩) | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨ha.symm, hb.symm⟩
      · exact ⟨hd.symm, hc.symm⟩
      · exact ⟨hx, hx⟩
    · rintro ⟨ha, hb⟩
      rcases lt_trichotomy a b with h | rfl | h
      · exact Or.inl (Or.inl ⟨ha.symm, hb.symm, h⟩)
      · exact Or.inr ⟨a, ha, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨b, a, ⟨hb.symm, ha.symm, h⟩, rfl, rfl⟩)
  have hcard : #(strict i) + #(strict i) + (N - 1) = (N - 1) * (N - 1) := by
    have h1 := card_union_of_disjoint hdisj2
    rw [card_union_of_disjoint hdisj1, hunion, card_product, hswap, hdiag, hS] at h1
    exact h1.symm
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    cases n with
    | zero =>
      simp only [Nat.add_sub_cancel, zero_mul] at hcard ⊢
      omega
    | succ m =>
      have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      simp only [Nat.add_sub_cancel] at hcard
      have hsub : m + 1 + 1 - 2 = m := by omega
      rw [Nat.add_sub_cancel, hsub]
      omega

end WitnessPairs

end UnitWitnessPairs

-- ===== HashReduction.lean =====
/-!
An ordinary oracle call returns all target positions at once.
The family P i is fixed before hashing. Using the upper triangle
allows repeated indices, while strict i gives distinct witnesses.
The intersection over rounds is outside the existential over pairs.
-/
noncomputable section UnitHashReduction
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

end UnitHashReduction

-- ===== FixedSeeds.lean =====
/-!
No short input-independent list derandomizes this particular Boolean
intersection. Different witnesses can certify the same incorrect target
in different rounds. The construction is negative at every position.
-/
noncomputable section UnitFixedSeeds
namespace FixedSeeds
open Carry HashReduction HashCollision
variable {M B K N r : ℕ} [NeZero M] [NeZero B]

def trap (N : ℕ) (U : Fin r → ZMod M) (i : Fin N) : ZMod M :=
  if hi : 2 ≤ i.val ∧ i.val-2 < r then (mult (U ⟨i.val-2,hi.2⟩))⁻¹ - 2 else 1

theorem odd (hm : ∃ a, M = 2^a) (h2 : 2 ∣ M) (U : Fin r → ZMod M) (i : Fin N) :
    ZMod.castHom h2 (ZMod 2) (trap N U i) = 1 := by
  let f := ZMod.castHom h2 (ZMod 2)
  have htwo : (2:ZMod 2) = 0 := by decide
  have hi (j : Fin r) : f ((mult (U j))⁻¹) = 1 := by
    have he := congrArg f (ZMod.inv_mul_of_unit (mult (U j)) (DyadicShift.unit hm (U j)))
    rw [map_mul,map_one] at he
    have ho : f (mult (U j)) = 1 := by rw [mult,map_add,map_mul,map_ofNat,map_one,htwo,zero_mul,zero_add]
    simpa only [ho,mul_one] using he
  change f _ = _
  unfold trap
  split
  · rw [map_sub,hi,map_ofNat,htwo,sub_zero]
  · exact map_one _

theorem negative (hm : ∃ a, M = 2^a) (h2 : 2 ∣ M)
    (U : Fin r → ZMod M) (P : Policy N) (i : Fin N) :
    ¬ oracle P (trap N U) i := by
  rintro ⟨p,_,h⟩
  have he := congrArg (ZMod.castHom h2 (ZMod 2)) h
  rw [map_add,map_add,map_zero,odd hm,odd hm,odd hm] at he
  exact (by decide : (1:ZMod 2)+1+1 ≠ 0) he

theorem false_hit [NeZero N] (s : Size M B K) (hk : 2 ≤ K) (hr : r+2 ≤ N)
    (U : Fin r → ZMod M) :
    result (strict N) B K (trap N U) U 0 ∧ result (reuse N) B K (trap N U) U 0 := by
  let i : Fin N := ⟨1,by omega⟩
  have h₀ : trap N U 0 = 1 := by simp [trap]
  have hi : trap N U i = 1 := by simp [trap,i]
  have hit (t : Fin r) : ∃ j : Fin N, i < j ∧
      test B K (U t) (trap N U 0) (trap N U i) (trap N U j) := by
    let j : Fin N := ⟨t.val+2,by omega⟩
    refine ⟨j,show 1 < t.val+2 by omega,?_⟩
    have hj : trap N U j = (mult (U t))⁻¹-2 := by simp [trap,j,t.isLt]
    apply survives s.base s.product (U t) _ _ _ (show 1 < K by omega)
    rw [h₀,hi,hj,show (1:ZMod M)+1+((mult (U t))⁻¹-2) = (mult (U t))⁻¹ by ring,
      ZMod.mul_inv_of_unit _ (show IsUnit (mult (U t)) from DyadicShift.unit s.modulus _),
      Nat.cast_one]
  have hi' : (0:Fin N) < i := show (0:ℕ) < 1 by decide
  constructor
  · intro t
    obtain ⟨j,hij,h⟩ := hit t
    exact (trial_iff _ _ _ _).mpr ⟨(i,j),by
      simp [strict,WitnessPairs.strict,hi'.ne,(hi'.trans hij).ne,hij],h⟩
  · intro t
    obtain ⟨j,hij,h⟩ := hit t
    exact (trial_iff _ _ _ _).mpr ⟨(i,j),by simp [reuse,WitnessPairs.pairs,hij.le],h⟩

theorem obstruction [NeZero N] (s : Size M B K) (hk : 2 ≤ K) (hr : r+2 ≤ N)
    (U : Fin r → ZMod M) :
    ∃ x : Fin N → ZMod M,
      (∀ i, ¬ oracle (reuse N) x i ∧ ¬ oracle (strict N) x i) ∧
      result (strict N) B K x U 0 ∧ result (reuse N) B K x U 0 := by
  have h2 : 2 ∣ M := by
    obtain ⟨a,ha⟩ := s.radix
    have hp : 1 ≤ a := by
      by_contra! hl
      rw [show a = 0 by omega,pow_zero] at ha
      omega
    exact dvd_trans (show 2 ∣ K by rw [ha]; exact Nat.pow_dvd_pow 2 hp) ⟨B,s.product⟩
  exact ⟨trap N U,fun i => ⟨negative s.modulus h2 _ _ i,negative s.modulus h2 _ _ i⟩,
    false_hit s hk hr U⟩

end FixedSeeds

end UnitFixedSeeds

-- ===== Opposite.lean =====
/-!
Negating an element in `ZMod M` sums its truncated high digits in `ZMod B`
to either `0` or `-1`.
-/
noncomputable section UnitOpposite
namespace Opposite
open Carry HashCollision

theorem pair {M B K : ℕ} [NeZero M] [NeZero B] (s : Size M B K) (u x : ZMod M) :
    (high K u x : ZMod B) + (high K u (-x) : ZMod B) = 0 ∨
    (high K u x : ZMod B) + (high K u (-x) : ZMod B) = -1 := by
  by_cases h0 : mult u * x = 0
  · left
    have hn : mult u * (-x) = 0 := by rw [mul_neg, h0, neg_zero]
    simp [high, h0, hn]
  · have hval : (mult u * x).val + (mult u * (-x)).val = K * B := by
      haveI : NeZero (mult u * x) := ⟨h0⟩
      rw [mul_neg, ZMod.val_neg_of_ne_zero (mult u * x), ← s.product]
      have hlt : (mult u * x).val < M := ZMod.val_lt _
      omega
    have hk : 0 < K := s.positive
    have hd1 : K * high K u x + low K u x = (mult u * x).val := Nat.div_add_mod _ _
    have hd2 : K * high K u (-x) + low K u (-x) = (mult u * (-x)).val := Nat.div_add_mod _ _
    have hr1 : low K u x < K := Nat.mod_lt _ hk
    have hr2 : low K u (-x) < K := Nat.mod_lt _ hk
    have hle : high K u x + high K u (-x) ≤ B := by nlinarith
    have hlt : B < high K u x + high K u (-x) + 2 := by nlinarith
    rcases (show high K u x + high K u (-x) = B ∨ high K u x + high K u (-x) + 1 = B by omega) with hB | hB
    · left
      rw [← Nat.cast_add, hB, ZMod.natCast_self]
    · right
      have hcast : ((high K u x : ZMod B) + (high K u (-x) : ZMod B)) + 1 = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_one, ← Nat.cast_add, hB, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hcast

end Opposite

end UnitOpposite

-- ===== SupportFill.lean =====
/-!
Filling a length-`N` sequence from a support `S` with prescribed initial entry `a ∈ S`
and at least three occurrences of every element of `S` in the remaining positions.
-/
noncomputable section UnitSupportFill
namespace SupportFill
open Finset

theorem fill {A : Type} {N : ℕ} [NeZero N] (S : Finset A) (a : A) (ha : a ∈ S)
    (hN : 3 * #S + 1 ≤ N) :
    ∃ x : Fin N → A, x 0 = a ∧ (∀ i, x i ∈ S) ∧
      ∀ (i : Fin N) (b c : A), b ∈ S → c ∈ S →
        ∃ j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x j = b ∧ x k = c := by
  classical
  have hcard : Fintype.card (↥S × Fin 3) ≤ Fintype.card (Fin (N - 1)) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let pos : ↥S × Fin 3 → Fin N := fun p => ⟨(e p).val + 1, by omega⟩
  have hpos_inj : Function.Injective pos := by
    intro p q h
    apply e.injective
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp [pos] at hval
    omega
  have hpos_ne_zero : ∀ p, pos p ≠ 0 := by
    intro p h
    have hval := congrArg Fin.val h
    simp [pos] at hval
  let x : Fin N → A := fun idx =>
    if h : ∃ p : ↥S × Fin 3, pos p = idx then (Classical.choose h).1.1 else a
  have hx0 : x 0 = a := by
    dsimp [x]
    rw [dif_neg]
    rintro ⟨p, hp⟩
    exact hpos_ne_zero p hp
  have hxS : ∀ i, x i ∈ S := by
    intro i
    dsimp [x]
    split_ifs with h
    · exact (Classical.choose h).1.2
    · exact ha
  have hxpos : ∀ p : ↥S × Fin 3, x (pos p) = p.1.1 := by
    intro p
    dsimp [x]
    have h : ∃ q : ↥S × Fin 3, pos q = pos p := ⟨p, rfl⟩
    rw [dif_pos h]
    have heq : Classical.choose h = p := hpos_inj (Classical.choose_spec h)
    rw [heq]
  refine ⟨x, hx0, hxS, ?_⟩
  intro i b c hb hc
  have hj_ex : ∃ r : Fin 3, i ≠ pos (⟨b, hb⟩, r) := by
    by_contra h
    push_neg at h
    have h01 : pos (⟨b, hb⟩, 0) = pos (⟨b, hb⟩, 1) := (h 0).symm.trans (h 1)
    have : (0 : Fin 3) = 1 := congrArg Prod.snd (hpos_inj h01)
    omega
  obtain ⟨rb, hrb⟩ := hj_ex
  set j := pos (⟨b, hb⟩, rb)
  have hk_ex : ∃ r : Fin 3, i ≠ pos (⟨c, hc⟩, r) ∧ j ≠ pos (⟨c, hc⟩, r) := by
    by_contra h
    push_neg at h
    have hall : ∀ r : Fin 3, pos (⟨c, hc⟩, r) = i ∨ pos (⟨c, hc⟩, r) = j := by
      intro r
      by_cases hi : i = pos (⟨c, hc⟩, r)
      · exact Or.inl hi.symm
      · exact Or.inr (h r hi).symm
    have hneq : ∀ r s : Fin 3, r ≠ s → pos (⟨c, hc⟩, r) ≠ pos (⟨c, hc⟩, s) := by
      intro r s hrs heq
      exact hrs (congrArg Prod.snd (hpos_inj heq))
    rcases hall 0 with h0 | h0 <;> rcases hall 1 with h1 | h1 <;> rcases hall 2 with h2 | h2
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
    · exact hneq 0 2 (by decide) (h0.trans h2.symm)
    · exact hneq 1 2 (by decide) (h1.trans h2.symm)
    · exact hneq 1 2 (by decide) (h1.trans h2.symm)
    · exact hneq 0 2 (by decide) (h0.trans h2.symm)
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
    · exact hneq 0 1 (by decide) (h0.trans h1.symm)
  obtain ⟨rc, hrc1, hrc2⟩ := hk_ex
  exact ⟨j, pos (⟨c, hc⟩, rc), hrb, hrc1, hrc2, hxpos _, hxpos _⟩

end SupportFill

end UnitSupportFill

-- ===== HashSupport.lean =====
/-!
For any list of queries (multiplier seed, required high-digit sum)
there is a small symmetric support of odd residues. For each query
it provides the complementary high digit for every opposite pair.
The same answers persist when the symbol 0 is added to the support.
-/
noncomputable section UnitHashSupport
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

end UnitHashSupport

-- ===== HashAdversary.lean =====
/-!
Each query gives the entire answer vector, both with and without
repeated indices. The requested high-digit sum can be arbitrary.
Two instances share the first token and all replies, but have opposite
answers at all positions for the original modulus.
-/
noncomputable section UnitHashAdversary
namespace HashAdversary
open Finset HashSupport HashReduction HashCollision Carry
variable {N B M K r : ℕ} [NeZero N] [NeZero B] [NeZero M]

abbrev Response (N : ℕ) := (Fin N → Prop) × (Fin N → Prop)
def full (N : ℕ) : Response N := (fun _ => True, fun _ => True)

def reply (K : ℕ) (x : Fin N → ZMod M) (q : Query M B) : Response N :=
  let ok := fun i j k => (high K q.1 (x i) : ZMod B) +
    high K q.1 (x j) + high K q.1 (x k) = q.2
  (fun i => ∃ j k, ok i j k,fun i => ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ok i j k)

def rich (S : Finset (ZMod M)) (x : Fin N → ZMod M) :=
  ∀ i b c, b ∈ S → c ∈ S →
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x j = b ∧ x k = c

omit [NeZero N] in
theorem replies (s : Size M B K) (hk : 2 ≤ K) (Q : Fin r → Query M B)
    (S : Finset (ZMod M)) (hS : support K Q ⊆ S) (hneg : ∀ y ∈ S, -y ∈ S)
    (x : Fin N → ZMod M) (hx : ∀ i, x i ∈ S) (hr : rich S x) (j : Fin r) :
    reply K x (Q j) = full N := by
  have hp (i : Fin N) : (reply K x (Q j)).2 i := by
    obtain ⟨z,hz,he⟩ := witness s hk Q j (x i)
    obtain ⟨a,b,hia,hib,hab,ha,hb⟩ := hr i (-(x i)) z (hneg _ (hx i)) (hS hz)
    exact ⟨a,b,hia,hib,hab,by dsimp only; rw [ha,hb]; exact he⟩
  apply Prod.ext
  · funext i
    obtain ⟨a,b,_,_,_,h⟩ := hp i
    exact propext (iff_true_intro (show (reply K x (Q j)).1 i from ⟨a,b,h⟩))
  · funext i
    exact propext (iff_true_intro (hp i))

theorem indistinguishable (s : Size M B K) (hk : 2 ≤ K) (hn : 12*r+10 ≤ N)
    (Q : Fin r → Query M B) :
    ∃ x y : Fin N → ZMod M, x 0 = 1 ∧ y 0 = 1 ∧
    (∀ j, reply K x (Q j) = full N ∧ reply K y (Q j) = full N) ∧
    ∀ i, (¬ oracle (reuse N) x i ∧ ¬ oracle (strict N) x i) ∧
      oracle (reuse N) y i ∧ oracle (strict N) y i := by
  let S := support K Q
  let T := insert (0:ZMod M) S
  have hs : S ⊆ T := subset_insert _ _
  have ha : #S ≤ 4*r+2 := bound K Q
  have hb : #T ≤ #S+1 := card_insert_le _ _
  have hns (z) (hz : z ∈ S) : -z ∈ S := HashSupport.neg K Q z hz
  have hnt (z) (hz : z ∈ T) : -z ∈ T := by
    rcases mem_insert.mp hz with rfl|h
    · simp [T]
    · exact hs (hns _ h)
  obtain ⟨x,hx₀,hx,hx'⟩ := SupportFill.fill (N:=N) S 1 (one K Q) (by omega)
  obtain ⟨y,hy₀,hy,hy'⟩ := SupportFill.fill (N:=N) T 1 (hs (one K Q)) (by omega)
  refine ⟨x,y,hx₀,hy₀,fun j => ⟨replies s hk Q S (Subset.refl _) hns x hx hx' j,
    replies s hk Q T hs hnt y hy hy' j⟩,?_⟩
  intro i
  have hf (P : Policy N) : ¬ oracle P x i := by
    rintro ⟨p,_,hp⟩
    let h2 := (parity s hk).2
    have he := congrArg (ZMod.castHom h2 (ZMod 2)) hp
    rw [map_add,map_add,map_zero,odd s hk h2 Q _ (hx _),odd s hk h2 Q _ (hx _),
      odd s hk h2 Q _ (hx _)] at he
    exact (by decide : (1:ZMod 2)+1+1 ≠ 0) he
  obtain ⟨a,b,hia,hib,hab,h₁,h₂⟩ := hy' i (-y i) 0 (hnt _ (hy i)) (mem_insert_self _ _)
  have he : y i+y a+y b = 0 := by rw [h₁,h₂,add_neg_cancel,add_zero]
  exact ⟨⟨hf _,hf _⟩,(usual y i).mpr ⟨a,b,he⟩,(distinct y i).mpr ⟨a,b,hia,hib,hab,he⟩⟩

end HashAdversary

end UnitHashAdversary

-- ===== HashAdaptive.lean =====
/-!
A deterministic decision tree can use every previous vector of replies
to choose the next odd multiplier and the requested sum. It also sees
the original symbol at the target row. There is no other input access.
-/
noncomputable section UnitHashAdaptive
namespace HashAdaptive
open HashSupport HashAdversary HashCollision HashReduction Carry
variable {N B M K r : ℕ}

inductive Tree (N M B : ℕ) : ℕ → Type
  | leaf (p : Prop) : Tree N M B 0
  | ask {d : ℕ} (q : Query M B) (f : Response N → Tree N M B d) : Tree N M B (d+1)

def play (K : ℕ) (x : Fin N → ZMod M) : {d : ℕ} → Tree N M B d → Prop
  | _, .leaf p => p
  | _, .ask q f => play K x (f (reply K x q))

def path : {d : ℕ} → Tree N M B d → Fin d → Query M B
  | _, .leaf _ => Fin.elim0
  | _, .ask q f => Fin.cons q (path (f (full N)))

theorem same (T : Tree N M B r) (x y : Fin N → ZMod M)
    (h : ∀ j, reply K x (path T j) = full N ∧ reply K y (path T j) = full N) :
    play K x T ↔ play K y T := by
  induction T with
  | leaf => rfl
  | ask q f ih =>
    have hh : reply K x q = full N ∧ reply K y q = full N := h 0
    rw [play,play,hh.1,hh.2]
    exact ih _ fun j => by simpa only [path, Fin.cons_succ] using h j.succ

theorem lower [NeZero N] [NeZero M] [NeZero B] (s : Size M B K)
    (hk : 2 ≤ K) (A : ZMod M → Tree N M B r) (P : Policy N)
    (hp : P = reuse N ∨ P = strict N)
    (correct : ∀ x : Fin N → ZMod M, play K x (A (x 0)) ↔ oracle P x 0) :
    N < 12*r+10 := by
  by_contra! hN
  obtain ⟨x,y,hx,hy,hr,h⟩ := indistinguishable s hk hN (path (A 1))
  have hx' := correct x
  have hy' := correct y
  rw [hx] at hx'
  rw [hy] at hy'
  have hxy := hx'.symm.trans ((same (A 1) x y hr).trans hy')
  rcases hp with rfl|rfl
  · exact (h 0).1.1 (hxy.mpr (h 0).2.1)
  · exact (h 0).1.2 (hxy.mpr (h 0).2.2)

theorem translated [NeZero B] (hb : ∃ b, B = 2^b) (u : ZMod M)
    (x : Fin N → ZMod M) (c : Fin 3) (i : Fin N) :
    (reply K x (u,-(c.val : ZMod B))).1 i ↔
      oracle (reuse N) (fun j => hashed B K u c (x j)) i := by
  rw [usual]
  have h3 := ZMod.mul_inv_of_unit 3 (DyadicShift.unitThree hb)
  apply exists_congr
  intro j
  apply exists_congr
  intro k
  change (high K u (x i) : ZMod B) + high K u (x j) + high K u (x k) = -(c.val:ZMod B) ↔ _
  rw [← add_eq_zero_iff_eq_neg]
  unfold hashed
  apply iff_of_eq
  congr 1
  linear_combination -(c.val:ZMod B) * h3

end HashAdaptive

end UnitHashAdaptive

-- ===== UniversalScalar.lean =====
noncomputable section UnitUniversalScalar
namespace UniversalScalar

theorem bound {N : ℕ} (h : 32 ≤ N) :
    ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * ((5 : ℝ) / N) ^ (10 * N)) < 1 := by
  have hN : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hpair : ((5 : ℝ) / N) ^ 2 ≤ 1 / (N : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
    nlinarith
  have hpow : ((5 : ℝ) / N) ^ (10 * N) ≤ (1 / (N : ℝ)) ^ (5 * N) := by
    have h10 : 10 * N = 2 * (5 * N) := by omega
    rw [h10, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hpair (5 * N)
  have hmul :
      ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * ((5 : ℝ) / N) ^ (10 * N)) ≤
        ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * (1 / (N : ℝ)) ^ (5 * N)) := by
    gcongr
  have hcancel :
      ((N : ℝ) ^ 4) ^ N * ((N : ℝ) * (1 / (N : ℝ)) ^ (5 * N)) = (N : ℝ) / (N : ℝ) ^ N := by
    rw [← pow_mul, one_div_pow, show 5 * N = 4 * N + N by omega, pow_add]
    field_simp [hNne]
  have hlt : (N : ℝ) / (N : ℝ) ^ N < 1 := by
    rw [div_lt_one (pow_pos hNpos N)]
    have hpow_lt : (N : ℝ) ^ 1 < (N : ℝ) ^ N :=
      pow_lt_pow_right₀ (by linarith) (by omega)
    simpa using hpow_lt
  exact lt_of_le_of_lt (hmul.trans_eq hcancel) hlt

end UniversalScalar

end UnitUniversalScalar

-- ===== UniversalList.lean =====
/-!
A union bound gives an input-independent list of linear length. This
existence result matches the order of the lower bound for lists. It
does not give a fast deterministic procedure for finding the list.
-/
noncomputable section UnitUniversalList
namespace UniversalList
open Finset HashReduction HashCollision
open scoped Classical
variable {N : ℕ} [NeZero N]

theorem exists_list (hn : ∃ b, N = 2^b) (hN : 32 ≤ N) (P : Policy N) :
    ∃ U : Fin (10*N) → ZMod (N^4), ∀ (x : Fin N → ZMod (N^4)) (i : Fin N),
      result P (N^3) N x U i ↔ oracle P x i := by
  let Ω := ZMod (N^4)
  let f := fun x : Fin N → Ω => errors P (N^3) N (10*N) x
  let d : ℝ := (((N^4:ℕ):ℝ)^(10*N))
  let p : ℝ := (N:ℝ) * ((5:ℝ)/N)^(10*N)
  have hs : Size (N^4) (N^3) N := by
    refine ⟨?_,hn,by ring⟩
    obtain ⟨b,hb⟩ := hn
    exact ⟨b*3,by rw [hb,pow_mul]⟩
  have hw (i : Fin N) : #(P i) ≤ N*N := by simpa using card_le_univ (P i)
  have hd : 0 < d := by unfold d; positivity
  have he (x : Fin N → Ω) : (#(f x):ℝ) ≤ p*d := by
    have hp := probability P hs (10*N) x hw
    have hq : (5:ℝ)*((N*N:ℕ):ℝ)/((N^3:ℕ):ℝ) = 5/(N:ℝ) := by
      push_cast
      have hz : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      field_simp
    rw [hq] at hp
    exact (div_le_iff₀ hd).mp hp
  have hv : (((#(univ.biUnion f)):ℕ):ℝ) < d := by
    calc
      _ ≤ ((∑ x, #(f x):ℕ):ℝ) := by exact_mod_cast (card_biUnion_le (s:=univ) (t:=f))
      _ ≤ ∑ _ : Fin N → Ω, p*d := by rw [Nat.cast_sum]; exact sum_le_sum (fun x _ => he x)
      _ = ((N:ℝ)^4)^N * p * d := by
        simp only [Ω,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul]
        push_cast
        ring
      _ < d := by simpa only [one_mul] using mul_lt_mul_of_pos_right (UniversalScalar.bound hN) hd
  have hcard : #(univ.biUnion f) < #(univ : Finset (Fin (10*N) → Ω)) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    change _ < Fintype.card (ZMod (N^4)) ^ (10*N)
    rw [ZMod.card]
    unfold d at hv
    exact_mod_cast hv
  obtain ⟨U,_,hu⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨U,?_⟩
  intro x i
  by_contra hfail
  exact hu (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,i,hfail⟩⟩)

end UniversalList

end UnitUniversalList

-- ===== Verify.lean =====
section UnitVerify
#check HashReduction.probability
#check HashReduction.cubic
#check FixedSeeds.obstruction
#check HashAdaptive.lower
#check UniversalList.exists_list
#print axioms DyadicShift.exists_mul
#print axioms DyadicShift.unit
#print axioms DyadicSplit.split
#print axioms Carry.test_iff
#print axioms Carry.survives
#print axioms Carry.window
#print axioms CarryExceptional.short
#print axioms CarryExceptional.avoid
#print axioms OrbitPacking.count
#print axioms HashCollision.bound
#print axioms WitnessPairs.twice
#print axioms WitnessPairs.twice_strict
#print axioms RepeatBound.probability
#print axioms HashReduction.usual
#print axioms HashReduction.distinct
#print axioms HashReduction.no_false_negative
#print axioms HashReduction.per_output
#print axioms HashReduction.probability
#print axioms HashReduction.cubic
#print axioms FixedSeeds.obstruction
#print axioms HashSupport.witness
#print axioms HashAdversary.indistinguishable
#print axioms HashAdaptive.translated
#print axioms HashAdaptive.lower
#print axioms UniversalList.exists_list

end UnitVerify
