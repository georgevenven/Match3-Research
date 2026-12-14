import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Depth-preserving Boolean to one-witness Match3

This standalone development uses Lean and mathlib 4.24.0.
See WitnessBridge at the end for statements in the PosFree matrix model.
All inputs have n rows. Indices may be reused. Set M = n^4 with n ≥ 4,
L = ceil(log2 n), D = 24*L and r = 12*L. WitnessBridge.params supplies
a suitable prime p. A uniform sequence U of r independent pairs in
ZMod p selects one network of the same depth as the exact Boolean solver.
The probability of any failure on any one fixed input is ≤ 1/n^3.
0 denotes absence, 1 denotes unresolved, and 2+M*v+w packs two partner
values. Every packed output is correct. The polylogarithmic factor in
the full resource product is lanes(r,D)^2, including padded jobs.
The witness decoder and its row-local computations are arbitrary local
maps, as in PosFree. The proof assumes an exact Boolean solver.
-/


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

-- ===== CubicTags.lean =====
section UnitCubicTags
namespace CubicTags

def encode (C b t c h x s : ℕ) := (3*(x%b + 3*b*s) + C - (t%b+c*b + 3*b*h)) % C

theorem test {C b t c h x y z r s u : ℕ} (hb : 0 < b) (hc : 90*b ≤ C) (h₁ : c < 3) (h₂ : h < 10)
    (hr : r ≤ 3) (hs : s ≤ 3) (hu : u ≤ 3) :
    (encode C b t c h x r + encode C b t c h y s + encode C b t c h z u) % C = 0 ↔
      x%b + y%b + z%b = t%b + c*b ∧ r+s+u = h := by
  have hx := Nat.mod_lt x hb
  have hy := Nat.mod_lt y hb
  have hz := Nat.mod_lt z hb
  have ht := Nat.mod_lt t hb
  have hcb : c * b ≤ 2 * b := Nat.mul_le_mul_right b (by omega)
  have hhb : 3 * b * h ≤ 3 * b * 9 := Nat.mul_le_mul_left (3 * b) (by omega)
  have hrb : 3 * b * r ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hr
  have hsb : 3 * b * s ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hs
  have hub : 3 * b * u ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hu
  let px := x % b + 3 * b * r
  let py := y % b + 3 * b * s
  let pz := z % b + 3 * b * u
  let q := t % b + c * b + 3 * b * h
  have hq : q < 30 * b := by dsimp only [q]; omega
  have hpx : px < 10 * b := by dsimp only [px]; omega
  have hpy : py < 10 * b := by dsimp only [py]; omega
  have hpz : pz < 10 * b := by dsimp only [pz]; omega
  have hL : 3 * (px + py + pz) < C := by omega
  have hR : 3 * q < C := by omega
  have hmod :
      encode C b t c h x r + encode C b t c h y s + encode C b t c h z u ≡
        (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) [MOD C] := by
    unfold encode
    exact ((Nat.mod_modEq _ C).add (Nat.mod_modEq _ C)).add (Nat.mod_modEq _ C)
  have hsum :
      (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) + 3 * q =
        3 * (px + py + pz) + 3 * C := by omega
  constructor
  · intro h0
    have h0' : encode C b t c h x r + encode C b t c h y s + encode C b t c h z u ≡ 0 [MOD C] := by
      simpa [Nat.ModEq] using h0
    have hS0 : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) ≡ 0 [MOD C] :=
      hmod.symm.trans h0'
    have hadd : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) + 3 * q ≡ 0 + 3 * q [MOD C] :=
      hS0.add_right (3 * q)
    rw [hsum, Nat.zero_add] at hadd
    have hLR : 3 * (px + py + pz) ≡ 3 * q [MOD C] := by
      have h3C : 3 * (px + py + pz) + 3 * C ≡ 3 * (px + py + pz) [MOD C] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact h3C.symm.trans hadd
    have heqLR : 3 * (px + py + pz) = 3 * q := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hR] at hLR
      exact hLR
    have heq : x % b + y % b + z % b + 3 * b * (r + s + u) = t % b + c * b + 3 * b * h := by
      dsimp only [px, py, pz, q] at heqLR
      have hmul : 3 * b * (r + s + u) = 3 * b * r + 3 * b * s + 3 * b * u := by
        rw [Nat.mul_add, Nat.mul_add]
      omega
    have hrsu : r + s + u = h := by
      rcases lt_trichotomy (r + s + u) h with hlt | heq' | hgt
      · have hle : 3 * b * (r + s + u + 1) ≤ 3 * b * h := Nat.mul_le_mul_left (3 * b) hlt
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      · exact heq'
      · have hle : 3 * b * (h + 1) ≤ 3 * b * (r + s + u) := Nat.mul_le_mul_left (3 * b) hgt
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
    refine ⟨?_, hrsu⟩
    rw [hrsu] at heq
    omega
  · rintro ⟨hxyz, hrsu⟩
    have hmul : 3 * b * (r + s + u) = 3 * b * r + 3 * b * s + 3 * b * u := by
      rw [Nat.mul_add, Nat.mul_add]
    have hpeq : px + py + pz = q := by
      dsimp only [px, py, pz, q]
      rw [← hrsu]
      omega
    have hS : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) = 3 * C := by omega
    rw [Nat.ModEq] at hmod
    rw [hmod, hS, Nat.mul_mod_left]

theorem carry {b : ℕ} (hb : 0 < b) (x y z t : ℕ) :
    (x+y+z)%b = t%b ↔ ∃ c : Fin 3, x%b + y%b + z%b = t%b + c.val*b := by
  have hmod : (x + y + z) % b = (x % b + y % b + z % b) % b :=
    (((Nat.mod_modEq x b).add (Nat.mod_modEq y b)).add (Nat.mod_modEq z b)).symm
  rw [hmod]
  constructor
  · intro heq
    have hx := Nat.mod_lt x hb
    have hy := Nat.mod_lt y hb
    have hz := Nat.mod_lt z hb
    have hlt : (x % b + y % b + z % b) / b < 3 :=
      Nat.div_lt_of_lt_mul (by omega)
    refine ⟨⟨(x % b + y % b + z % b) / b, hlt⟩, ?_⟩
    have hdiv := Nat.div_add_mod (x % b + y % b + z % b) b
    rw [heq, Nat.mul_comm] at hdiv
    dsimp only
    omega
  · rintro ⟨c, hc⟩
    rw [hc, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem unique {b : ℕ} (hb : 0 < b) (x y z t : ℕ) (c d : Fin 3)
    (hc : x%b + y%b + z%b = t%b + c.val*b) (hd : x%b + y%b + z%b = t%b + d.val*b) : c = d := by
  have hmul : c.val * b = d.val * b := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hb hmul)

end CubicTags

end UnitCubicTags

-- ===== TaggedOracle.lean =====
/-!
A single unweighted count oracle with modulus C does all the work.
For fixed b, t and labels, three small-sum cases and ten label sums
cover the whole input. The labels never change the witness policy.
-/
noncomputable section UnitTaggedOracle
namespace TaggedOracle
open Finset CountOracle
open scoped Classical
variable {N C b : ℕ} {r : Rule N} {O : Oracle N}

def ask (O : Oracle N) (C b t : ℕ) (x s : Fin N → ℕ) (h : ℕ) (i : Fin N) :=
  ∑ c : Fin 3, O (fun j => CubicTags.encode C b t c.val h (x j) (s j)) i

theorem ask_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t : ℕ) (x s : Fin N → ℕ) (hs : ∀ j, s j ≤ 3) (h : ℕ) (hh : h < 10) (i : Fin N) :
    ask O C b t x s h i =
      qty r (fun i j k => CountOracle.add x i j k % b = t%b ∧ CountOracle.add s i j k = h) i := by
  let f := fun c : Fin 3 => fun i j k : Fin N =>
    x i%b + x j%b + x k%b = t%b+c.val*b ∧ CountOracle.add s i j k = h
  have hone (c : Fin 3) : O (fun j => CubicTags.encode C b t c.val h (x j) (s j)) i =
      qty r (f c) i := by
    rw [ho (fun j => CubicTags.encode C b t c.val h (x j) (s j)) (fun j => Nat.mod_lt _ (by omega : 0 < C))]
    unfold spec
    congr 1
    funext l j k
    exact propext (CubicTags.test hb hc c.isLt hh (hs l) (hs j) (hs k))
  unfold ask
  simp_rw [hone]
  refine qty_union univ r f _ i ?_ ?_
  · intro j k
    simp only [CountOracle.add,CubicTags.carry hb,mem_univ,true_and,f]
    constructor
    · rintro ⟨⟨c,he⟩,hg⟩
      exact ⟨c,⟨he,hg⟩,fun d hd => CubicTags.unique hb _ _ _ _ d c hd.1 he⟩
    · rintro ⟨c,⟨he,hg⟩,_⟩
      exact ⟨⟨c,he⟩,hg⟩
  · intro c _ j k he
    exact ⟨(CubicTags.carry hb _ _ _ _).mpr ⟨c,he.1⟩,he.2⟩

def probe (O : Oracle N) (C b t : ℕ) (x : Fin N → ℕ) :=
  ask O C b t x (fun _ => 0) 0

theorem probe_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t : ℕ) (x : Fin N → ℕ) : probe O C b t x = hits r x t b := by
  funext i
  rw [probe,ask_eq ho hb hc _ _ _ (fun _ => by decide) _ (by decide)]
  simp [hits,CountOracle.add]

def code (u v y : ℕ) := if y = u then 1 else if y = v then 3 else 0
def target (u v : ℕ) := if u = v then 2 else 4

theorem pair (u v a b : ℕ) (hu : u ≤ v) :
    code u v a + code u v b = target u v ↔ min a b = u ∧ max a b = v := by
  unfold code target
  split_ifs <;> omega

theorem code_bound (u v y : ℕ) : code u v y ≤ 3 := by unfold code; split_ifs <;> decide

def pairs (p : ℕ) := ((range p) ×ˢ (range p)).filter fun z => z.1 ≤ z.2

def tags (x : Fin N → ℕ) (p : ℕ) (z : ℕ × ℕ) (j : Fin N) := code z.1 z.2 (x j%p)

def bucket (x : Fin N → ℕ) (t b p : ℕ) (z : ℕ × ℕ) : Rule N := fun i j k =>
  (x i + z.1 + z.2)%p = t%p ∧ CountOracle.add x i j k % b = t%b ∧
  min (x j%p) (x k%p) = z.1 ∧ max (x j%p) (x k%p) = z.2

/-- Each row uses its own label to choose one of the ten precomputed
outputs. There are at most 30 oracle calls per pair of residue classes. -/
def entry (O : Oracle N) (C b t p : ℕ) (x : Fin N → ℕ) (z : ℕ × ℕ) (i : Fin N) :=
  if (x i+z.1+z.2)%p = t%p then
    ask O C b t x (tags x p z) (tags x p z i + target z.1 z.2) i else 0

theorem entry_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t p : ℕ) (x : Fin N → ℕ) (z : ℕ × ℕ) (hz : z ∈ pairs p) (i : Fin N) :
    entry O C b t p x z i = qty r (bucket x t b p z) i := by
  have hu := (mem_filter.mp hz).2
  have hs (j) : tags x p z j ≤ 3 := code_bound _ _ _
  have hh : tags x p z i + target z.1 z.2 < 10 := by
    have := hs i; unfold target; split <;> omega
  unfold entry
  split
  · rename_i h
    rw [ask_eq ho hb hc t x _ hs _ hh]
    unfold qty
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    have he : CountOracle.add (tags x p z) i j k = tags x p z i + target z.1 z.2 ↔
        min (x j%p) (x k%p) = z.1 ∧ max (x j%p) (x k%p) = z.2 := by
      rw [CountOracle.add,add_assoc,add_right_inj]
      exact pair _ _ _ _ hu
    simp only [he,bucket,h,true_and]
  · rename_i h; simp [qty,bucket,h]

def refineCount (O : Oracle N) (C b t p : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  ∑ z ∈ pairs p, entry O C b t p x z i

theorem sum_sorted (x y z p : ℕ) :
    (x + min (y%p) (z%p) + max (y%p) (z%p)) % p = (x+y+z)%p := by
  rw [add_assoc,min_add_max,← add_assoc]
  exact ((Nat.ModEq.refl _).add (Nat.mod_modEq y p)).add (Nat.mod_modEq z p)

theorem refine_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (t p : ℕ) (hp : 0 < p) (x : Fin N → ℕ) : refineCount O C b t p x = both r x t b p := by
  funext i
  unfold refineCount
  rw [sum_congr (s₂:=pairs p) rfl (g:=fun z => qty r (bucket x t b p z) i)
    (fun z hz => entry_eq ho hb hc _ _ x z hz i)]
  have ret (z) (j k) (h : bucket x t b p z i j k) : CountOracle.add x i j k % b = t%b ∧
      CountOracle.add x i j k % p = t%p := by
    refine ⟨h.2.1,?_⟩
    rw [CountOracle.add,← sum_sorted, h.2.2.1,h.2.2.2]
    exact h.1
  refine qty_union (pairs p) r (bucket x t b p) _ i ?_ (fun z _ j k => ret z j k)
  intro j k
  constructor
  · rintro ⟨h₁,h₂⟩
    let a := x j%p
    let b' := x k%p
    refine ⟨(min a b',max a b'),⟨?_,?_,h₁,rfl,rfl⟩,?_⟩
    · have ha : a < p := Nat.mod_lt _ hp
      have hb' : b' < p := Nat.mod_lt _ hp
      simp only [pairs,mem_filter,mem_product,mem_range]
      omega
    · exact (sum_sorted _ _ _ _).trans h₂
    · intro z hz; exact Prod.ext hz.2.2.2.1.symm hz.2.2.2.2.symm
  · rintro ⟨z,⟨_,h⟩,_⟩; exact ret z j k h

end TaggedOracle

end UnitTaggedOracle

-- ===== SameMask.lean =====
/-!
A pointwise relabeling and a row-local decoder for a one-partner mask.
Each input to the Boolean oracle has the original length and modulus.
The predicate f may even vary among copies of a value.
-/
noncomputable section UnitSameMask
namespace SameMask
open TaggedOracle
variable {N M : ℕ}

abbrev Boolean (N : ℕ) := (Fin N → ℕ) → Fin N → Prop

def Hit (M : ℕ) (x : Fin N → ℕ) (i j k : Fin N) :=
  (x i + x j + x k) % M = 0

def Correct (M : ℕ) (O : Boolean N) : Prop :=
  ∀ x : Fin N → ℕ, (∀ i, x i < M) → ∀ i, O x i ↔ ∃ j k, Hit M x i j k

def Mask (M : ℕ) (x : Fin N → ℕ) (f : Fin N → Bool) (i : Fin N) :=
  ∃ j k, f j = true ∧ Hit M x i j k

def label (b x : ℕ) (f : Bool) := 2*(x/b) + f.toNat

def flag (b u v x : ℕ) (f : Bool) := code u v (label b x f)

def head (M b x u v w c : ℕ) := x/b + u/2 + v/2 + c = (w*M)/b

abbrev Job := Fin 360 × Fin 360 × Fin 3 × Fin 3 × Fin 3

def shift (r : Fin 3) := if r.val = 2 then 3 else r.val

def query (M : ℕ) (q : Job) (x : ℕ) (f : Bool) : ℕ :=
  let (u,v,w,c,r) := q
  CubicTags.encode M (M/90) (w.val*M) c.val (shift r + target u.val v.val)
    x (flag (M/90) u.val v.val x f)

def read (M x : ℕ) (f : Bool) (ans : Job → Prop) : Prop :=
  ∃ (u v : Fin 360) (w c r : Fin 3), u.val ≤ v.val ∧
    (u.val%2 = 1 ∨ v.val%2 = 1) ∧ head M (M/90) x u.val v.val w.val c.val ∧
    shift r = flag (M/90) u.val v.val x f ∧ ans (u,v,w,c,r)

theorem valid (hm : 0 < M) (q : Job) (x : ℕ) (f : Bool) : query M q x f < M := by
  rcases q with ⟨u,v,w,c,r⟩
  exact Nat.mod_lt _ hm

private theorem digits {b x y z t c : ℕ} (hb : 0 < b)
    (hl : x%b + y%b + z%b = t%b+c*b) :
    x+y+z = t ↔ x/b + y/b + z/b + c = t/b := by
  have h1 := Nat.mod_add_div x b
  have h2 := Nat.mod_add_div y b
  have h3 := Nat.mod_add_div z b
  have h4 := Nat.mod_add_div t b
  rw [Nat.mul_comm c b] at hl
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hb
    simp only [Nat.mul_add]
    omega
  · intro h
    have hz := congrArg (fun a => b*a) h
    simp only [Nat.mul_add] at hz
    omega

private theorem label_info {b x : ℕ} (f : Bool) :
    label b x f / 2 = x/b ∧ (label b x f%2=1 ↔ f = true) := by
  cases f <;> simp [label]
  omega

private theorem size (hm : 90 ≤ M) {x : ℕ} (hx : x < M) (f : Bool) :
    label (M/90) x f < 360 := by
  have hg : x / (M/90) < 180 := Nat.div_lt_of_lt_mul (by omega)
  cases f <;> simp only [label,Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem shift_flag (b u v x : ℕ) (f : Bool) : ∃ r, shift r = flag b u v x f := by
  unfold flag code
  split
  · exact ⟨1,rfl⟩
  · split
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩

private theorem bucket (hm : 90 ≤ M) (x : Fin N → ℕ) (f : Fin N → Bool)
    (i j k : Fin N) (u v : Fin 360) (w c r : Fin 3)
    (huv : u.val ≤ v.val) (hr : shift r = flag (M/90) u.val v.val (x i) (f i)) :
    Hit M (fun l => query M (u,v,w,c,r) (x l) (f l)) i j k ↔
      x i%(M/90) + x j%(M/90) + x k%(M/90) = (w.val*M)%(M/90) + c.val*(M/90) ∧
      min (label (M/90) (x j) (f j)) (label (M/90) (x k) (f k)) = u.val ∧
      max (label (M/90) (x j) (f j)) (label (M/90) (x k) (f k)) = v.val := by
  have hs : shift r + target u.val v.val < 10 := by
    unfold shift target; split_ifs <;> omega
  simp only [Hit,query,flag] at *
  rw [CubicTags.test (by omega) (by omega) c.isLt hs (code_bound _ _ _)
    (code_bound _ _ _) (code_bound _ _ _),hr,add_assoc (code _ _ _),add_right_inj,pair _ _ _ _ huv]

theorem exact_mask (hm : 90 ≤ M) (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (f : Fin N → Bool) (i : Fin N) :
    read M (x i) (f i) (fun q => O (fun j => query M q (x j) (f j)) i) ↔ Mask M x f i := by
  have hb : 0 < M/90 := by omega
  constructor
  · rintro ⟨u,v,w,c,r,hu,hmark,hhead,hr,hq⟩
    obtain ⟨j,k,jk⟩ := (ho _ (fun l => valid (by omega) _ (x l) (f l)) i).mp hq
    obtain ⟨hl,hu',hv'⟩ := (bucket hm x f i j k u v w c r hu hr).mp jk
    have hj := label_info (b:=M/90) (x:=x j) (f j)
    have hk := label_info (b:=M/90) (x:=x k) (f k)
    unfold head at hhead
    have he : x i+x j+x k=w.val*M := (digits hb hl).mpr (by omega)
    have hf : f j=true ∨ f k=true := by rw [← hj.2, ← hk.2]; omega
    rcases hf with fj | fk
    · exact ⟨j,k,fj,by rw [Hit,he,Nat.mul_mod_left]⟩
    · exact ⟨k,j,fk,by rw [Hit,add_right_comm,he,Nat.mul_mod_left]⟩
  · rintro ⟨j,k,fj,hjk⟩
    let a := label (M/90) (x j) (f j)
    let d := label (M/90) (x k) (f k)
    have ha : a < 360 := size hm (hx j) _
    have hd : d < 360 := size hm (hx k) _
    let u : Fin 360 := ⟨min a d,by omega⟩
    let v : Fin 360 := ⟨max a d,by omega⟩
    have huv : u.val ≤ v.val := by dsimp only [u,v];omega
    unfold Hit at hjk
    let w : Fin 3 := ⟨(x i+x j+x k)/M,Nat.div_lt_of_lt_mul (by
      have := hx i; have := hx j; have := hx k; omega)⟩
    have he : x i+x j+x k=w.val*M := by
      have := Nat.mod_add_div (x i+x j+x k) M
      rw [hjk,zero_add,Nat.mul_comm] at this
      exact this.symm
    obtain ⟨c,hl⟩ := (CubicTags.carry hb (x i) (x j) (x k) (w.val*M)).mp
      (congrArg (fun n => n%(M/90)) he)
    obtain ⟨r,hr⟩ := shift_flag (M/90) u.val v.val (x i) (f i)
    have hj : a/2=x j/(M/90) ∧ (a%2=1 ↔ f j=true) := label_info _
    have hk : d/2=x k/(M/90) ∧ (d%2=1 ↔ f k=true) := label_info _
    refine ⟨u,v,w,c,r,huv,?_,?_,hr,?_⟩
    · have hmj := hj.2.mpr fj
      dsimp only [u,v]; omega
    · have := (digits hb hl).mp he
      dsimp only [head,u,v]; omega
    · refine (ho _ (fun l => valid (by omega) (u,v,w,c,r) (x l) (f l)) i).mpr ⟨j,k,?_⟩
      exact (bucket hm x f i j k u v w c r huv hr).mpr ⟨hl,rfl,rfl⟩

/-- At very small moduli, a row can reconstruct membership directly. -/
def probe (M v x : ℕ) := if x = v then M-2 else 1

theorem probe_correct (hm : 3 < M) (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (i : Fin N) (v : ℕ) :
    x i = v ∨ O (probe M v ∘ x) i ↔ ∃ j, x j = v := by
  rw [ho _ (fun j => by simp only [Function.comp_apply,probe]; split <;> omega)]
  constructor
  · rintro (hx | ⟨j,k,h⟩)
    · exact ⟨i,hx⟩
    · by_contra! e
      simp only [Hit,Function.comp_apply,probe,if_neg (e _)] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      contradiction
  · rintro ⟨j,hj⟩
    by_cases h : x i = v
    · exact .inl h
    · refine .inr ⟨i,j,?_⟩
      simp only [Hit,Function.comp_apply,probe,if_neg h,if_pos hj]
      rw [show 1+1+(M-2)=M by omega, Nat.mod_self]

def tinyRead (M x : ℕ) (F : ℕ → Bool) (ans : Fin 90 → Prop) : Prop :=
  ∃ v w : Fin 90, (x = v.val ∨ ans v) ∧ (x = w.val ∨ ans w) ∧ F v.val = true ∧
    (x+v.val+w.val)%M = 0

theorem tiny (hm : 3 < M) (hl : M ≤ 90) (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (F : ℕ → Bool) (i : Fin N) :
    tinyRead M (x i) F (fun v => O (probe M v.val ∘ x) i) ↔ Mask M x (F ∘ x) i := by
  simp only [tinyRead,probe_correct hm O ho]
  constructor
  · rintro ⟨v,w,⟨j,hj⟩,⟨k,hk⟩,hF,hw⟩
    exact ⟨j,k,by simpa only [Function.comp_apply,hj] using hF,by simpa only [Hit,hj,hk] using hw⟩
  · rintro ⟨j,k,hf,he⟩
    exact ⟨⟨x j,(hx j).trans_le hl⟩,⟨x k,(hx k).trans_le hl⟩,⟨j,rfl⟩,⟨k,rfl⟩,hf,he⟩

theorem jobs : Fintype.card Job = 3499200 := by
  simp only [Job,Fintype.card_prod,Fintype.card_fin]

end SameMask

end UnitSameMask

-- ===== ReadBits.lean =====
/-!
The single-row decoder accepts precisely a singleton set. It sees
only the two Boolean replies for each bit of the candidate.
-/
noncomputable section UnitReadBits
namespace ReadBits
open Finset
open scoped Classical
variable {D : ℕ}

theorem eq_word {v w : ℕ} (hv : v < 2^D) (hw : w < 2^D)
    (he : ∀ j : Fin D, v.testBit j.val = w.testBit j.val) : v=w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j < D
  · exact he ⟨j,b⟩
  · have ht : 2^D ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt (hv.trans_le ht),
      Nat.div_eq_of_lt (hw.trans_le ht)]

def unpack (s : Fin D → Bool) : ℕ :=
  if h : ∃ x : ℕ, x < 2^D ∧ ∀ j : Fin D, x.testBit j.val = s j then h.choose else 0

theorem unpack_word {x : ℕ} (hx : x < 2^D) :
    unpack (fun j : Fin D => x.testBit j.val) = x := by
  have h : ∃ v : ℕ, v < 2^D ∧ ∀ j : Fin D, v.testBit j.val = x.testBit j.val :=
    ⟨x,hx,fun _ => rfl⟩
  rw [unpack,dif_pos h]
  exact eq_word h.choose_spec.1 hx h.choose_spec.2

abbrev Bits (D : ℕ) := Fin D → Bool → Prop
def answers (S : Finset ℕ) (D : ℕ) : Bits D :=
  fun j b => ∃ v ∈ S, v.testBit j.val = b

def pattern (y : Bits D) (j : Fin D) := decide (y j true)

def read (y : Bits D) : Option ℕ :=
  if ∀ j b, y j b ↔ pattern y j = b then some (unpack (pattern y)) else none

theorem read_iff {S : Finset ℕ} {x : ℕ} (hD : 0 < D) (hs : ∀ v ∈ S, v < 2^D) :
    read (answers S D) = some x ↔ S = {x} := by
  constructor
  · unfold read
    split
    · rename_i h
      have h0 : ∀ v ∈ S, pattern (answers S D) = fun j => v.testBit j.val :=
        fun v hv => funext fun j => (h j _).mp ⟨v,hv,rfl⟩
      intro eq
      have hx : ∀ v ∈ S, v = x := by
        intro v hv
        rw [h0 v hv,unpack_word (hs v hv)] at eq
        exact Option.some.inj eq
      let j : Fin D := ⟨0,hD⟩
      obtain ⟨v,hv,_⟩ := (h j (pattern (answers S D) j)).mpr rfl
      ext z
      rw [mem_singleton]
      exact ⟨fun hz => hx z hz,fun hz => by rwa [hz,← hx v hv]⟩
    · simp
  · rintro rfl
    have pat : pattern (answers {x} D) = fun j => x.testBit j.val := by
      funext j
      simp [pattern,answers]
    rw [read,pat]
    simp [answers,unpack_word (hs x (mem_singleton_self _))]

theorem nonempty {S : Finset ℕ} (hD : 0 < D) :
    S.Nonempty ↔ ∃ b, answers S D ⟨0,hD⟩ b := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,x,hx,rfl⟩
  · rintro ⟨b,x,hx,_⟩
    exact ⟨x,hx⟩

/-- One same-length Boolean query transmits a bit. Reuse is essential. -/
def send (b : Bool) : ℕ := if b then 0 else 1

theorem receiver {N M : ℕ} (hm : 3 < M) (O : SameMask.Boolean N) (ho : SameMask.Correct M O)
    (f : Fin N → Bool) (i : Fin N) : O (send ∘ f) i ↔ f i = true := by
  have val (j) : send (f j) ≤ 1 := by unfold send; split <;> decide
  rw [ho (send ∘ f) (fun j => (val j).trans_lt (by omega))]
  constructor
  · rintro ⟨j,k,h⟩
    simp only [SameMask.Hit,Function.comp_apply] at h
    have hi := val i
    have hj := val j
    have hk := val k
    rw [Nat.mod_eq_of_lt (by omega)] at h
    have z : send (f i) = 0 := by omega
    simpa [send] using z
  · intro h
    exact ⟨i,i,by simp [SameMask.Hit,h,send]⟩

end ReadBits

end UnitReadBits

-- ===== Partners.lean =====
/-!
Sets of *values*. Two or more copies of the same partner give one
element of the set. A positive answer is packed as 2 + M*v + w.
-/
noncomputable section UnitPartners
namespace Partners
open SameMask Finset
open scoped Classical
variable {N M D : ℕ}

def options (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  (univ.filter fun j => ∃ k, Hit M x i j k).image x

theorem mem {x : Fin N → ℕ} {i : Fin N} {v : ℕ} :
    v ∈ options M x i ↔ ∃ j k, x j=v ∧ Hit M x i j k := by
  simp only [options,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,⟨k,h⟩,e⟩
    exact ⟨j,k,e,h⟩
  · rintro ⟨j,k,e,h⟩
    exact ⟨j,⟨k,h⟩,e⟩

theorem bound {x : Fin N → ℕ} (hx : ∀ j, x j < M) (i : Fin N) :
    ∀ v ∈ options M x i, v < M := by
  intro v hv
  obtain ⟨j,_,rfl,_⟩ := mem.mp hv
  exact hx j

theorem size (M : ℕ) (x : Fin N → ℕ) (i : Fin N) : #(options M x i) ≤ N :=
  card_image_le.trans ((card_filter_le _ _).trans (by simp))

theorem exists_iff (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    O x i ↔ (options M x i).Nonempty := by
  rw [ho x hx i]
  constructor
  · rintro ⟨j,k,h⟩
    exact ⟨_,mem.mpr ⟨j,k,rfl,h⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨j,k,_,h⟩ := mem.mp hv
    exact ⟨j,k,h⟩

def test (G : ℕ → Bool) (t : Fin D) (b : Bool) (v : ℕ) :=
  G v && (v.testBit t.val == b)

theorem mask_iff (G : ℕ → Bool) (t : Fin D) (b : Bool) (x : Fin N → ℕ) (i : Fin N) :
    Mask M x (test G t b ∘ x) i ↔
    ReadBits.answers ((options M x i).filter fun v => G v = true) D t b := by
  simp only [Mask,test,Function.comp_apply,Bool.and_eq_true,beq_iff_eq,ReadBits.answers,
    mem_filter,mem]
  constructor
  · rintro ⟨j,k,⟨hg,hb⟩,h⟩
    exact ⟨x j,⟨⟨j,k,rfl,h⟩,hg⟩,hb⟩
  · rintro ⟨v,⟨⟨j,k,rfl,h⟩,hg⟩,hb⟩
    exact ⟨j,k,⟨hg,hb⟩,h⟩

def mate (M a v : ℕ) := (2*M-(a+v)) % M
def pack (M v w : ℕ) := 2 + M*v + w

theorem mate_eq {x : Fin N → ℕ} (hx : ∀ j, x j < M) {i j k : Fin N} (h : Hit M x i j k) :
    mate M (x i) (x j) = x k := by
  have ha : x i + x j ≤ 2*M := by have := hx i; have := hx j; omega
  have z : x i+x j+(2*M-(x i+x j)) ≡ x i+x j+x k [MOD M] := by
    rw [Nat.add_sub_of_le ha,Nat.ModEq,Nat.mul_mod_left]
    exact h.symm
  unfold mate
  rw [Nat.ModEq] at *
  have eg := (Nat.ModEq.add_left_cancel' (x i+x j) z)
  rw [Nat.ModEq,Nat.mod_eq_of_lt (hx k)] at eg
  exact eg

theorem pack_eq {v w : ℕ} (hw : w < M) :
    (pack M v w - 2) / M = v ∧ (pack M v w - 2) % M = w := by
  rw [pack,add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt hw]
  rw [add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < M),Nat.div_eq_of_lt hw,zero_add]
  exact ⟨rfl,rfl⟩

def Witness (M : ℕ) (x : Fin N → ℕ) (i : Fin N) (y : ℕ) :=
  ∃ j k, Hit M x i j k ∧ y = pack M (x j) (x k)

def Right (M : ℕ) (x : Fin N → ℕ) (i : Fin N) (y : ℕ) :=
  (y=0 ∧ ¬∃ j k, Hit M x i j k) ∨ Witness M x i y

theorem report {x : Fin N → ℕ} (hx : ∀ j, x j < M) {i : Fin N} {v : ℕ}
    (h : v ∈ options M x i) : Witness M x i (pack M v (mate M (x i) v)) := by
  obtain ⟨j,k,rfl,hjk⟩ := mem.mp h
  exact ⟨j,k,hjk,by rw [mate_eq hx hjk]⟩

end Partners

end UnitPartners

-- ===== AffineMasks.lean =====
/-!
Pairwise independence counts for uniform affine lines `u.1 * z + u.2` over `ZMod p`.
-/
noncomputable section UnitAffineMasks
namespace AffineMasks
open Finset
variable {p : ℕ} [Fact p.Prime]

abbrev Draw (p : ℕ) := ZMod p × ZMod p

def hit (B : Finset (ZMod p)) (z : ZMod p) (u : Draw p) : ℕ :=
  if u.1 * z + u.2 ∈ B then 1 else 0

theorem size (p : ℕ) [Fact p.Prime] : Fintype.card (Draw p) = p ^ 2 := by
  simp [Draw, Fintype.card_prod, ZMod.card, pow_two]

private theorem sum_ind (B : Finset (ZMod p)) :
    (∑ c : ZMod p, if c ∈ B then (1 : ℕ) else 0) = #B := by
  simp

theorem mass (B : Finset (ZMod p)) (z : ZMod p) :
    ∑ u : Draw p, hit B z u = p * #B := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : ZMod p, (∑ b : ZMod p, hit B z (a, b)) = #B := fun a => by
    have h := Equiv.sum_comp (Equiv.addLeft (a * z)) (fun c => if c ∈ B then (1 : ℕ) else 0)
    simpa [hit, sum_ind] using h
  simp [hrow, ZMod.card]

theorem joint (B : Finset (ZMod p)) {z y : ZMod p} (h : z ≠ y) :
    ∑ u : Draw p, hit B z u * hit B y u = #B ^ 2 := by
  have hz : z - y ≠ 0 := sub_ne_zero.mpr h
  let e : Draw p ≃ ZMod p × ZMod p :=
    { toFun := fun u => (u.1 * z + u.2, u.1 * y + u.2)
      invFun := fun v => ((v.1 - v.2) * (z - y)⁻¹, v.1 - (v.1 - v.2) * (z - y)⁻¹ * z)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> dsimp <;> field_simp [hz] <;> ring
      right_inv := fun ⟨c, d⟩ => by
        ext <;> dsimp <;> field_simp [hz] <;> ring }
  have hsum := Equiv.sum_comp e
    (fun v : ZMod p × ZMod p => (if v.1 ∈ B then (1 : ℕ) else 0) * (if v.2 ∈ B then 1 else 0))
  calc
    ∑ u : Draw p, hit B z u * hit B y u
        = ∑ v : ZMod p × ZMod p,
            (if v.1 ∈ B then (1 : ℕ) else 0) * (if v.2 ∈ B then 1 else 0) := by
          simpa [hit, e] using hsum
    _ = (∑ c : ZMod p, if c ∈ B then (1 : ℕ) else 0) *
          (∑ d : ZMod p, if d ∈ B then (1 : ℕ) else 0) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
    _ = #B ^ 2 := by
          rw [sum_ind, pow_two]

end AffineMasks

end UnitAffineMasks

-- ===== BucketBound.lean =====
/-!
For a row still without a singleton, bound a statistic computed solely
from the occupied buckets. No exact cardinality query on the row is used.
-/
noncomputable section UnitBucketBound
namespace BucketBound
open Finset
variable {V Y : Type} [DecidableEq Y] {d p : ℕ}

def fiber (S : Finset V) (f : V → Y) (y : Y) := S.filter fun v => f v = y

def energy (S : Finset V) (f : V → Y) := ∑ v ∈ S, #(fiber S f (f v))

def rate (p c : ℕ) := (p+c-1)/c

lemma bounds {c : ℕ} (hc : 0 < c) : p ≤ rate p c * c ∧ rate p c * c ≤ p+c := by
  have h := Nat.div_add_mod (p+c-1) c
  have h' := Nat.mod_lt (p+c-1) hc
  rw [Nat.mul_comm] at h
  unfold rate
  omega

theorem square (S : Finset V) (f : V → Y) :
    #S^2 ≤ #(S.image f) * energy S f := by
  have inS : ∀ v ∈ S, f v ∈ S.image f := fun _ hv => mem_image_of_mem f hv
  let freq := fun y => #(fiber S f y)
  have mass : ∑ y ∈ S.image f, freq y = #S := by
    simpa [freq,fiber] using sum_fiberwise_of_maps_to inS (fun _ => (1:ℕ))
  have sqr : ∑ y ∈ S.image f, freq y ^ 2 = energy S f := by
    unfold energy
    rw [← sum_fiberwise_of_maps_to inS]
    apply sum_congr rfl
    intro y _
    calc
      freq y ^ 2 = ∑ _v ∈ fiber S f y, freq y := by simp [sq,freq]
      _ = _ := by
        unfold fiber
        refine sum_congr rfl ?_
        intro v hv
        rw [(mem_filter.mp hv).2]
        rfl
  have h := sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1:ℕ)) freq
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mass,sqr] using h

lemma one (p : ℕ) (S : Finset V) (f : V → Y) (hs : S.Nonempty) :
    rate p #(S.image f) * #S^2 ≤ p * energy S f + #S^2 := by
  let c := #(S.image f)
  have hc : 0 < c := card_pos.mpr (hs.image f)
  have h := square S f
  have b := (bounds (p:=p) hc).2
  by_cases t : rate p c = 0
  · rw [t,zero_mul];exact Nat.zero_le _
  have u : (rate p c - 1) * c ≤ p := by
    rw [Nat.sub_mul,one_mul]
    omega
  have e : rate p c = (rate p c - 1)+1 := by omega
  change rate p c * #S^2 ≤ _
  calc
    _ = (rate p c - 1)*#S^2 + #S^2 := by conv => lhs; rw [e,add_mul,one_mul]
    _ ≤ (rate p c - 1)*(c*energy S f) + #S^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ u) _

variable [NeZero p] {S : Finset V} {h : ZMod p → V → Y}

def NoSingle (S : Finset V) (h : ZMod p → V → Y) : Prop :=
  ∀ (a : ZMod p) y, #(fiber S (h a) y) ≠ 1

def Few (d : ℕ) (S : Finset V) (h : ZMod p → V → Y) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → #(univ.filter fun a => h a v = h a w) ≤ d

lemma many (hf : Few d S h) (hn : NoSingle S h) {v : V} (hv : v ∈ S) :
    ∑ a, #(fiber S (h a) (h a v)) ≤ 2*d*#S := by
  have lo : p*2 ≤ ∑ a, #(fiber S (h a) (h a v)) := by
    have u : (∑ _a : ZMod p, (2:ℕ)) ≤ ∑ a, #(fiber S (h a) (h a v)) := by
      refine sum_le_sum ?_
      intro a _
      have ht : 0 < #(fiber S (h a) (h a v)) :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨hv,rfl⟩⟩
      have := hn a (h a v)
      omega
    simpa [ZMod.card] using u
  have hi : ∑ a, #(fiber S (h a) (h a v)) ≤ p+#S*d := by
    classical
    unfold fiber
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ w ∈ S, ((if w = v then p else 0) + d) := by
        refine sum_le_sum ?_
        intro w hw
        by_cases he : w = v
        · simp [he,ZMod.card]
        rw [if_neg he,zero_add,← card_filter]
        exact hf w hw v hv he
      _ = p+#S*d := by simp [sum_add_distrib,hv]
  rw [mul_assoc,mul_comm d #S]
  omega

theorem aggregate (hs : S.Nonempty) (hf : Few d S h) (hn : NoSingle S h) :
    ∑ a, rate p #(S.image (h a)) ≤ p*(2*d+1) := by
  have h0 : 0 < #S := card_pos.mpr hs
  have total : ∑ a, energy S (h a) ≤ 2*d*#S^2 := by
    unfold energy
    rw [sum_comm]
    calc
      _ ≤ ∑ _v ∈ S, 2*d*#S := sum_le_sum fun _ hv => many hf hn hv
      _ = _ := by simp only [sum_const,smul_eq_mul]; ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < #S^2 by positivity)
  calc
    _ = ∑ a, rate p #(S.image (h a)) * #S^2 := sum_mul _ _ _
    _ ≤ ∑ a, (p*energy S (h a) + #S^2) := sum_le_sum fun a _ => one p S (h a) hs
    _ ≤ p*(2*d*#S^2) + p*#S^2 := by
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ total) _
    _ = _ := by ring

end BucketBound

end UnitBucketBound

-- ===== AffineLoss.lean =====
/-!
For a set of c occupied buckets and an interval of m residues,
the number of affine draws missing the set is at most p² ceil(p/c)/m.
All inequalities are in the naturals.
-/
noncomputable section UnitAffineLoss
namespace AffineLoss
open Finset AffineMasks BucketBound
variable {p : ℕ} [Fact p.Prime]

def count (B T : Finset (ZMod p)) (u : Draw p) := ∑ y ∈ T, hit B y u
def miss (B T : Finset (ZMod p)) (u : Draw p) : ℕ := if count B T u = 0 then 1 else 0

lemma mean (B T : Finset (ZMod p)) :
    ∑ u, count B T u = p*(#B*#T) := by
  unfold count
  rw [sum_comm]
  simp only [mass,sum_const,smul_eq_mul]
  ring

lemma second (B T : Finset (ZMod p)) :
    ∑ u, count B T u ^ 2 ≤ p*(#B*#T)+(#B*#T)^2 := by
  have pair_bound (z y : ZMod p) :
      ∑ u, hit B z u * hit B y u ≤ (if z = y then p*#B else 0) + #B^2 := by
    by_cases h : z = y
    · subst y
      have same (u : Draw p) : hit B z u * hit B z u = hit B z u := by
        unfold hit; split <;> decide
      simp [same,mass]
    rw [if_neg h,zero_add,joint B h]
  unfold count
  simp_rw [sq (∑ _ ∈ T, _),sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ T, ∑ y ∈ T, ((if z = y then p*#B else 0) + #B^2) := by
      apply sum_le_sum
      intro z _
      rw [sum_comm]
      exact sum_le_sum (fun y _ => pair_bound z y)
    _ = ∑ _z ∈ T, (p*#B+#T*#B^2) := by
      refine sum_congr rfl ?_
      intro z hz
      simp [sum_add_distrib,hz]
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

private lemma dev (n t x : ℕ) :
    t^2*(if x=0 then (1:ℕ) else 0)+(2*n*t)*x ≤ n^2*x^2+t^2 := by
  by_cases h : x=0
  · simp [h]
  rw [if_neg h,mul_zero,zero_add]
  nlinarith [sq_nonneg ((n:ℤ)*x-t)]

theorem loss {B T : Finset (ZMod p)} (hb : 0 < #B) (ht : T.Nonempty) :
    #B * ∑ u, miss B T u ≤ p^2 * rate p #T := by
  have hc : 0 < #T := card_pos.mpr ht
  let t := #B * #T
  have tp : 0 < t := Nat.mul_pos hb hc
  have a : t^2*(∑ u, miss B T u)+(2*p*t)*(∑ u, count B T u) ≤
       p^2*(∑ u, count B T u ^ 2)+p^2*t^2 := by
    simpa only [miss, sum_add_distrib,← mul_sum,sum_const,card_univ,size,smul_eq_mul]
      using sum_le_sum (s:=univ) (fun u _ => dev p t (count B T u))
  rw [mean] at a
  have a' : t^2*(∑ u, miss B T u)+(2*p*t)*(p*t) ≤ p^2*(p*t+t^2)+p^2*t^2 :=
    a.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (second B T)) _)
  have b : t * ∑ u, miss B T u ≤ p^2*p := by
    apply Nat.le_of_mul_le_mul_left _ tp
    apply Nat.le_of_add_le_add_right (b:=(2*p*t)*(p*t))
    rw [← mul_assoc,← sq]
    exact a'.trans (le_of_eq (by ring))
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ = t * ∑ u, miss B T u := by unfold t; ring
    _ ≤ p^2*p := b
    _ ≤ _ := by rw [mul_assoc (p^2)]; exact Nat.mul_le_mul_left _ (bounds hc).1

end AffineLoss

end UnitAffineLoss

-- ===== IsolateMass.lean =====
/-!
Isolation mass bound for affine draws when the expected count `(#B * #T) / p`
lies in `[1/3, 2/3]`, together with dyadic level selection.
-/
noncomputable section UnitIsolateMass
namespace IsolateMass
open Finset AffineMasks AffineLoss
variable {p : ℕ} [Fact p.Prime]

private lemma two_mul_le_sq_add_ind (x : ℕ) :
    2 * x ≤ x ^ 2 + if x = 1 then 1 else 0 := by
  rcases x with _ | _ | x
  · decide
  · decide
  · rw [if_neg (by omega)]
    nlinarith

theorem success (B T : Finset (ZMod p)) (hlo : p ≤ 3*(#B*#T)) (hhi : 3*(#B*#T) ≤ 2*p) :
    2*p^2 ≤ 9 * #(univ.filter fun u : Draw p => count B T u = 1) := by
  have hsum :
      2 * ∑ u : Draw p, count B T u ≤
        (∑ u : Draw p, count B T u ^ 2) +
          #(univ.filter fun u : Draw p => count B T u = 1) := by
    have h := sum_le_sum (s := (univ : Finset (Draw p)))
      (fun u _ => two_mul_le_sq_add_ind (count B T u))
    simpa only [← mul_sum, sum_add_distrib, ← card_filter] using h
  have hmean := mean B T
  have hsec := second B T
  set t := #B * #T
  set S := #(univ.filter fun u : Draw p => count B T u = 1)
  nlinarith

theorem bad (B T : Finset (ZMod p)) (hlo : p ≤ 3*(#B*#T)) (hhi : 3*(#B*#T) ≤ 2*p) :
    9 * #(univ.filter fun u : Draw p => count B T u ≠ 1) ≤ 7*p^2 := by
  have hsucc := success B T hlo hhi
  have hpart :
      #(univ.filter fun u : Draw p => count B T u = 1) +
        #(univ.filter fun u : Draw p => count B T u ≠ 1) = p ^ 2 := by
    have h := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Draw p)))
      (p := fun u : Draw p => count B T u = 1)
    simpa only [card_univ, size] using h
  omega

omit [Fact p.Prime] in
theorem level {s D : ℕ} (hs : 0 < s) (hp : 3*s ≤ p) (hD : p ≤ 2^D) :
    ∃ j : Fin (D+1), p ≤ 3*(2^j.val*s) ∧ 3*(2^j.val*s) ≤ 2*p := by
  have hex : ∃ k : ℕ, p ≤ 3 * (2 ^ k * s) :=
    ⟨D, by nlinarith⟩
  let m := Nat.find hex
  have hm_spec : p ≤ 3 * (2 ^ m * s) := Nat.find_spec hex
  have hm_le : m ≤ D := Nat.find_min' hex (by nlinarith)
  have hm_hi : 3 * (2 ^ m * s) ≤ 2 * p := by
    cases hm : m with
    | zero =>
      simpa using (by omega : 3 * s ≤ 2 * p)
    | succ k =>
      have hk : k < m := by omega
      have hlt : ¬ p ≤ 3 * (2 ^ k * s) := Nat.find_min hex hk
      have hpow : 3 * (2 ^ (k + 1) * s) = 2 * (3 * (2 ^ k * s)) := by ring
      omega
  exact ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, hm_spec, hm_hi⟩

end IsolateMass

end UnitIsolateMass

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

-- ===== AffineSample.lean =====
/-!
Each random draw is one *shared* affine map. The dyadic intervals for
different levels can be correlated. Only successive draws are independent.
-/
noncomputable section UnitAffineSample
namespace AffineSample
open Finset AffineMasks AffineLoss
open scoped Classical
variable {p D N : ℕ} [Fact p.Prime]

def initial (p t : ℕ) : Finset (ZMod p) := (range t).image Nat.cast

theorem inj {S : Finset ℕ} (hs : ∀ v ∈ S, v < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) S := by
  intro v hv w hw h
  have z := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hs v hv),ZMod.val_natCast_of_lt (hs w hw)] at z
  exact z

theorem size {t : ℕ} (ht : t ≤ p) : #(initial p t) = t := by
  unfold initial
  rw [card_image_of_injOn (inj fun _ hv => (mem_range.mp hv).trans_le ht),card_range]

def mark (u : Draw p) (j v : ℕ) : Bool :=
  decide (hit (initial p (2^j)) (v : ZMod p) u = 1)

def part (S : Finset ℕ) (u : Draw p) (j : ℕ) :=
  S.filter fun v => mark u j v = true

theorem slice {S : Finset ℕ} (hs : ∀ v ∈ S, v < p) (u : Draw p) (j : ℕ) :
    #(part S u j) = count (initial p (2^j)) (S.image Nat.cast) u := by
  rw [count,sum_image (inj hs),part,card_filter]
  refine sum_congr rfl ?_
  intro v _
  simp only [mark,decide_eq_true_eq,hit]
  split <;> simp

def bad (p D : ℕ) (S : Finset ℕ) [Fact p.Prime] : Finset (Draw p) :=
  univ.filter fun u => S.Nonempty ∧ ∀ j : Fin (D+1), #(part S u j.val) ≠ 1

theorem one {S : Finset ℕ} (hs : ∀ v ∈ S, v < p)
    (hn : 3*#S ≤ p) (hd : p ≤ 2^D) :
    #(bad p D S) * 9 ≤ 7*Fintype.card (Draw p) := by
  rw [AffineMasks.size,Nat.mul_comm _ 9]
  by_cases e : S.Nonempty
  · have pos := card_pos.mpr e
    obtain ⟨j,hl,hu⟩ := IsolateMass.level pos hn hd
    have hpow : 2^j.val ≤ p := by
      have m : 2^j.val ≤ 2^j.val*#S := Nat.le_mul_of_pos_right _ pos
      omega
    let B := initial p (2^j.val)
    let T := S.image (Nat.cast : ℕ → ZMod p)
    have ht : #B*#T = 2^j.val*#S := by rw [show #B=2^j.val from size hpow,
      show #T = #S from card_image_of_injOn (inj hs)]
    have sub : bad p D S ⊆ (univ.filter fun u : Draw p => count B T u ≠ 1) := by
      intro u h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have z := (mem_filter.mp h).2.2 j
      rw [slice hs] at z
      exact z
    exact (Nat.mul_le_mul_left 9 (card_le_card sub)).trans
      (IsolateMass.bad B T (by rw [ht]; exact hl) (by rw [ht]; exact hu))
  · simp [bad,e]

theorem all_rows (S : Fin N → Finset ℕ) (hs : ∀ i, ∀ v ∈ S i, v < p)
    (hn : ∀ i, 3*#(S i) ≤ p) (hd : p ≤ 2^D) (r : ℕ) :
    #(RepeatBound.fail (fun i => bad p D (S i)) r) * 9^r ≤
      N*7^r*(Fintype.card (Draw p))^r :=
  RepeatBound.bound _ _ (fun i => one (hs i) (hn i) hd)

end AffineSample

end UnitAffineSample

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

-- ===== OracleBatch.lean =====
/-!
Any finite number of independent copies of the same model executed in parallel.
The ordinary sum over heads is retained. Block-diagonal projections
ensure every coordinate receives only the heads for its own branch.
-/
noncomputable section UnitOracleBatch
namespace OracleBatch
open PosFree SparseLayer Finset
variable {F H : Type} {n : ℕ}

variable {Lane : Type}
abbrev Wide (Lane F : Type) := Lane × F

def part (x : Row (Wide Lane F)) (b : Lane) : Row F := fun o => x (b,o)
def branch (X : Fin n → Row (Wide Lane F)) (b : Lane) := fun i => part (X i) b

variable [DecidableEq Lane]

def mat (W : H → F → Row F) (h : Wide Lane H) (o : Wide Lane F) : Row (Wide Lane F) :=
  fun u => if o.1 = h.1 ∧ u.1 = h.1 then W h.2 o.2 u.2 else 0

def tile (Lane : Type) [DecidableEq Lane] (A : Block F H) : Block (Wide Lane F) (Wide Lane H) where
  Q := mat A.Q
  K := mat A.K
  V := mat A.V
  act x u := A.act (part x u.1) u.2

def parallel (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) :
    Model (Wide Lane F) (Wide Lane H) where
  embed x u := T.embed (e u.1 x) u.2
  blocks := T.blocks.map (tile Lane)
  read x := f (fun w => T.read (part x w))

variable [Fintype F] [Fintype H] [Fintype Lane]

omit [Fintype H] in
theorem projection (W : H → F → Row F) (x : Row (Wide Lane F)) (h : Wide Lane H) (o : Wide Lane F) :
    project x (mat W h o) =
    if o.1 = h.1 then project (part x h.1) (W h.2 o.2) else 0 := by
  by_cases he : o.1 = h.1
  · simp only [project,mat,he,true_and,if_true,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem h.1 (mem_univ _)]
    · simp [part]
    · intro b _ hb; simp [hb]
  · simp [project,mat,he]

omit [Fintype H] in
theorem score_eq (A : Block F H) (h : Wide Lane H) (x y : Row (Wide Lane F)) :
    score (tile Lane A) h x y = score A h.2 (part x h.1) (part y h.1) := by
  unfold score
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem h.1 (mem_univ _)]
  · simp only [tile,projection,if_true]
  · intro b _ hb
    simp [tile,projection,hb]

theorem raw_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide Lane F)) (i : Fin n)
    (b : Lane) : part (raw P (tile Lane A) X i) b = raw P A (branch X b) i := by
  funext o
  unfold part raw
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem b (mem_univ _)]
  · apply sum_congr rfl
    intro h _
    unfold coord
    simp only [score_eq,show (tile Lane A).V = mat A.V by rfl,projection,if_true]
    rfl
  · intro a _ ha
    apply sum_eq_zero
    intro h _
    unfold coord
    simp only [show (tile Lane A).V = mat A.V by rfl,projection,Ne.symm ha,if_false]
    exact P.zero _

theorem step_eq (P : Primitive) (A : Block F H) (X : Fin n → Row (Wide Lane F)) (b : Lane) :
    branch (step P (tile Lane A) X) b = step P A (branch X b) := by
  funext i
  change A.act (part (raw P (tile Lane A) X i) b) = _
  rw [raw_eq]
  rfl

theorem run_eq (P : Primitive) (As : List (Block F H)) (X : Fin n → Row (Wide Lane F)) (b : Lane) :
    branch (run P (As.map (tile Lane)) X) b = run P As (branch X b) := by
  induction As generalizing X with
  | nil => rfl
  | cons A As ih => rw [List.map_cons, run, run, ih, step_eq]

theorem output_eq (P : Primitive) (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ)
    (x : Fin n → ℕ) (i : Fin n) :
    output P (parallel T e f) x i = f (fun w => output P T (e w ∘ x) i) := by
  let X := (parallel T e f).embed ∘ x
  apply congrArg f
  funext w
  change T.read (branch (run P (T.blocks.map (tile Lane)) X) w i) = _
  rw [run_eq]
  rfl

theorem resources (T : Model F H) (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) (p : ℕ) :
    (parallel T e f).blocks.length = T.blocks.length ∧
      cost (parallel T e f) p = (Fintype.card Lane)^2 * cost T p := by
  simp only [parallel,List.length_map,cost,Wide,Fintype.card_prod]
  exact ⟨trivial,by ring⟩

end OracleBatch

namespace OracleBatch
open PosFree TraceWords
variable {Lane : Type} [DecidableEq Lane] [Fintype Lane] {F H : Type} [Fintype F] [Fintype H] {n B : ℕ} {P : Primitive} {S : Finset ℝ}

omit [Fintype H] in
theorem matrix (hz : (0 : ℝ) ∈ S) {W : H → F → Row F} {X : Fin n → Row (Wide Lane F)}
    (h : ∀ b : Lane, MatrixOK S W (branch X b)) : MatrixOK S (mat W) X := by
  refine ⟨?_, ?_⟩
  · intro k o u
    unfold mat
    split_ifs
    · exact (h k.1).1 k.2 o.2 u.2
    · exact hz
  · intro i k o
    rw [OracleBatch.projection]
    split_ifs
    · exact (h k.1).2 i k.2 o.2
    · exact hz

theorem block (hz : (0 : ℝ) ∈ S) {A : Block F H} {X : Fin n → Row (Wide Lane F)}
    (h : ∀ b : Lane, BlockOK S P A (branch X b)) : BlockOK S P (tile Lane A) X := by
  refine ⟨matrix hz (fun b => (h b).q), matrix hz (fun b => (h b).k),
    matrix hz (fun b => (h b).v), ?_, ?_, ?_⟩
  · intro k i j
    rw [score_eq]
    exact (h k.1).logits k.2 i j
  · intro i k o
    unfold coord
    by_cases ho : o.1 = k.1
    · simp only [score_eq, show (tile Lane A).V = mat A.V by rfl, OracleBatch.projection, ho, if_true]
      exact (h k.1).head i k.2 o.2
    · simp only [show (tile Lane A).V = mat A.V by rfl, OracleBatch.projection, ho, if_false]
      rw [P.zero]
      exact hz
  · intro i o
    change part (raw P (tile Lane A) X i) o.1 o.2 ∈ S
    rw [raw_eq]
    exact (h o.1).sum i o.2

theorem uses (hz : (0 : ℝ) ∈ S) (As : List (Block F H)) (X : Fin n → Row (Wide Lane F))
    (h : ∀ b : Lane, Uses S P As (branch X b)) : Uses S P (As.map (tile Lane)) X := by
  induction As generalizing X with
  | nil =>
    intro i o
    exact h o.1 i o.2
  | cons A As ih =>
    rw [List.map_cons, Uses]
    refine ⟨fun i o => (h o.1).1 i o.2, block hz (fun b => (h b).2.1), ih _ (fun b => ?_)⟩
    rw [step_eq]
    exact (h b).2.2

theorem fits (hz : (0 : ℝ) ∈ S) {T : Model F H} (h : Fits S P T n B)
    (e : Lane → ℕ → ℕ) (f : (Lane → ℕ) → ℕ) {M : ℕ}
    (he : ∀ w x, x < M → e w x < B) :
    Fits S P (parallel T e f) n M := by
  intro x hx
  exact uses hz T.blocks _ (fun b => h (e b ∘ x) (fun i => he b (x i) (hx i)))

end OracleBatch

end UnitOracleBatch

-- ===== OracleCarry.lean =====
/-!
Carry arbitrary bounded row-local data along a parallel batch of calls.
There is no residual connection, no change of attention convention,
and no use of a position. The decoder sees natural numbers or predicates.
-/
noncomputable section UnitOracleCarry
namespace OracleCarry
open PosFree TraceWords ReadBits
open scoped Classical
variable {F H J : Type} {n D M : ℕ}

abbrev Lanes (J : Type) (D : ℕ) := J ⊕ Fin D

def ask (D : ℕ) (e : J → ℕ → ℕ) : Lanes J D → ℕ → ℕ
  | .inl j => e j
  | .inr t => fun x => send (x.testBit t.val)

def decode (d : ℕ → (J → Prop) → ℕ) (y : Lanes J D → ℕ) : ℕ :=
  d (unpack (fun t : Fin D => decide (0 < y (.inr t)))) (fun j => 0 < y (.inl j))

variable [DecidableEq J]

def model (T : Model F H) (D : ℕ) (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ) :=
  OracleBatch.parallel T (ask D e) (decode d)

variable [Fintype F] [Fintype H] [Fintype J]

omit [Fintype J] [DecidableEq J] in
def solve (P : Primitive) (T : Model F H) : SameMask.Boolean n :=
  fun x i => 0 < output P T x i

variable {P : Primitive} {T : Model F H}

theorem realize (hm : 3 < M) (ho : SameMask.Correct M (solve (n:=n) P T))
    (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ) (x : Fin n → ℕ) (hx : ∀ i, x i < 2^D)
    (i : Fin n) :
    output P (model T D e d) x i =
      d (x i) (fun j => solve P T (e j ∘ x) i) := by
  rw [model,OracleBatch.output_eq, decode]
  have bits : (fun t : Fin D => decide
      (0 < output P T (ask D e (.inr t) ∘ x) i)) = (fun t : Fin D => (x i).testBit t.val) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact receiver hm _ ho (fun a => (x a).testBit t.val) i
  rw [bits,unpack_word (hx i)]
  rfl

theorem alphabet {S : Finset ℝ} {B : ℕ} (hm : 3 < M) (hz : (0:ℝ) ∈ S)
    (h : Fits S P T n M) (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ)
    (he : ∀ j x, x < B → e j x < M) :
    Fits S P (model T D e d) n B := by
  apply OracleBatch.fits hz h
  intro q x hx
  cases q with
  | inl j => exact he j x hx
  | inr j => simp only [ask,send]; split <;> omega

theorem budget (T : Model F H) (D b : ℕ) (e : J → ℕ → ℕ) (d : ℕ → (J → Prop) → ℕ) :
    (model T D e d).blocks.length = T.blocks.length ∧
    cost (model T D e d) b = (Fintype.card J+D)^2*cost T b := by
  simpa only [model,Lanes,Fintype.card_sum,Fintype.card_fin] using
    OracleBatch.resources T (ask D e) (decode d) b

end OracleCarry

end UnitOracleCarry

-- ===== WitnessBatch.lean =====
/-!
One nonadaptive batch of *ordinary Boolean* Match3 calls, with
a decoder reading just the input token and its own row's replies.
0 is a certified negative, 1 is a detectable failure, ≥2 packs a pair.
-/
noncomputable section UnitWitnessBatch
namespace WitnessBatch
open Finset SameMask AffineMasks AffineSample Partners
open scoped Classical
variable {N M D p r : ℕ} [Fact p.Prime]

abbrev Jobs (r D : ℕ) :=
  Option (Fin r × Fin (D+1) × Fin D × Bool × SameMask.Job)

def ask (M D : ℕ) (U : Fin r → Draw p) : Jobs r D → ℕ → ℕ
  | none => id
  | some (a,j,t,b,q) => fun v =>
    SameMask.query M q v (test (mark (U a) j.val) t b v)

def bits (M x : ℕ) (U : Fin r → Draw p) (y : Jobs r D → Prop)
    (a : Fin r) (j : Fin (D+1)) : ReadBits.Bits D :=
  fun t b => SameMask.read M x (test (mark (U a) j.val) t b x)
    (fun q => y (some (a,j,t,b,q)))

def Cert (M x : ℕ) (U : Fin r → Draw p) (y : Jobs r D → Prop) (v : ℕ) :=
  ∃ a j, ReadBits.read (bits M x U y a j) = some v

def report (M : ℕ) (U : Fin r → Draw p) (x : ℕ) (y : Jobs r D → Prop) :=
  if y none then
    if h : ∃ v, Cert M x U y v then
      pack M h.choose (mate M x h.choose)
    else 1
  else 0

def results (O : Boolean N) (M D : ℕ) (U : Fin r → Draw p) (x : Fin N → ℕ) (i : Fin N) :=
  fun q => O (ask M D U q ∘ x) i

def run (O : Boolean N) (M D : ℕ) (U : Fin r → Draw p) (x : Fin N → ℕ) (i : Fin N) :=
  report M U (x i) (results O M D U x i)

theorem valid (U : Fin r → Draw p) (q : Jobs r D) (v : ℕ) (hv : v < M) : ask M D U q v < M := by
  rcases q with _|⟨a,j,t,b,q⟩
  · exact hv
  · exact SameMask.valid (by omega) _ _ _

private theorem batch_length (K : Type) [Fintype K] (r D : ℕ) :
    Fintype.card (Option (Fin r × Fin (D+1) × Fin D × Bool × K)) =
      1+Fintype.card K*r*(D+1)*D*2 := by
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem card (r D : ℕ) :
    Fintype.card (Jobs r D) = 1+3499200*r*(D+1)*D*2 := by
  have h := batch_length SameMask.Job r D
  rw [SameMask.jobs] at h
  exact h

variable {O : Boolean N} {x : Fin N → ℕ}

theorem bits_eq (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (U : Fin r → Draw p) (i : Fin N) (a : Fin r) (j : Fin (D+1)) :
    bits M (x i) U (results O M D U x i) a j =
      ReadBits.answers (part (options M x i) (U a) j.val) D := by
  funext t b
  apply propext
  exact (exact_mask hm O ho x hx (test (mark (U a) j.val) t b ∘ x) i).trans
    (mask_iff _ _ _ _ _)

theorem cert_iff (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hd : M ≤ 2^D) (U : Fin r → Draw p) (i : Fin N) (v : ℕ) :
    Cert M (x i) U (results O M D U x i) v ↔
    ∃ a : Fin r, ∃ j : Fin (D+1), part (options M x i) (U a) j.val = {v} := by
  have hd0 : 0 < D := by
    by_contra! h
    have hd1 : D = 0 := by omega
    rw [hd1,pow_zero] at hd
    omega
  unfold Cert
  refine exists_congr fun a => exists_congr fun j => ?_
  rw [bits_eq hm ho hx]
  exact ReadBits.read_iff hd0 (fun w hw => (bound hx i w (mem_filter.mp hw).1).trans_le hd)

theorem sound (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hd : M ≤ 2^D) (U : Fin r → Draw p) (i : Fin N) :
    run O M D U x i = 1 ∨ Right M x i (run O M D U x i) := by
  have base : results O M D U x i none ↔ ∃ j k, Hit M x i j k := ho x hx i
  unfold run report
  split
  · split
    · rename_i h
      obtain ⟨a,j,e⟩ := (cert_iff hm ho hx hd U i h.choose).mp h.choose_spec
      have hv : h.choose ∈ part (options M x i) (U a) j.val := e.symm ▸ mem_singleton_self _
      exact .inr (.inr (Partners.report hx (mem_filter.mp hv).1))
    · exact .inl rfl
  · rename_i h
    exact .inr (.inl ⟨rfl, fun he => h (base.mpr he)⟩)
theorem failure (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hd : M ≤ 2^D) (U : Fin r → Draw p) (i : Fin N) (hf : run O M D U x i = 1) :
    ∀ a : Fin r, U a ∈ bad p D (options M x i) := by
  unfold run report at hf
  split at hf
  · rename_i hn
    split at hf
    · unfold pack at hf
      omega
    · rename_i h
      intro a
      refine mem_filter.mpr ⟨mem_univ _,(exists_iff O ho x hx i).mp hn,?_⟩
      intro j hj
      obtain ⟨v,hv⟩ := card_eq_one.mp hj
      exact h ⟨v,(cert_iff hm ho hx hd U i v).mpr ⟨a,j,hv⟩⟩
  · contradiction

private theorem mem_fail {Ω : Type} [Fintype Ω] (f : Fin N → Finset Ω)
    (U : Fin r → Ω) (i : Fin N) (h : ∀ a, U a ∈ f i) : U ∈ RepeatBound.fail f r :=
  mem_filter.mpr ⟨mem_univ _,i,h⟩

theorem all_targets (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hm' : M ≤ p) (hn : 3*N ≤ p) (hd : p ≤ 2^D) (r : ℕ) :
    #(univ.filter fun U : Fin r → Draw p => ∃ i, ¬ Right M x i (run O M D U x i)) * 9^r ≤
      N*7^r*(Fintype.card (Draw p))^r := by
  apply le_trans _ (all_rows (options M x) (fun i v hv => (bound hx i v hv).trans_le hm')
    (fun i => (Nat.mul_le_mul_left _ (Partners.size M x i)).trans hn) hd r)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro U hu
  obtain ⟨i,hi⟩ := (mem_filter.mp hu).2
  have hf := (sound hm ho hx (hm'.trans hd) U i).resolve_right hi
  apply mem_fail _ _ i
  exact failure hm ho hx (hm'.trans hd) U i hf

end WitnessBatch

end UnitWitnessBatch

-- ===== PrimePool.lean =====
section UnitPrimePool
namespace PrimePool

open Finset

def pool (R : ℕ) : Finset ℕ := (range (R + 1)).filter Nat.Prime

private theorem two_pow_le_centralBinom (n : ℕ) : 2 ^ n ≤ Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (n + 1) * 2 ^ (n + 1) ≤ (n + 1) * Nat.centralBinom (n + 1) := by
      rw [Nat.succ_mul_centralBinom_succ]
      calc
        (n + 1) * 2 ^ (n + 1) = 2 * (n + 1) * 2 ^ n := by ring
        _ ≤ 2 * (2 * n + 1) * Nat.centralBinom n := by
          exact Nat.mul_le_mul (by omega) ih
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos n)

private theorem centralBinom_le_pow_pool {n : ℕ} (hn : 1 ≤ n) :
    Nat.centralBinom n ≤ (2 * n) ^ #(pool (2 * n)) := by
  have hprod :
      ∏ p ∈ pool (2 * n), p ^ (Nat.centralBinom n).factorization p = Nat.centralBinom n := by
    rw [pool]
    conv_rhs => rw [← Nat.prod_pow_factorization_centralBinom n]
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose! h
    rw [Nat.factorization_eq_zero_of_non_prime (Nat.centralBinom n) h, pow_zero]
  rw [← hprod]
  calc
    ∏ p ∈ pool (2 * n), p ^ (Nat.centralBinom n).factorization p
      ≤ ∏ _ ∈ pool (2 * n), (2 * n) := by
        refine Finset.prod_le_prod' fun p _ => ?_
        exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ #(pool (2 * n)) := Finset.prod_const _

theorem supply {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * n ≤ 2 ^ k) : n ≤ k * #(pool (2 * n)) := by
  have hpow : 2 ^ n ≤ 2 ^ (k * #(pool (2 * n))) := by
    calc
      2 ^ n ≤ Nat.centralBinom n := two_pow_le_centralBinom n
      _ ≤ (2 * n) ^ #(pool (2 * n)) := centralBinom_le_pow_pool hn
      _ ≤ (2 ^ k) ^ #(pool (2 * n)) := Nat.pow_le_pow_left hk _
      _ = 2 ^ (k * #(pool (2 * n))) := (pow_mul 2 k _).symm
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

private theorem prod_primes_dvd_of_forall_dvd {D : ℕ} {Q : Finset ℕ}
    (hprime : ∀ p ∈ Q, Nat.Prime p) (hdvd : ∀ p ∈ Q, p ∣ D) :
    (∏ p ∈ Q, p) ∣ D := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : Nat.Prime p := hprime p (mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      have hall : ∀ q ∈ s, Nat.Coprime p q := fun q hq =>
        (Nat.coprime_primes hp_prime (hprime q (mem_insert_of_mem hq))).2 (fun h => hp (h ▸ hq))
      clear hp hprime hdvd ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert q t hq iht =>
        rw [Finset.prod_insert hq]
        exact (hall q (mem_insert_self q t)).mul_right
          (iht fun r hr => hall r (mem_insert_of_mem hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih (fun q hq => hprime q (mem_insert_of_mem hq))
          (fun q hq => hdvd q (mem_insert_of_mem hq)))

theorem few {D L : ℕ} (hd : 0 < D) (hL : D < 2 ^ L) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) : #(P.filter (fun p => p ∣ D)) ≤ L := by
  let Q := P.filter (fun p => p ∣ D)
  have hQ_prime : ∀ p ∈ Q, Nat.Prime p := fun p hq => hp p (mem_filter.mp hq).1
  have hQ_dvd : ∀ p ∈ Q, p ∣ D := fun p hq => (mem_filter.mp hq).2
  have hprod_dvd : (∏ p ∈ Q, p) ∣ D := prod_primes_dvd_of_forall_dvd hQ_prime hQ_dvd
  have hprod_le : ∏ p ∈ Q, p ≤ D := Nat.le_of_dvd hd hprod_dvd
  have hpow_le : 2 ^ #Q ≤ ∏ p ∈ Q, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hq => (hQ_prime p hq).two_le
  have hpow_lt : 2 ^ #Q < 2 ^ L := (hpow_le.trans hprod_le).trans_lt hL
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt)

end PrimePool

end UnitPrimePool

-- ===== PalettePrime.lean =====
section UnitPalettePrime
namespace PalettePrime

open Finset PrimePool

theorem choose {B : ℕ} (hB : 2 ≤ B) : ∃ p : ℕ, p.Prime ∧ 2 ^ B < p ∧ p ≤ 2 ^ (6 * B) := by
  have h2n : 2 * 2 ^ (6 * B - 1) = 2 ^ (6 * B) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsup : 2 ^ (6 * B - 1) ≤ (6 * B) * #(pool (2 ^ (6 * B))) := by
    have h := PrimePool.supply (n := 2 ^ (6 * B - 1)) (k := 6 * B)
      Nat.one_le_two_pow (le_of_eq h2n)
    rwa [h2n] at h
  have hB_le : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
  have hlt : (6 * B) * (2 ^ B + 1) < 2 ^ (6 * B - 1) := by
    have h6 : 6 * B < 2 ^ (B + 3) := by
      have h8 : 2 ^ (B + 3) = 8 * 2 ^ B := by rw [pow_add]; ring
      have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
      omega
    have h1 : 2 ^ B + 1 ≤ 2 ^ (B + 1) := by
      have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
      have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      omega
    calc
      (6 * B) * (2 ^ B + 1) ≤ (6 * B) * 2 ^ (B + 1) := Nat.mul_le_mul_left _ h1
      _ < 2 ^ (B + 3) * 2 ^ (B + 1) :=
        Nat.mul_lt_mul_of_pos_right h6 (Nat.two_pow_pos _)
      _ = 2 ^ (2 * B + 4) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (6 * B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcard : #(range (2 ^ B + 1)) < #(pool (2 ^ (6 * B))) := by
    rw [card_range]
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hsup)
  obtain ⟨p, hp_mem, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [pool, mem_filter, mem_range] at hp_mem
  rw [mem_range] at hp_not
  exact ⟨p, hp_mem.2, by omega, by omega⟩

theorem bounds {N Q K B : ℕ} (hb : 2 ≤ B) (hn : N ≤ 2 ^ B) (hq : Q ≤ 2 ^ B) (hk : K ≤ 2 ^ B) :
    3 * N ≤ 2 ^ (6 * B) ∧ N * Q ≤ 2 ^ (6 * B) ∧ (K + 1) * (N + 1) ≤ 2 ^ (6 * B) := by
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · calc
      3 * N ≤ 3 * 2 ^ B := Nat.mul_le_mul_left 3 hn
      _ ≤ 2 ^ 2 * 2 ^ B := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (2 + B) := (pow_add 2 2 B).symm
      _ ≤ 2 ^ (6 * B) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      N * Q ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hn hq
      _ = 2 ^ (B + B) := (pow_add 2 B B).symm
      _ ≤ 2 ^ (6 * B) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hK1 : K + 1 ≤ 2 ^ (B + 1) := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
      omega
    have hN1 : N + 1 ≤ 2 ^ (B + 1) := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
      omega
    calc
      (K + 1) * (N + 1) ≤ 2 ^ (B + 1) * 2 ^ (B + 1) := Nat.mul_le_mul hK1 hN1
      _ = 2 ^ ((B + 1) + (B + 1)) := (pow_add 2 (B + 1) (B + 1)).symm
      _ ≤ 2 ^ (6 * B) := Nat.pow_le_pow_right (by decide) (by omega)

end PalettePrime

end UnitPalettePrime

-- ===== WitnessBridge.lean =====
/-!
A depth-preserving reduction in the actual PosFree matrix model.
Both input policies on precision are covered by quantifying over the
same primitive P. The task here is Boolean Match3 with index reuse.
-/
noncomputable section UnitWitnessBridge
namespace WitnessBridge
open PosFree TraceWords SameMask AffineMasks Partners OracleCarry
open scoped Classical
variable {F H : Type} {n M D p r : ℕ} [Fact p.Prime]

def network (T : Model F H) (M D : ℕ) (U : Fin r → Draw p) :=
  OracleCarry.model T D (WitnessBatch.ask M D U) (WitnessBatch.report M U)

def lanes (r D : ℕ) := 1+3499200*r*(D+1)*D*2+D

variable [Fintype F] [Fintype H]
variable {P : Primitive} {T : Model F H} {x : Fin n → ℕ}

theorem compute (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hd : M ≤ 2^D) (hx : ∀ j, x j < M) (U : Fin r → Draw p) (i : Fin n) :
    output P (network T M D U) x i = WitnessBatch.run (solve P T) M D U x i :=
  OracleCarry.realize (by omega) ho _ _ x (fun j => (hx j).trans_le hd) i

theorem always (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hd : M ≤ 2^D) (hx : ∀ j, x j < M) (U : Fin r → Draw p) (i : Fin n) :
    output P (network T M D U) x i = 1 ∨ Right M x i (output P (network T M D U) x i) := by
  rw [compute ho hm hd hx]
  exact WitnessBatch.sound hm ho hx hd U i

theorem same_words {S : Finset ℝ} (hz : (0:ℝ) ∈ S) (hm : 90 ≤ M)
    (ht : Fits S P T n M) (D : ℕ) (U : Fin r → Draw p) :
    Fits S P (network T M D U) n M :=
  OracleCarry.alphabet (by omega) hz ht (WitnessBatch.ask M D U) _
    (fun q x hx => WitnessBatch.valid U q x hx)

theorem resources (T : Model F H) (M D b : ℕ) (U : Fin r → Draw p) :
    (network T M D U).blocks.length = T.blocks.length ∧
    cost (network T M D U) b = lanes r D ^ 2 * cost T b := by
  have h := OracleCarry.budget T D b (WitnessBatch.ask M D U) (WitnessBatch.report M U)
  rw [WitnessBatch.card] at h
  exact h

def mistakes (P : Primitive) (T : Model F H) (M p D r : ℕ) [Fact p.Prime] (x : Fin n → ℕ) :=
  Finset.univ.filter fun U : Fin r → Draw p => ∃ i, ¬Right M x i (output P (network T M D U) x i)

theorem bound (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hp : M ≤ p) (hn : 3*n ≤ p) (hd : p ≤ 2^D) (hx : ∀ j, x j < M) (r : ℕ) :
    (mistakes P T M p D r x).card * 9^r ≤ n*7^r*(Fintype.card (Fin r → Draw p)) := by
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold mistakes
  simp_rw [compute ho hm (hp.trans hd) hx]
  exact WitnessBatch.all_targets hm ho hx hp hn hd r

omit [Fact p.Prime] in
theorem scale {L : ℕ} (hN : n ≤ 2^L) :
    n^4 * 7^(12*L) ≤ 9^(12*L) := by
  calc
    _ ≤ (2^L)^4*7^(12*L) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 4)
    _ = (16*7^12)^L := by
      rw [mul_pow,pow_mul (7:ℕ), show (16:ℕ)=2^4 by decide,←pow_mul,←pow_mul (2:ℕ) 4 L]
      rw [Nat.mul_comm L 4]
    _ ≤ (9^12)^L := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm

theorem simultaneous {L : ℕ} (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hp : M ≤ p) (hn : 3*n ≤ p) (hd : p ≤ 2^D) (hx : ∀ j, x j < M) (hN : n ≤ 2^L) :
    (mistakes P T M p D (12*L) x).card * n^3 ≤ Fintype.card (Fin (12*L) → Draw p) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 9^(12*L) by positivity)
  have h := Nat.mul_le_mul_right (n^3) (bound ho hm hp hn hd hx (12*L))
  apply le_trans (by rw [mul_right_comm]; exact h : _ ≤ n*7^(12*L)*Fintype.card (Fin (12*L) → Draw p)*n^3)
  calc
    _ = Fintype.card (Fin (12*L) → Draw p)*(n^4*7^(12*L)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (scale hN)

omit [Fact p.Prime] in
theorem params {L : ℕ} (hn : 4 ≤ n) (hN : n ≤ 2^L) :
    90 ≤ n^4 ∧ ∃ p : ℕ, p.Prime ∧ n^4 ≤ p ∧ 3*n ≤ p ∧ p ≤ 2^(24*L) := by
  have hl : 1 ≤ L := by
    by_contra! h
    have : L = 0 := by omega
    rw [this, pow_zero] at hN
    omega
  have hm : 90 ≤ n^4 := le_trans (by decide : 90 ≤ 4^4) (Nat.pow_le_pow_left hn _)
  obtain ⟨q,hq,lo,hi⟩ := PalettePrime.choose (B:=4*L) (by omega)
  have he : n^4 ≤ q := by
    apply le_trans (Nat.pow_le_pow_left hN 4)
    rw [← pow_mul, Nat.mul_comm L 4]
    exact lo.le
  have h3 : 3*n ≤ n^4 := by
    have h3' := (show 3 ≤ 4^3 by decide).trans (Nat.pow_le_pow_left hn _)
    rw [show 4=3+1 by rfl,pow_succ]
    exact Nat.mul_le_mul_right _ h3'
  exact ⟨hm,q,hq,he,h3.trans he,by rwa [show 24*L=6*(4*L) by ring]⟩

end WitnessBridge

end UnitWitnessBridge

-- ===== WitnessAudit.lean =====
section UnitWitnessAudit
#check @SameMask.Correct
#check @OracleCarry.solve
#check @Partners.Right
#check @WitnessBridge.params
#check @WitnessBridge.network
#check @WitnessBridge.always
#check @WitnessBridge.simultaneous
#check @WitnessBridge.same_words
#check @WitnessBridge.resources

#print axioms SameMask.valid
#print axioms SameMask.exact_mask
#print axioms SameMask.tiny
#print axioms ReadBits.receiver
#print axioms ReadBits.read_iff
#print axioms Partners.pack_eq
#print axioms Partners.report
#print axioms AffineMasks.mass
#print axioms AffineMasks.joint
#print axioms IsolateMass.level
#print axioms IsolateMass.bad
#print axioms AffineSample.one
#print axioms AffineSample.all_rows
#print axioms WitnessBatch.card
#print axioms WitnessBatch.cert_iff
#print axioms WitnessBatch.sound
#print axioms WitnessBatch.all_targets
#print axioms OracleBatch.raw_eq
#print axioms OracleBatch.fits
#print axioms OracleCarry.realize
#print axioms OracleCarry.alphabet
#print axioms OracleCarry.budget
#print axioms WitnessBridge.params
#print axioms WitnessBridge.compute
#print axioms WitnessBridge.always
#print axioms WitnessBridge.bound
#print axioms WitnessBridge.simultaneous
#print axioms WitnessBridge.same_words
#print axioms WitnessBridge.resources

end UnitWitnessAudit
