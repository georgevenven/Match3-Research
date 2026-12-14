import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

/-!
# Deterministic recovery from simultaneous Boolean intersection queries

Standalone source for Lean and mathlib v4.24.0.
PoolMatch.quartic returns correct packed partner values, or zero
if no partner exists, on every length N input for N ≥ 4. Index reuse
is allowed. The parameter k gives k+1 batches, each with masks
bounded by PoolMatch.budget for k ≥ 2. PoolStep.batch queries both
bit polarities. A mask uses the same modulus and number of rows.
The finite tables are nonuniform. The orchestration operates on all
replies. It is a Boolean oracle theorem. Compilation of the adaptive
control into attention is a separate mathematical argument.
-/


-- ===== ListCover.lean =====
/-!
Two short lists suffice to hit every member of a given family of d dense
sets. The first eligible list is selected using only per-list miss counts.
-/
noncomputable section UnitListCover
namespace ListCover
open Finset
variable {d K t : ℕ}

abbrev Family (d K : ℕ) := Fin d → Finset (Fin K)

def Hitter (P : Family d K) (t : ℕ) : Prop :=
  K^2 < d ∧ (∀ v, #(P v) ≤ t) ∧ ∀ Y : Finset (Fin K), K ≤ 256*#Y →
    #(univ.filter fun v => Disjoint (P v) Y) < K

def missed (Y : Family d K) (R : Finset (Fin d)) (Z : Finset (Fin K)) :=
  R.filter fun i => Disjoint Z (Y i)

def qualified (P Y : Family d K) (R : Finset (Fin d)) (cap : ℕ) :=
  univ.filter fun v => #(missed Y R (P v)) ≤ cap

def pick (P Y : Family d K) (R : Finset (Fin d)) (cap : ℕ) : Finset (Fin K) :=
  if h : (qualified P Y R cap).Nonempty then P ((qualified P Y R cap).min' h) else ∅

def cover (P Y : Family d K) (R : Finset (Fin d)) : Finset (Fin K) :=
  let C := pick P Y R K
  C ∪ pick P Y (missed Y R C) 0

theorem short {P Y : Family d K} {R : Finset (Fin d)} (h : ∀ v, #(P v) ≤ t) (cap : ℕ) :
    #(pick P Y R cap) ≤ t := by
  unfold pick
  split
  · exact h _
  · simp

theorem length {P Y : Family d K} {R : Finset (Fin d)} (h : ∀ v, #(P v) ≤ t) :
    #(cover P Y R) ≤ 2*t := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (short h _) (short h _))

private theorem usable {P Y : Family d K} {R : Finset (Fin d)} {cap : ℕ}
    (h : ∃ v, #(missed Y R (P v)) ≤ cap) :
    #(missed Y R (pick P Y R cap)) ≤ cap := by
  obtain ⟨v,hv⟩ := h
  have hp : (qualified P Y R cap).Nonempty :=
    ⟨v,mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  rw [pick, dif_pos hp]
  exact (mem_filter.mp (min'_mem _ hp)).2

private theorem bound {P Y : Family d K} {R : Finset (Fin d)} (hp : Hitter P t)
    (hy : ∀ i ∈ R, K ≤ 256*#(Y i)) :
    ∑ v, #(missed Y R (P v)) ≤ #R*K := by
  unfold missed
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ R, K := by
      refine sum_le_sum fun i hi => ?_
      rw [←card_filter]
      exact (hp.2.2 _ (hy i hi)).le
    _ = _ := by simp

theorem hits {P Y : Family d K} {R : Finset (Fin d)} (hp : Hitter P t)
    (hy : ∀ i ∈ R, K ≤ 256*#(Y i)) (i) (hi : i ∈ R) :
    ∃ y ∈ cover P Y R, y ∈ Y i := by
  have hu : (univ : Finset (Fin d)).Nonempty := card_pos.mp (by
    simpa using (Nat.zero_le _).trans_lt hp.1)
  let C := pick P Y R K
  let R' := missed Y R C
  have h1 : #R' ≤ K := by
    apply usable
    have hs : ∑ v, #(missed Y R (P v)) ≤ ∑ _ : Fin d, K := by
      have hr : #R ≤ d := by simpa using card_le_univ R
      exact (bound hp hy).trans <| by simpa using Nat.mul_le_mul_right K hr
    obtain ⟨v,_,hv⟩ := exists_le_of_sum_le hu hs
    exact ⟨v,hv⟩
  have h2 : #(missed Y R' (pick P Y R' 0)) ≤ 0 := by
    apply usable
    by_contra! e
    have lb : ∑ _v : Fin d, 1 ≤ ∑ v, #(missed Y R' (P v)) :=
      sum_le_sum fun v _ => e v
    have hy' : ∀ j ∈ R', K ≤ 256*#(Y j) := fun j hj => hy j (mem_filter.mp hj).1
    have bad := (lb.trans (bound hp hy')).trans (Nat.mul_le_mul_right K h1)
    exact hp.1.not_ge (by simpa [sq] using bad)
  apply not_disjoint_iff.mp
  intro he
  obtain ⟨hC,hD⟩ := disjoint_union_left.mp he
  have hir : i ∈ R' := mem_filter.mpr ⟨hi,hC⟩
  exact (Nat.not_lt_of_ge h2) <| card_pos.mpr ⟨i, mem_filter.mpr ⟨hir,hD⟩⟩

end ListCover

end UnitListCover

-- ===== PoolMasks.lean =====
/-!
Each left vertex (a source value) belongs to a set of masks. At each
step remove masks too large for the remaining pool. If no right vertex
isolates a given nonempty set, enough light masks hit that set.
-/
noncomputable section UnitPoolMasks
namespace PoolMasks
open Finset ListCover
variable {d K t a h q : ℕ}

def part (F : Family d K) (S : Finset (Fin d)) (y : Fin K) :=
  S.filter fun v => y ∈ F v

def lit (F : Family d K) (S : Finset (Fin d)) := S.biUnion F

theorem lit_iff {F : Family d K} {S : Finset (Fin d)} {y : Fin K} :
    y ∈ lit F S ↔ (part F S y).Nonempty := by
  simp [lit,part,Finset.Nonempty]

def Multiple (F : Family d K) (S : Finset (Fin d)) : Prop :=
  S.Nonempty ∧ ∀ y, #(part F S y) ≠ 1

def heavy (F : Family d K) (a t : ℕ) (U : Finset (Fin d)) :=
  univ.filter fun y => #U < (2*t*a)*#(part F U y)

def thin (F : Family d K) (a t : ℕ) (U : Finset (Fin d)) (C : Finset (Fin K)) :=
  (C \ heavy F a t U).biUnion (part F U)

def Valid (F P : Family d K) (a t : ℕ) : Prop :=
  (∀ v, #(P v) ≤ t) ∧ ∀ U (R : Finset (Fin d)) (Y : Family d K),
    (∀ i ∈ R, ∃ S, Multiple F S ∧ Y i = lit F S \ heavy F a t U) →
    ∀ i ∈ R, ∃ j ∈ cover P Y R, j ∈ Y i

theorem shrink {F : Family d K} {U : Finset (Fin d)} {C : Finset (Fin K)}
    (hc : #C ≤ 2*t) (ht : 0 < t) : a * #(thin F a t U C) ≤ #U := by
  let W := C \ heavy F a t U
  have light (y) (hy : y ∈ W) : 2*t*a*#(part F U y) ≤ #U :=
    Nat.le_of_not_gt fun e => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hw : #W ≤ 2*t := (card_le_card sdiff_subset).trans hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
  calc
    _ = 2*t*a*#(W.biUnion (part F U)) := by rw [←mul_assoc (2*t) a]; rfl
    _ ≤ 2*t*a*∑ y ∈ W, #(part F U y) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ y ∈ W, (2*t*a)*#(part F U y) := mul_sum _ _ _
    _ ≤ ∑ _ ∈ W, #U := sum_le_sum light
    _ = #W * #U := by simp
    _ ≤ 2*t * #U := Nat.mul_le_mul_right _ hw

theorem subset {F : Family d K} {a t : ℕ} {U : Finset (Fin d)} {C : Finset (Fin K)} :
    thin F a t U C ⊆ U := by
  intro v hv
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp hj).1

lemma incident (F : Family d K) (S : Finset (Fin d)) (hF : ∀ v, #(F v) ≤ h) :
    ∑ y, #(part F S y) ≤ h * #S := by
  unfold part
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _v ∈ S, h := by
      apply sum_le_sum
      intro v _
      rw [←card_filter, filter_mem_eq_inter, univ_inter]
      exact hF v
    _ = _ := by simp [mul_comm]

lemma few_heavy {F : Family d K} (hF : ∀ v, #(F v) ≤ h)
    (U : Finset (Fin d)) (a t : ℕ) : #(heavy F a t U) ≤ 2*t*a*h := by
  by_cases hu : U.Nonempty
  · apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hu)
    let A := heavy F a t U
    calc
      _ = ∑ _ ∈ A, #U := by simp [A]
      _ ≤ ∑ y ∈ A, 2*t*a*#(part F U y) :=
        sum_le_sum fun _ hy => (mem_filter.mp hy).2.le
      _ ≤ ∑ y, 2*t*a*#(part F U y) := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := by
        rw [←mul_sum,mul_assoc (2*t*a)]
        exact Nat.mul_le_mul_left _ (incident _ _ hF)
  · simp [not_nonempty_iff_eq_empty.mp hu,heavy,part]

def Expands (F : Family d K) (h q : ℕ) : Prop :=
  ∀ S : Finset (Fin d), S.Nonempty → #S ≤ q → h*#S < 2*#(lit F S)

lemma tiny {F : Family d K} {S : Finset (Fin d)} (hF : ∀ v, #(F v) ≤ h)
    (he : Expands F h q) (hs : Multiple F S) : q < #S := by
  have size : 2*#(lit F S) ≤ h*#S := by
    calc
      _ = ∑ _ ∈ lit F S, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ lit F S, #(part F S y) := by
        apply sum_le_sum
        intro y hy
        have := card_pos.mpr <| lit_iff.mp hy
        have := hs.2 y
        omega
      _ ≤ ∑ y, #(part F S y) := sum_le_sum_of_subset (subset_univ _)
      _ ≤ _ := incident _ _ hF
  exact Nat.lt_of_not_ge fun e => (he S hs.1 e).not_ge size

theorem dense {F : Family d K} {S : Finset (Fin d)} (hF : ∀ v, #(F v) ≤ h)
    (he : Expands F h q) (hs : Multiple F S) (hq : 0 < q) :
    h*q < 2*#(lit F S) := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (tiny hF he hs).le
  have non : T.Nonempty := card_pos.mp (ht.symm ▸ hq)
  have sub : lit F T ⊆ lit F S := by
    intro y hy
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨v,hT hv,h⟩
  have e := he T non ht.le
  rw [ht] at e
  exact e.trans_le (Nat.mul_le_mul_left _ (card_le_card sub))

theorem valid {F P : Family d K} (hF : ∀ v, #(F v) ≤ h)
    (he : Expands F h q) (hp : Hitter P t) (hq : 0 < q)
    (eq : q = 8*a*t) (hk : K = 64*h*q) :
    Valid F P a t := by
  refine ⟨hp.2.1,?_⟩
  intro U R Y hf
  apply hits hp
  intro i hi
  obtain ⟨S,hs,hy⟩ := hf i hi
  have e := dense hF he hs hq
  have few := few_heavy hF U a t
  have h1 : h*q=4*(2*t*a*h) := by rw [eq]; ring
  have h2 : K=64*(h*q) := by rw [hk]; ring
  have h3 := card_sdiff_add_card_inter (lit F S) (heavy F a t U)
  have h4 := card_le_card (inter_subset_right (s₁:=lit F S) (s₂:=heavy F a t U))
  rw [hy]
  omega

theorem trivial (d a t : ℕ) :
    Valid (fun v : Fin d => {v}) (fun _ => ∅) a t := by
  refine ⟨by simp,?_⟩
  intro U R Y hf i hi
  obtain ⟨S,⟨⟨v,hv⟩,hm⟩,_⟩ := hf i hi
  exfalso
  apply hm v
  have he : part (fun u : Fin d => {u}) S v = {v} := by
    ext w
    simp [part,Eq.comm]
    aesop
  simp [he]

end PoolMasks

end UnitPoolMasks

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

-- ===== PoolStep.lean =====
/-!
Simultaneous search with a common adaptive mask. The answers are just
Boolean intersections. The computation is uniform across rows: the global
choices use only column populations and the counts from ListCover.pick.
-/
noncomputable section UnitPoolStep
namespace PoolStep
open Finset ListCover PoolMasks ReadBits
open scoped Classical

abbrev Oracle (d : ℕ) := (Fin d → Bool) → Fin d → Prop
abbrev Relation (d : ℕ) := Fin d → Finset (Fin d)
abbrev Replies (d K D : ℕ) := Fin d → Fin K → Bits D

variable {d K D a t : ℕ} {F P : Family d K} {S : Relation d}
  {x : Fin d → ℕ} {U : Finset (Fin d)} {O : Oracle d}

def Correct (S : Relation d) (O : Oracle d) :=
  ∀ f i, O f i ↔ ∃ v ∈ S i, f v = true

def ask (F : Family d K) (x : Fin d → ℕ) (U : Finset (Fin d)) (y : Fin K)
    (j : Fin D) (b : Bool) (v : Fin d) :=
  decide (v ∈ U ∧ y ∈ F v ∧ (x v).testBit j.val = b)

def batch (O : Oracle d) (F : Family d K) (x : Fin d → ℕ) (D : ℕ) (U : Finset (Fin d)) :
    Replies d K D := fun i y j b => O (ask F x U y j b) i

def occupied (w : Replies d K D) (i : Fin d) :=
  univ.filter fun y => ∃ j b, w i y j b

def winners (w : Replies d K D) (i : Fin d) :=
  univ.filter fun y => read (w i y) ≠ none

def now (w : Replies d K D) (i : Fin d) : Option ℕ :=
  if h : (winners w i).Nonempty then read (w i ((winners w i).min' h)) else none

def live (w : Replies d K D) :=
  univ.filter fun i => (occupied w i).Nonempty ∧ now w i = none

def nextPool (F P : Family d K) (a t : ℕ) (U : Finset (Fin d)) (w : Replies d K D) :=
  let Y := fun i => occupied w i \ heavy F a t U
  thin F a t U (cover P Y (live w))

theorem eq_bits (ho : Correct S O) (i : Fin d) (y : Fin K) :
    batch O F x D U i y = answers ((part F (S i ∩ U) y).image x) D := by
  funext j b
  apply propext
  rw [batch,ho]
  simp only [ask,decide_eq_true_eq,answers,mem_image,part,mem_filter,mem_inter]
  constructor
  · rintro ⟨v,hv,hu,hy,e⟩
    exact ⟨x v,⟨v,⟨⟨hv,hu⟩,hy⟩,rfl⟩,e⟩
  · rintro ⟨_,⟨v,⟨⟨hv,hu⟩,hy⟩,rfl⟩,e⟩
    exact ⟨v,hv,hu,hy,e⟩

theorem occupancy (ho : Correct S O) (hD : 0 < D) (i : Fin d) :
    occupied (batch O F x D U) i = lit F (S i ∩ U) := by
  ext y
  rw [occupied,mem_filter, lit_iff]
  simp only [mem_univ,true_and,eq_bits ho]
  constructor
  · rintro ⟨j,b,z,hz,_⟩
    obtain ⟨v,hv,_⟩ := mem_image.mp hz
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨⟨0,hD⟩,_,x v,mem_image_of_mem _ hv,rfl⟩

theorem found {w : Replies d K D} {i : Fin d} {v : ℕ} (e : now w i = some v) :
    ∃ y, read (w i y) = some v := by
  unfold now at e
  split at e
  · exact ⟨_,e⟩
  · contradiction

theorem empty {w : Replies d K D} {i : Fin d} (e : now w i = none) (y : Fin K) :
    read (w i y) = none := by
  by_contra hn
  have hy : (winners w i).Nonempty := ⟨y,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  rw [now,dif_pos hy] at e
  exact (mem_filter.mp (min'_mem _ hy)).2 e

def Words (x : Fin d → ℕ) (D : ℕ) := ∀ i, x i < 2^D

theorem single (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    {i : Fin d} {y : Fin K} {v : ℕ} :
    read (batch O F x D U i y) = some v ↔
      (part F (S i ∩ U) y).image x = {v} := by
  rw [eq_bits ho]
  apply read_iff hD
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact hx j

theorem sound (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    {i : Fin d} {v : ℕ} (e : now (batch O F x D U) i = some v) :
    v ∈ (S i ∩ U).image x := by
  obtain ⟨y,hy⟩ := found e
  have h := (single ho hD hx).mp hy
  have hv : v ∈ (part F (S i ∩ U) y).image x := by simp [h]
  obtain ⟨j,hj,hv'⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,hv'⟩

theorem unresolved (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    {i : Fin d} (e : now (batch O F x D U) i = none) :
    ∀ y, #(part F (S i ∩ U) y) ≠ 1 := by
  intro y hy
  obtain ⟨v,hv⟩ := card_eq_one.mp hy
  have eg : read (batch O F x D U i y) = some (x v) :=
    (single ho hD hx).mpr (by simp [hv])
  rw [empty e] at eg
  contradiction

def Good (F P : Family d K) (a t : ℕ) :=
  Valid F P a t ∧ (∀ v, (F v).Nonempty) ∧ ∀ T, Multiple F T → a < #T

theorem survive (ho : Correct S O) (hD : 0 < D) (hx : Words x D) (hp : Good F P a t)
    {i : Fin d} (hi : (S i ∩ U).Nonempty) (e : now (batch O F x D U) i = none) :
    (S i ∩ nextPool F P a t U (batch O F x D U)).Nonempty := by
  let w := batch O F x D U
  let Y := fun j => occupied w j \ heavy F a t U
  have occ (j) : occupied w j = lit F (S j ∩ U) := occupancy ho hD j
  have hR : ∀ j ∈ live w, ∃ T, Multiple F T ∧ Y j = lit F T \ heavy F a t U := by
    intro j hj
    obtain ⟨_,hn,he⟩ := mem_filter.mp hj
    rw [occ] at hn
    obtain ⟨y,hy⟩ := hn
    obtain ⟨v,hv,_⟩ := mem_biUnion.mp hy
    exact ⟨_,⟨⟨v,hv⟩,unresolved ho hD hx he⟩,by simp only [Y,occ]⟩
  have ilive : i ∈ live w := by
    refine mem_filter.mpr ⟨mem_univ _,?_,e⟩
    rw [occ]
    obtain ⟨v,hv⟩ := hi
    obtain ⟨y,hy⟩ := hp.2.1 v
    exact ⟨y,mem_biUnion.mpr ⟨v,hv,hy⟩⟩
  obtain ⟨y,hy,hy'⟩ := hp.1.2 U (live w) Y hR i ilive
  obtain ⟨hocc,hl⟩ := mem_sdiff.mp hy'
  rw [occ] at hocc
  obtain ⟨v,hv,hF⟩ := mem_biUnion.mp hocc
  obtain ⟨hs,hu⟩ := mem_inter.mp hv
  exact ⟨v,mem_inter.mpr ⟨hs,mem_biUnion.mpr
    ⟨y,mem_sdiff.mpr ⟨hy,hl⟩,mem_filter.mpr ⟨hu,hF⟩⟩⟩⟩

end PoolStep

end UnitPoolStep

-- ===== PoolSearch.lean =====
/-!
Exactly r+1 batches of common Boolean masks on d ranks. The input to
the algorithm consists of public tables and an oracle. In particular
the unknown relation is only used in the specification and its proof.
-/
noncomputable section UnitPoolSearch
namespace PoolSearch
open Finset ListCover PoolMasks PoolStep
open scoped Classical
variable {d K D a t r : ℕ} {F P : Family d K} {S : Relation d}
  {x : Fin d → ℕ} {U : Finset (Fin d)} {O : Oracle d}

def useFirst (u v : Option ℕ) := match u with
  | none => v
  | some z => some z

def go (O : Oracle d) (F P : Family d K) (x : Fin d → ℕ) (D a t : ℕ) :
    ℕ → Finset (Fin d) → Fin d → Option ℕ
  | 0, U => now (batch O F x D U)
  | j+1, U =>
    let w := batch O F x D U
    let later := go O F P x D a t j (nextPool F P a t U w)
    fun i => useFirst (now w i) (later i)

def proper (T : Finset ℕ) (y : Option ℕ) :=
  match y with
  | some z => z ∈ T
  | none => T = ∅

theorem next_bound (hp : Good F P a t) (ht : 0 < t) (ha : 0 < a)
    (hu : #U ≤ a^(r+1)) (w : Replies d K D) :
    #(nextPool F P a t U w) ≤ a^r := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [pow_succ'] at hu
  exact (shrink (ListCover.length hp.1.1) ht).trans hu

theorem correct (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    (hp : Good F P a t) (ht : 0 < t) (ha : 0 < a)
    (hu : #U ≤ a^(r+1)) (i : Fin d) :
    proper ((S i ∩ U).image x) (go O F P x D a t r U i) := by
  induction r generalizing U with
  | zero =>
    rw [go]
    cases e : now (batch O F x D U) i with
    | some z => exact sound ho hD hx e
    | none =>
      change (S i ∩ U).image x = ∅
      have h : S i ∩ U = ∅ := by
        by_contra hn
        have hbad := hp.2.2 _ ⟨nonempty_iff_ne_empty.mpr hn,unresolved ho hD hx e⟩
        have hle : #(S i ∩ U) ≤ #U := card_le_card inter_subset_right
        simp only [zero_add,pow_one] at hu
        omega
      simp [h]
  | succ r ih =>
    let V := nextPool F P a t U (batch O F x D U)
    have hV : #V ≤ a^(r+1) := next_bound hp ht ha hu _
    have hv : V ⊆ U := PoolMasks.subset
    have hrec := ih hV
    change proper ((S i ∩ U).image x) (useFirst (now (batch O F x D U) i) (go O F P x D a t r V i))
    cases e : now (batch O F x D U) i with
    | some z => exact sound ho hD hx e
    | none =>
      change proper ((S i ∩ U).image x) (go O F P x D a t r V i)
      cases eg : go O F P x D a t r V i with
      | some z =>
        rw [eg] at hrec
        change z ∈ (S i ∩ V).image x at hrec
        obtain ⟨v,hv',hz⟩ := mem_image.mp hrec
        exact mem_image.mpr ⟨v,inter_subset_inter (Subset.refl _) hv hv',hz⟩
      | none =>
        rw [eg] at hrec
        change (S i ∩ V).image x = ∅ at hrec
        change (S i ∩ U).image x = ∅
        by_contra hn
        have hsi : (S i ∩ U).Nonempty := by
          simpa only [image_nonempty] using nonempty_iff_ne_empty.mpr hn
        exact (survive ho hD hx hp hsi e).image x |>.ne_empty <| hrec

theorem run (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    (hp : Good F P a t) (ht : 0 < t) (ha : 0 < a)
    (hs : d ≤ a^(r+1)) (i : Fin d) :
    proper ((S i).image x) (go O F P x D a t r univ i) := by
  simpa only [inter_univ] using correct ho hD hx hp ht ha
    (U:=univ) (r:=r) (by simpa using hs) i

end PoolSearch

end UnitPoolSearch

-- ===== ImageTail.lean =====
noncomputable section UnitImageTail
namespace ImageTail
open Finset
open scoped Classical

private lemma exists_rep_set {α : Type} [DecidableEq α] {K u : ℕ} (R : Finset α)
    (hn : #R = 2 * u) (f : α → Fin K) (hf : #(R.image f) ≤ u) :
    ∃ A ∈ R.powersetCard u, ∀ x ∈ R \ A, f x ∈ A.image f := by
  let A0 : Finset α :=
    (R.image f).attach.image fun y => Classical.choose (mem_image.mp y.2)
  have hA0_sub : A0 ⊆ R := by
    intro x hx
    rcases mem_image.mp hx with ⟨y, _, rfl⟩
    exact (Classical.choose_spec (mem_image.mp y.2)).1
  have hA0_card : #A0 ≤ u :=
    card_image_le.trans (by simpa using hf)
  have hdiff : u - #A0 ≤ #(R \ A0) := by
    rw [card_sdiff, inter_eq_left.mpr hA0_sub, hn]
    omega
  obtain ⟨P, hP_sub, hP_card⟩ := exists_subset_card_eq hdiff
  have hdisj : Disjoint A0 P :=
    disjoint_left.mpr fun x hxA hxP => (mem_sdiff.mp (hP_sub hxP)).2 hxA
  refine ⟨A0 ∪ P, mem_powersetCard.mpr ⟨union_subset hA0_sub (hP_sub.trans sdiff_subset), ?_⟩, ?_⟩
  · rw [card_union_of_disjoint hdisj, hP_card]
    omega
  · intro x hx
    have hxR : x ∈ R := (mem_sdiff.mp hx).1
    have hfx : f x ∈ R.image f := mem_image_of_mem f hxR
    let y : ↥(R.image f) := ⟨f x, hfx⟩
    have haA0 : Classical.choose (mem_image.mp y.2) ∈ A0 :=
      mem_image.mpr ⟨y, mem_attach _ y, rfl⟩
    have hfa : f (Classical.choose (mem_image.mp y.2)) = f x :=
      (Classical.choose_spec (mem_image.mp y.2)).2
    exact mem_image.mpr ⟨_, mem_union_left P haA0, hfa⟩

private lemma card_fiber_le {α : Type} [DecidableEq α] [Fintype α] {K u : ℕ} (R A : Finset α)
    (hn : #R = 2 * u) (hA : A ∈ R.powersetCard u) :
    #(univ.filter (fun f : α → Fin K => ∀ x ∈ R \ A, f x ∈ A.image f)) ≤
      K ^ (Fintype.card α - u) * u ^ u := by
  rcases mem_powersetCard.mp hA with ⟨hA_sub, hA_card⟩
  let S := univ.filter (fun f : α → Fin K => ∀ x ∈ R \ A, f x ∈ A.image f)
  let T := R \ A
  have hT_card : #T = u := by
    rw [card_sdiff, inter_eq_left.mpr hA_sub, hn, hA_card]
    omega
  let enc : ↥S → (↥(Tᶜ) → Fin K) × (↥T → ↥A) := fun f =>
    (fun x => f.1 x.1,
     fun t =>
       let h := mem_image.mp ((mem_filter.mp f.2).2 t.1 t.2)
       ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
  have hinj : Function.Injective enc := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ T
    · have h1 := mem_image.mp ((mem_filter.mp hf₁).2 x hx)
      have h2 := mem_image.mp ((mem_filter.mp hf₂).2 x hx)
      have hchoice : Classical.choose h1 = Classical.choose h2 :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd heq) ⟨x, hx⟩)
      have ha1_notT : Classical.choose h1 ∉ T := by
        intro hmem
        exact (mem_sdiff.mp hmem).2 (Classical.choose_spec h1).1
      have hval : f₁ (Classical.choose h1) = f₂ (Classical.choose h1) :=
        congrFun (congrArg Prod.fst heq) ⟨Classical.choose h1, mem_compl.mpr ha1_notT⟩
      calc
        f₁ x = f₁ (Classical.choose h1) := (Classical.choose_spec h1).2.symm
        _ = f₂ (Classical.choose h1) := hval
        _ = f₂ (Classical.choose h2) := by rw [hchoice]
        _ = f₂ x := (Classical.choose_spec h2).2
    · exact congrFun (congrArg Prod.fst heq) ⟨x, mem_compl.mpr hx⟩
  have hcard := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    card_compl, hT_card, hA_card] at hcard
  exact hcard

theorem tail {α : Type} [DecidableEq α] [Fintype α] {K u : ℕ} (R : Finset α)
    (hn : #R = 2 * u) (hK : 64 * u ≤ K) (hk : 0 < K) :
    2 ^ (4 * u) * #(univ.filter (fun f : α → Fin K => #(R.image f) ≤ u)) ≤
      K ^ (Fintype.card α) := by
  have _ := hk
  rcases eq_or_ne u 0 with rfl | _hu
  · simp only [Nat.mul_zero, pow_zero, one_mul]
    calc
      #(univ.filter (fun f : α → Fin K => #(R.image f) ≤ 0))
          ≤ #(univ : Finset (α → Fin K)) := card_le_card (filter_subset _ _)
      _ = K ^ (Fintype.card α) := by simp
  let S := univ.filter (fun f : α → Fin K => #(R.image f) ≤ u)
  let F : Finset α → Finset (α → Fin K) := fun A =>
    univ.filter (fun f : α → Fin K => ∀ x ∈ R \ A, f x ∈ A.image f)
  have hsub : S ⊆ (R.powersetCard u).biUnion F := by
    intro f hf
    obtain ⟨A, hA, hrep⟩ := exists_rep_set R hn f (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨mem_univ f, hrep⟩⟩
  have hS : #S ≤ 2 ^ (2 * u) * (K ^ (Fintype.card α - u) * u ^ u) := by
    calc
      #S ≤ #((R.powersetCard u).biUnion F) := card_le_card hsub
      _ ≤ ∑ A ∈ R.powersetCard u, #(F A) := card_biUnion_le
      _ ≤ ∑ _A ∈ R.powersetCard u, (K ^ (Fintype.card α - u) * u ^ u) :=
        sum_le_sum fun A hA => card_fiber_le R A hn hA
      _ = #(R.powersetCard u) * (K ^ (Fintype.card α - u) * u ^ u) := by
        rw [sum_const, smul_eq_mul]
      _ ≤ #(R.powerset) * (K ^ (Fintype.card α - u) * u ^ u) :=
        Nat.mul_le_mul_right _ (card_le_card fun _ hB => mem_powerset.mpr (mem_powersetCard.mp hB).1)
      _ = 2 ^ (2 * u) * (K ^ (Fintype.card α - u) * u ^ u) := by
        rw [card_powerset, hn]
  have hu_le : u ≤ Fintype.card α := by
    have hR_le : #R ≤ Fintype.card α := card_le_univ R
    omega
  calc
    2 ^ (4 * u) * #S
        ≤ 2 ^ (4 * u) * (2 ^ (2 * u) * (K ^ (Fintype.card α - u) * u ^ u)) :=
      Nat.mul_le_mul_left _ hS
    _ = (64 * u) ^ u * K ^ (Fintype.card α - u) := by
      have hpow : 2 ^ (4 * u) * 2 ^ (2 * u) = 64 ^ u := by
        rw [← pow_add]
        have h6 : 4 * u + 2 * u = 6 * u := by omega
        rw [h6, pow_mul]
        norm_num
      rw [mul_pow, ← hpow]
      ring
    _ ≤ K ^ u * K ^ (Fintype.card α - u) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK u)
    _ = K ^ (Fintype.card α) := by
      rw [← pow_add, Nat.add_sub_of_le hu_le]

end ImageTail

end UnitImageTail

-- ===== DenseLists.lean =====
/-!
Probabilistic existence of small per-vertex witness lists hitting every dense
subset of `Fin K` on all but fewer than `K` vertices.
-/
noncomputable section UnitDenseLists
namespace DenseLists
open Finset
open scoped Classical

private lemma pow_255_le : 2 * 255 ^ 256 ≤ 256 ^ 256 := by decide

private lemma bad_factor {K y : ℕ} (hy : K ≤ 256 * y) :
    2 * (K - y) ^ 256 ≤ K ^ 256 := by
  have h1 : 256 * (K - y) ≤ 255 * K := by omega
  have h2 : 256 ^ 256 * (K - y) ^ 256 ≤ 255 ^ 256 * K ^ 256 := by
    simpa [mul_pow] using Nat.pow_le_pow_left h1 256
  have h3 : 256 ^ 256 * (2 * (K - y) ^ 256) ≤ 256 ^ 256 * K ^ 256 := by
    calc 256 ^ 256 * (2 * (K - y) ^ 256)
        = 2 * (256 ^ 256 * (K - y) ^ 256) := by ring
      _ ≤ 2 * (255 ^ 256 * K ^ 256) := Nat.mul_le_mul_left 2 h2
      _ = (2 * 255 ^ 256) * K ^ 256 := by ring
      _ ≤ 256 ^ 256 * K ^ 256 := Nat.mul_le_mul_right _ pow_255_le
  exact Nat.le_of_mul_le_mul_left h3 (pow_pos (by decide) 256)

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc n.choose k
      ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

theorem build {V : Type} [Fintype V] {K L : ℕ} (hk : 0 < K) (hl : 0 < L)
    (hd : Fintype.card V ≤ 2^L) :
    ∃ P : V → Finset (Fin K),
      (∀ v, #(P v) ≤ 1024*L) ∧
      ∀ Y : Finset (Fin K), K ≤ 256*#Y →
        #(univ.filter fun v => Disjoint (P v) Y) < K := by
  let t : ℕ := 1024 * L
  let Ω := V × Fin t → Fin K
  let Bad (Y : Finset (Fin K)) (S : Finset V) : Finset Ω :=
    Fintype.piFinset fun x : V × Fin t =>
      if x ∈ S ×ˢ (univ : Finset (Fin t)) then Yᶜ else (univ : Finset (Fin K))
  let Ys : Finset (Finset (Fin K)) := univ.filter fun Y => K ≤ 256 * #Y
  let Ss : Finset (Finset V) := (univ : Finset V).powersetCard K
  let Pairs := Ys ×ˢ Ss
  let AllBad : Finset Ω := Pairs.biUnion fun p => Bad p.1 p.2
  have hΩ_card : Fintype.card Ω = K ^ (Fintype.card V * t) := by
    simp [Ω, Fintype.card_prod, Fintype.card_fin]
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [hΩ_card]
    exact pow_pos hk _
  have hBad_card : ∀ (Y : Finset (Fin K)) (S : Finset V), #S = K →
      #(Bad Y S) = (K - #Y) ^ (K * t) * K ^ (Fintype.card V * t - K * t) := by
    intro Y S hS
    let D : Finset (V × Fin t) := S ×ˢ (univ : Finset (Fin t))
    have hD_card : #D = K * t := by
      simp [D, card_product, hS]
    have hDc_card : #(Dᶜ) = Fintype.card V * t - K * t := by
      rw [card_compl, Fintype.card_prod, Fintype.card_fin, hD_card]
    have hYc_card : #(Yᶜ) = K - #Y := by
      rw [card_compl, Fintype.card_fin]
    change #(Fintype.piFinset fun x : V × Fin t =>
      if x ∈ D then Yᶜ else (univ : Finset (Fin K))) = _
    rw [Fintype.card_piFinset]
    have hite :
        (∏ x : V × Fin t, #(if x ∈ D then Yᶜ else (univ : Finset (Fin K)))) =
        ∏ x : V × Fin t, (if x ∈ D then #(Yᶜ) else #(univ : Finset (Fin K))) := by
      refine prod_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    rw [hite, prod_ite, prod_const, prod_const]
    have hf1 : (univ.filter fun x : V × Fin t => x ∈ D) = D := by
      ext x; simp
    have hf2 : (univ.filter fun x : V × Fin t => x ∉ D) = Dᶜ := by
      ext x; simp
    rw [hf1, hf2, hD_card, hDc_card, hYc_card, card_univ, Fintype.card_fin]
  have hper : ∀ p ∈ Pairs, 2 ^ (4 * L * K) * #(Bad p.1 p.2) ≤ Fintype.card Ω := by
    intro p hp
    rcases mem_product.mp hp with ⟨hYmem, hSmem⟩
    have hY : K ≤ 256 * #p.1 := (mem_filter.mp hYmem).2
    have hS : #p.2 = K := (mem_powersetCard.mp hSmem).2
    have hKV : K ≤ Fintype.card V := by
      rw [← hS, ← card_univ]
      exact card_le_card (subset_univ p.2)
    have hKt_le : K * t ≤ Fintype.card V * t := Nat.mul_le_mul_right t hKV
    have hpow : 2 ^ (4 * L * K) * (K - #p.1) ^ (K * t) ≤ K ^ (K * t) := by
      have hKt : K * t = 256 * (4 * L * K) := by
        dsimp [t]; ring
      rw [hKt, pow_mul (K - #p.1) 256, pow_mul K 256, ← mul_pow]
      exact Nat.pow_le_pow_left (bad_factor hY) (4 * L * K)
    rw [hBad_card p.1 p.2 hS, ← mul_assoc, hΩ_card]
    calc 2 ^ (4 * L * K) * (K - #p.1) ^ (K * t) * K ^ (Fintype.card V * t - K * t)
        ≤ K ^ (K * t) * K ^ (Fintype.card V * t - K * t) := Nat.mul_le_mul_right _ hpow
      _ = K ^ (K * t + (Fintype.card V * t - K * t)) := (pow_add K _ _).symm
      _ = K ^ (Fintype.card V * t) := by rw [Nat.add_sub_of_le hKt_le]
  have hYs_le : #Ys ≤ 2 ^ K := by
    calc #Ys ≤ #(univ : Finset (Finset (Fin K))) := card_filter_le _ _
      _ = 2 ^ K := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  have hSs_le : #Ss ≤ 2 ^ (L * K) := by
    calc #Ss = (Fintype.card V).choose K := by simp [Ss, card_powersetCard]
      _ ≤ (Fintype.card V) ^ K := choose_le_pow _ _
      _ ≤ (2 ^ L) ^ K := Nat.pow_le_pow_left hd K
      _ = 2 ^ (L * K) := (pow_mul 2 L K).symm
  have hPairs_le : #Pairs ≤ 2 ^ (2 * L * K) := by
    have hexp : K + L * K ≤ 2 * L * K := by
      have h1 : K ≤ L * K := by
        simpa using Nat.mul_le_mul_right K hl
      calc K + L * K ≤ L * K + L * K := Nat.add_le_add_right h1 _
        _ = 2 * L * K := by ring
    calc #Pairs = #Ys * #Ss := card_product _ _
      _ ≤ 2 ^ K * 2 ^ (L * K) := Nat.mul_le_mul hYs_le hSs_le
      _ = 2 ^ (K + L * K) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * L * K) := Nat.pow_le_pow_right (by decide) hexp
  have hpow_lt : 2 ^ (2 * L * K) < 2 ^ (4 * L * K) := by
    have hexp_lt : 2 * L * K < 4 * L * K :=
      Nat.mul_lt_mul_of_pos_right (by omega : 2 * L < 4 * L) hk
    exact Nat.pow_lt_pow_right (by decide) hexp_lt
  have hAll_lt : 2 ^ (4 * L * K) * #AllBad < 2 ^ (4 * L * K) * Fintype.card Ω := by
    calc 2 ^ (4 * L * K) * #AllBad
        ≤ 2 ^ (4 * L * K) * ∑ p ∈ Pairs, #(Bad p.1 p.2) :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Pairs, 2 ^ (4 * L * K) * #(Bad p.1 p.2) := mul_sum _ _ _
      _ ≤ ∑ _p ∈ Pairs, Fintype.card Ω := sum_le_sum hper
      _ = #Pairs * Fintype.card Ω := by simp
      _ ≤ 2 ^ (2 * L * K) * Fintype.card Ω := Nat.mul_le_mul_right _ hPairs_le
      _ < 2 ^ (4 * L * K) * Fintype.card Ω := Nat.mul_lt_mul_of_pos_right hpow_lt hΩ_pos
  have hproper : #AllBad < #(univ : Finset Ω) := by
    rw [card_univ]
    exact Nat.lt_of_mul_lt_mul_left hAll_lt
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hproper
  refine ⟨fun v => univ.image fun i : Fin t => f (v, i), ?_, ?_⟩
  · intro v
    exact card_image_le.trans (by simp [t])
  · intro Y hY
    by_contra hge
    have hK_le : K ≤ #(univ.filter fun v => Disjoint (univ.image fun i : Fin t => f (v, i)) Y) :=
      Nat.le_of_not_lt hge
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hK_le
    have hpair : (Y, S) ∈ Pairs :=
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hY⟩,
        mem_powersetCard.mpr ⟨subset_univ _, hS_card⟩⟩
    have hfBad : f ∈ Bad Y S := by
      refine Fintype.mem_piFinset.mpr fun x => ?_
      split_ifs with hx
      · have hv : x.1 ∈ S := (mem_product.mp hx).1
        have hdisj : Disjoint (univ.image fun i : Fin t => f (x.1, i)) Y :=
          (mem_filter.mp (hS_sub hv)).2
        have hmem : f x ∈ univ.image fun i : Fin t => f (x.1, i) :=
          mem_image.mpr ⟨x.2, mem_univ _, rfl⟩
        exact mem_compl.mpr (disjoint_left.mp hdisj hmem)
      · exact mem_univ _
    exact hf (mem_biUnion.mpr ⟨(Y, S), hpair, hfBad⟩)

end DenseLists

end UnitDenseLists

-- ===== BuildMasks.lean =====
/-!
A public mask table can be chosen before the input. The proof uses
finite counting. The cost of searching for such a table is not bounded
by the online resource product.
-/
noncomputable section UnitBuildMasks
namespace BuildMasks
open Finset PoolMasks ListCover
variable {d L K q a : ℕ}

private lemma layer_size (s L : ℕ) (hd : d ≤ 2^L) :
    #((univ : Finset (Fin d)).powersetCard s) ≤ 2^(L*s) := by
  rw [card_powersetCard,card_univ,Fintype.card_fin,pow_mul]
  calc
    _ ≤ s.factorial * d.choose s := Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
    _ = d.descFactorial s := Nat.descFactorial_eq_factorial_mul_choose .. |>.symm
    _ ≤ d^s := Nat.descFactorial_le_pow d s
    _ ≤ _ := Nat.pow_le_pow_left hd _

theorem build (hd : d ≤ 2^L) (hl : 0 < L) (hk : 64*(2*L)*q ≤ K) (hK : 0 < K) :
    ∃ F : Family d K, (∀ v, #(F v) ≤ 2*L) ∧ Expands F (2*L) q := by
  let W := Fin d × Fin (2*L)
  let Ω := W → Fin K
  let R := fun S : Finset (Fin d) => S ×ˢ (univ : Finset (Fin (2*L)))
  let bad := fun S : Finset (Fin d) =>
    univ.filter (fun f : Ω => #((R S).image f) ≤ L*#S)
  let broke := fun s => ((univ : Finset (Fin d)).powersetCard s).biUnion bad
  have card : Fintype.card Ω = K^(Fintype.card W) := by simp [Ω]
  have one {s} (hs : s ≤ q) (S : Finset (Fin d)) (hS : #S=s) :
      2^(4*(L*s)) * #(bad S) ≤ Fintype.card Ω := by
    have hu : #(R S)=2*(L*s) := by simp [R,hS];ring
    have hv : 64*(L*s) ≤ K := calc
      _ ≤ 64*(2*L)*s := by nlinarith
      _ ≤ 64*(2*L)*q := Nat.mul_le_mul_left _ hs
      _ ≤ _ := hk
    rw [card]
    unfold bad
    rw [hS]
    exact ImageTail.tail _ hu hv hK
  have stage (s : ℕ) (hs : s ∈ Icc 1 (min d q)) :
      2^(2*L) * #(broke s) ≤ Fintype.card Ω := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hs
    let layer := (univ : Finset (Fin d)).powersetCard s
    have le : L ≤ L*s := Nat.le_mul_of_pos_right _ lo
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(L*s) by positivity)
    calc
      _ = 2^(L*s+2*L) * #(broke s) := by rw [pow_add,mul_assoc]
      _ ≤ 2^(4*(L*s)) * ∑ S ∈ layer, #(bad S) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) card_biUnion_le
      _ = ∑ S ∈ layer, 2^(4*(L*s)) * #(bad S) := mul_sum _ _ _
      _ ≤ ∑ _ ∈ layer, Fintype.card Ω := sum_le_sum fun S hS =>
        one (hi.trans (min_le_right _ _)) S (mem_powersetCard.mp hS).2
      _ = #layer * Fintype.card Ω := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (layer_size _ _ hd)
  have hn : #(Icc 1 (min d q)) < 2^(2*L) := by
    rw [Nat.card_Icc]
    have hlt : 2^L < 2^(2*L) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hp : 0 < Fintype.card Ω := by rw [card];positivity
  have all : 2^(2*L) * #((Icc 1 (min d q)).biUnion broke) <
      2^(2*L) * #(univ : Finset Ω) := by
    rw [card_univ]
    calc
      _ ≤ 2^(2*L) * ∑ s ∈ Icc 1 (min d q), #(broke s) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ s ∈ Icc 1 (min d q), 2^(2*L)*#(broke s) := mul_sum _ _ _
      _ ≤ ∑ _ ∈ Icc 1 (min d q), Fintype.card Ω := sum_le_sum stage
      _ = #(Icc 1 (min d q))*Fintype.card Ω := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right hn hp
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left all)
  let F := fun v : Fin d => univ.image (fun y : Fin (2*L) => f (v,y))
  refine ⟨F,fun v => card_image_le.trans (by simp),?_⟩
  intro S hnS hSq
  have eq : lit F S = (R S).image f := by
    ext z
    simp [F,lit,R]
    constructor
    · rintro ⟨v,hv,y,e⟩
      exact ⟨(v,y),mem_product.mpr ⟨hv,mem_univ _⟩,e⟩
    · rintro ⟨⟨v,y⟩,h,e⟩
      exact ⟨v,(mem_product.mp h).1,y,e⟩
  have hs : #S ∈ Icc 1 (min d q) :=
    mem_Icc.mpr ⟨card_pos.mpr hnS, le_min (by simpa using card_le_univ S) hSq⟩
  have outside : f ∉ bad S := fun hh =>
    hf (mem_biUnion.mpr ⟨#S,hs, mem_biUnion.mpr ⟨S, mem_powersetCard.mpr
      ⟨subset_univ _,rfl⟩,hh⟩⟩)
  have large : L*#S < #((R S).image f) := Nat.lt_of_not_ge
    fun hh => outside (mem_filter.mpr ⟨mem_univ _,hh⟩)
  rw [eq,mul_assoc]
  omega

def count (a L : ℕ) := 64*(2*L)*(8*a*(1024*L))

theorem tables (hd : d ≤ 2^L) (hl : 0 < L) (ha : 0 < a)
    (hs : count a L ^ 2 < d) :
    ∃ F P : Family d (count a L), PoolStep.Good F P a (1024*L) := by
  have hc : 0 < count a L := by unfold count; positivity
  obtain ⟨F,hF,he⟩ := build hd hl (q:=8*a*(1024*L)) (by rfl) hc
  obtain ⟨P,hP,hY⟩ := DenseLists.build (V:=Fin d) hc hl (by simpa using hd)
  have hq : a ≤ 8*a*(1024*L) := by
    calc
      _ ≤ 8*a := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨F,P,valid hF he ⟨hs,hP,hY⟩ (by positivity) rfl rfl,?_,
    fun _ h => hq.trans_lt (tiny hF he h)⟩
  intro v
  have h := he {v} (singleton_nonempty v) (by rw [card_singleton];omega)
  simp only [lit,singleton_biUnion,card_singleton] at h
  exact card_pos.mp (by omega)

end BuildMasks

end UnitBuildMasks

-- ===== PoolSize.lean =====
/-!
A bound uniform in the number of rounds. Small d uses singleton
masks directly. Constants are deliberately loose.
-/
noncomputable section UnitPoolSize
namespace PoolSize
open Finset BuildMasks PoolStep ListCover PoolMasks
variable {d k a L : ℕ}

def bits (d : ℕ) := max 1 (Nat.clog 2 d)

def root (d k : ℕ) :=
  Nat.find (show ∃ u : ℕ, d ≤ u^(k+1) from ⟨d, Nat.le_self_pow (by omega) d⟩)

theorem root_le (h : d ≤ a^(k+1)) : root d k ≤ a := by
  unfold root
  exact Nat.find_min' _ h

theorem enough (d k : ℕ) : d ≤ (root d k)^(k+1) := by
  unfold root
  exact Nat.find_spec (show ∃ u : ℕ, d ≤ u^(k+1) from ⟨d, Nat.le_self_pow (by omega) d⟩)

theorem positive (hd : 0 < d) (k : ℕ) : 0 < root d k := by
  by_contra! hh
  have bad := enough d k
  rw [Nat.eq_zero_of_le_zero hh,zero_pow (by omega)] at bad
  omega

theorem small_cube (hd : 0 < d) (hk : 2 ≤ k) : (root d k)^3 ≤ 8*d := by
  let b := root d k
  by_cases h : 1 < b
  · have he : (b-1)^(k+1) < d := by
      by_contra! hle
      have hbad : b ≤ b-1 := root_le hle
      omega
    have e : (b-1)^3 ≤ d :=
      (Nat.pow_le_pow_right (by omega : 0 < b-1) (by omega : 3 ≤ k+1)).trans he.le
    calc
      _ ≤ (2*(b-1))^3 := Nat.pow_le_pow_left (show b ≤ 2*(b-1) by omega) _
      _ = 8*(b-1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ e
  · exact (Nat.pow_le_pow_left (show b ≤ 1 by omega) 3).trans (by simp;omega)

private theorem exponential (n : ℕ) (hn : 256 ≤ n) :
    2^127*n^12 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have le : (n+1)^12 ≤ 2*n^12 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 256^12 by decide)
      calc
        _ = (256*(n+1))^12 := (mul_pow ..).symm
        _ ≤ (257*n)^12 := Nat.pow_le_pow_left (by omega) _
        _ = 257^12*n^12 := mul_pow ..
        _ ≤ (256^12*2)*n^12 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by rw [mul_assoc]
    calc
      _ ≤ 2^127*(2*n^12) := Nat.mul_le_mul_left _ le
      _ = (2^127*n^12)*2 := by ring
      _ ≤ _ := by rw [pow_succ 2 n];exact Nat.mul_le_mul_right _ ih

theorem fallback (hd : 0 < d) (hk : 2 ≤ k)
    (h : d ≤ (count (root d k) (bits d))^2) : d ≤ 2^256 := by
  let a := root d k
  let L := bits d
  have ha : 0 < a := positive hd _
  have eq : count a L = 2^20*L^2*a := by unfold count;ring
  have hb : d ≤ (2^20*L^2*a)^2 := by rw [←eq];exact h
  have a1 : a ≤ 2^43*L^4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
    calc
      _ = a^3 := by ring
      _ ≤ 8*d := small_cube hd hk
      _ ≤ 8*(2^20*L^2*a)^2 := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have low : d ≤ 2^126*L^12 := by
    calc
      _ ≤ (2^20*L^2*(2^43*L^4))^2 :=
        hb.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ a1) _)
      _ = _ := by ring
  by_contra! he
  have hlt : 256 < Nat.clog 2 d := by
    by_contra! hx
    exact he.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hx)
  have hl : L = Nat.clog 2 d := max_eq_right (by omega)
  have hprev : 2^(L-1)<d := by
    rw [hl]
    exact Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have pow : 2^L< 2*d := by
    conv => lhs; rw [show L=L-1+1 by omega,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hprev (by decide)
  have bad := (exponential L (by omega)).trans_lt pow
  omega

def masks (d k : ℕ) :=
  if count (root d k) (bits d) ^ 2 < d then count (root d k) (bits d) else d

theorem exists_good (hd : 0 < d) (k : ℕ) :
    ∃ F P : Family d (masks d k), Good F P (root d k) (1024*bits d) := by
  by_cases h : count (root d k) (bits d)^2 < d
  · rw [masks,if_pos h]
    have hi : d ≤ 2^(bits d) := (Nat.clog_le_iff_le_pow (by decide)).mp (le_max_right _ _)
    exact tables hi ((show 0<1 by decide).trans_le (le_max_left _ _)) (positive hd _) h
  · rw [masks,if_neg h]
    refine ⟨fun v => {v}, fun _ => ∅,PoolMasks.trivial _ _ _,fun _ => singleton_nonempty _,?_⟩
    intro T h
    obtain ⟨v,hv⟩ := h.1
    have he : part (fun z : Fin d => {z}) T v = {v} := by
      ext z
      simp only [part,mem_filter,mem_singleton]
      grind
    exact (h.2 v (by rw [he,card_singleton])).elim

theorem budget {N : ℕ} (hd : 0 < d) (hn : d ≤ N) (hk : 2 ≤ k) :
    masks d k ≤ 2^256 + count (root N k) (bits N) := by
  unfold masks
  split
  · refine le_trans ?_ (Nat.le_add_left _ _)
    have h1 : root d k ≤ root N k := root_le (hn.trans (enough N k))
    have h2 : bits d ≤ bits N := max_le_max (le_refl _) (Nat.clog_mono_right _ hn)
    unfold count
    gcongr
  · exact (fallback hd hk (by omega)).trans (Nat.le_add_right _ _)

end PoolSize

end UnitPoolSize

-- ===== BlockShape.lean =====
section UnitBlockShape
namespace BlockShape

def groups (D : ℕ) := Nat.sqrt D

def width (D : ℕ) := (D - 1) / groups D + 1

theorem bounds {D : ℕ} (h : 0 < D) :
    1 ≤ groups D ∧ groups D * groups D ≤ D ∧ 1 ≤ width D ∧ groups D ≤ width D ∧
      width D ≤ groups D + 2 ∧ (groups D - 1) * width D < D ∧ D ≤ groups D * width D := by
  have hg1 : 1 ≤ groups D := Nat.sqrt_pos.mpr h
  have hg_sq : groups D * groups D ≤ D := Nat.sqrt_le D
  have hg_lt : D < (groups D + 1) * (groups D + 1) := Nat.lt_succ_sqrt D
  have hw1 : 1 ≤ width D := Nat.succ_le_succ (Nat.zero_le _)
  have hq_ge : groups D - 1 ≤ (D - 1) / groups D := by
    rw [Nat.le_div_iff_mul_le hg1]
    have hmul : (groups D - 1) * groups D + groups D = groups D * groups D := by
      have : groups D - 1 + 1 = groups D := Nat.sub_add_cancel hg1
      calc
        (groups D - 1) * groups D + groups D = (groups D - 1 + 1) * groups D := by
          rw [Nat.add_mul, Nat.one_mul]
        _ = groups D * groups D := by rw [this]
    omega
  have hgw : groups D ≤ width D := by
    unfold width
    omega
  have hq_le : (D - 1) / groups D ≤ groups D + 1 := by
    have hlt : D - 1 < groups D * (groups D + 2) := by
      have hsq : (groups D + 1) * (groups D + 1) = groups D * (groups D + 2) + 1 := by ring
      omega
    have hdiv : (D - 1) / groups D < groups D + 2 := Nat.div_lt_of_lt_mul hlt
    omega
  have hwg2 : width D ≤ groups D + 2 := by
    unfold width
    omega
  have hprev : (groups D - 1) * width D < D := by
    unfold width
    have h1 : (groups D - 1) * ((D - 1) / groups D + 1) ≤
        groups D * ((D - 1) / groups D) := by
      have hsplit : groups D * ((D - 1) / groups D) =
          (groups D - 1) * ((D - 1) / groups D) + (D - 1) / groups D := by
        have : groups D - 1 + 1 = groups D := Nat.sub_add_cancel hg1
        calc
          groups D * ((D - 1) / groups D) =
              (groups D - 1 + 1) * ((D - 1) / groups D) := by rw [this]
          _ = (groups D - 1) * ((D - 1) / groups D) + (D - 1) / groups D := by
              rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add, Nat.mul_one, hsplit]
      exact Nat.add_le_add_left hq_ge _
    have h2 : groups D * ((D - 1) / groups D) ≤ D - 1 := Nat.mul_div_le (D - 1) (groups D)
    omega
  have hcov : D ≤ groups D * width D := by
    unfold width
    have hlt : D - 1 < groups D * ((D - 1) / groups D + 1) := by
      have hdm := Nat.div_add_mod (D - 1) (groups D)
      have hmod := Nat.mod_lt (D - 1) hg1
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  exact ⟨hg1, hg_sq, hw1, hgw, hwg2, hprev, hcov⟩

def top (D g : ℕ) := min D ((g + 1) * width D) - 1

theorem last {D g : ℕ} (h : 0 < D) (hg : g < groups D) :
    top D g < D ∧ top D g / width D = g := by
  have hb := bounds h
  have hw1 : 1 ≤ width D := hb.2.2.1
  have hprev : (groups D - 1) * width D < D := hb.2.2.2.2.2.1
  have htop_lt_D : top D g < D := by
    unfold top
    have hmin : min D ((g + 1) * width D) ≤ D := min_le_left _ _
    omega
  have hge : g * width D ≤ top D g := by
    unfold top
    have hlt_D : g * width D < D := by
      have hle : g * width D ≤ (groups D - 1) * width D :=
        Nat.mul_le_mul_right (width D) (by omega)
      omega
    have hlt_next : g * width D < (g + 1) * width D := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hlt_min : g * width D < min D ((g + 1) * width D) := lt_min hlt_D hlt_next
    omega
  have hlt : top D g < (g + 1) * width D := by
    unfold top
    have hmin : min D ((g + 1) * width D) ≤ (g + 1) * width D := min_le_right _ _
    have hpos : 0 < (g + 1) * width D := Nat.mul_pos (Nat.succ_pos g) hw1
    omega
  have hdiv_ge : g ≤ top D g / width D := (Nat.le_div_iff_mul_le hw1).mpr hge
  have hdiv_lt : top D g / width D < g + 1 := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact hlt
  exact ⟨htop_lt_D, by omega⟩

theorem covers {D r : ℕ} (h : 0 < D) (hr : r < D) :
    r / width D < groups D ∧ r ≤ top D (r / width D) ∧ (∀ g, g < r / width D → top D g < r) := by
  have hb := bounds h
  have hw1 : 1 ≤ width D := hb.2.2.1
  have hcov : D ≤ groups D * width D := hb.2.2.2.2.2.2
  have hq_lt : r / width D < groups D := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le hr hcov
  have hr_le : r ≤ top D (r / width D) := by
    unfold top
    have hlt_next : r < (r / width D + 1) * width D := by
      have hdm := Nat.div_add_mod r (width D)
      have hmod := Nat.mod_lt r hw1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / width D)]
      omega
    have hlt_min : r < min D ((r / width D + 1) * width D) := lt_min hr hlt_next
    omega
  have hprev_lt : ∀ g, g < r / width D → top D g < r := by
    intro g hg
    unfold top
    have hle1 : (g + 1) * width D ≤ (r / width D) * width D :=
      Nat.mul_le_mul_right (width D) (by omega)
    have hle2 : (r / width D) * width D ≤ r := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le r (width D)
    have hmin : min D ((g + 1) * width D) ≤ (g + 1) * width D := min_le_right _ _
    have hpos : 0 < r := by
      have : 0 < (g + 1) * width D := Nat.mul_pos (Nat.succ_pos g) hw1
      omega
    omega
  exact ⟨hq_lt, hr_le, hprev_lt⟩

end BlockShape

end UnitBlockShape

-- ===== Multiplicity.lean =====
noncomputable section UnitMultiplicity
namespace Multiplicity
open Finset

variable {N : ℕ}

def support (x : Fin N → ℕ) := univ.image x

def mult (x : Fin N → ℕ) (a : ℕ) := #(univ.filter (fun j => x j = a))

theorem positive (x : Fin N → ℕ) (a : ℕ) (ha : a ∈ support x) : 0 < mult x a := by
  rcases mem_image.mp ha with ⟨j, _, hj⟩
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩

theorem cancel (x : Fin N → ℕ) (f : ℕ → ℝ) :
    (∑ j, f (x j) / (mult x (x j) : ℝ)) = ∑ a ∈ support x, f a := by
  have hmaps : ∀ j ∈ (univ : Finset (Fin N)), x j ∈ support x := fun j hj =>
    mem_image_of_mem x hj
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun a ha => ?_
  have hinner :
      (∑ j ∈ univ.filter (fun j => x j = a), f (x j) / (mult x (x j) : ℝ)) =
        ∑ _j ∈ univ.filter (fun j => x j = a), f a / (mult x a : ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  rw [hinner, sum_const, nsmul_eq_mul]
  have hne : (mult x a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (positive x a ha).ne'
  exact mul_div_cancel₀ (f a) hne

theorem filter (x : Fin N → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j, if P (x j) then 1 / (mult x (x j) : ℝ) else 0) =
      (#((support x).filter P) : ℝ) := by
  have hrew :
      (∑ j, if P (x j) then 1 / (mult x (x j) : ℝ) else 0) =
        ∑ j, (if P (x j) then (1 : ℝ) else 0) / (mult x (x j) : ℝ) := by
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hrew, cancel x (fun a => if P a then (1 : ℝ) else 0)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end Multiplicity

end UnitMultiplicity

-- ===== BlockIndex.lean =====
/-!
No positional tie breaking is used. A processor is a distinct input
value, numbered by the count of smaller distinct values. Its physical
copies perform identical work.
-/
noncomputable section UnitBlockIndex
namespace BlockIndex
open Finset BlockShape Multiplicity
variable {S : Finset ℕ} {a b r g N : ℕ}

def rank (S : Finset ℕ) (a : ℕ) := #(S.filter (· < a))

theorem rank_lt (ha : a ∈ S) : rank S a < #S := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => (lt_irrefl a) (mem_filter.mp (h ha)).2⟩

theorem strict (ha : a ∈ S) (hab : a < b) : rank S a < rank S b := by
  apply card_lt_card
  refine ⟨?_,fun h => (lt_irrefl a) (mem_filter.mp (h (mem_filter.mpr ⟨ha,hab⟩))).2⟩
  intro x hx
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,hl.trans hab⟩

theorem rank_mono (hab : a ≤ b) : rank S a ≤ rank S b :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le hab⟩)

theorem inj (ha : a ∈ S) (hb : b ∈ S) (he : rank S a = rank S b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact ((strict ha h).ne he).elim
  · exact h
  · exact ((strict hb h).ne he.symm).elim

theorem all_ranks (S : Finset ℕ) : S.image (rank S) = range #S := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (rank_lt ha)
  · have h : Set.InjOn (rank S) ↑S := fun _ ha _ hb he => inj ha hb he
    rw [card_range,card_image_of_injOn h]

theorem filled (hr : r < #S) : ∃ a ∈ S, rank S a = r := by
  apply mem_image.mp
  rw [all_ranks]
  exact mem_range.mpr hr

def atRank (S : Finset ℕ) (r : ℕ) :=
  if h : r < #S then Classical.choose (filled h) else 0

theorem point (hr : r < #S) : atRank S r ∈ S ∧ rank S (atRank S r) = r := by
  rw [atRank,dif_pos hr]
  exact Classical.choose_spec (filled hr)

def group (S : Finset ℕ) (a : ℕ) := rank S a / width #S
def off (S : Finset ℕ) (a : ℕ) := rank S a % width #S
def endpoint (S : Finset ℕ) (g : ℕ) := atRank S (BlockShape.top #S g)

theorem pos (ha : a ∈ S) : 0 < #S := card_pos.mpr ⟨_,ha⟩

theorem in_group (ha : a ∈ S) : group S a < groups #S :=
  (covers (pos ha) (rank_lt ha)).1

theorem in_slot (ha : a ∈ S) : off S a < width #S :=
  Nat.mod_lt _ (bounds (pos ha)).2.2.1

theorem slot_unique (ha : a ∈ S) (hb : b ∈ S) (hg : group S a = group S b)
    (he : off S a = off S b) : a = b := by
  apply inj ha hb
  have h := Nat.div_add_mod (rank S a) (width #S)
  unfold group at hg
  unfold off at he
  rw [hg,he] at h
  exact h.symm.trans (Nat.div_add_mod _ _)

theorem cap (ha : a ∈ S) : a ≤ endpoint S (group S a) := by
  have hl := (last (pos ha) (in_group ha)).1
  have h := (covers (pos ha) (rank_lt ha)).2.1
  by_contra! hbad
  have he := strict (point hl).1 hbad
  rw [(point hl).2] at he
  exact he.not_ge h

theorem above (ha : a ∈ S) (hg : g < group S a) : endpoint S g < a := by
  have hl := (last (pos ha) (hg.trans (in_group ha))).1
  have h := (covers (pos ha) (rank_lt ha)).2.2 g hg
  by_contra! hbad
  have he := rank_mono (S:=S) hbad
  unfold endpoint at he
  rw [(point hl).2] at he
  exact h.not_ge he

theorem mem (x : Fin N → ℕ) (i : Fin N) : x i ∈ support x := mem_image_of_mem _ (mem_univ i)

theorem exists_processor (x : Fin N → ℕ) (hr : r < #(support x)) :
    ∃ i : Fin N, rank (support x) (x i) = r := by
  obtain ⟨a,ha,he⟩ := filled hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨i,he⟩

end BlockIndex

end UnitBlockIndex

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

-- ===== PoolMatch.lean =====
/-!
Instantiate the simultaneous search algorithm on all distinct ranks.
Several physical rows can share a rank. Calling the Boolean oracle on
a pointwise relabeling never changes the number of rows or the modulus.
The representative in the definition of lift only indexes a common
answer: theorem copies proves that every physical copy gets this bit.
-/
noncomputable section UnitPoolMatch
namespace PoolMatch
open Finset Multiplicity SameMask PoolSize
open scoped Classical
variable {N M k D : ℕ}

abbrev size (x : Fin N → ℕ) := #(support x)
def idx (x : Fin N → ℕ) (i : Fin N) : Fin (size x) :=
  ⟨BlockIndex.rank (support x) (x i),BlockIndex.rank_lt (BlockIndex.mem x i)⟩
def rep (x : Fin N → ℕ) (v : Fin (size x)) : Fin N :=
  (BlockIndex.exists_processor x v.isLt).choose
def value (x : Fin N → ℕ) (v : Fin (size x)) := x (rep x v)

theorem idx_rep (x : Fin N → ℕ) (v : Fin (size x)) : idx x (rep x v) = v :=
  Fin.ext (BlockIndex.exists_processor x v.isLt).choose_spec

theorem value_idx (x : Fin N → ℕ) (i : Fin N) : value x (idx x i) = x i :=
  BlockIndex.inj (BlockIndex.mem x _) (BlockIndex.mem x _)
    (congrArg Fin.val (idx_rep x (idx x i)))

def raw (O : Boolean N) (M : ℕ) (x : Fin N → ℕ) (f : Fin (size x) → Bool) (i : Fin N) :=
  read M (x i) (f (idx x i)) (fun q => O (fun j => query M q (x j) (f (idx x j))) i)

def lift (O : Boolean N) (M : ℕ) (x : Fin N → ℕ) : PoolStep.Oracle (size x) :=
  fun f v => raw O M x f (rep x v)

def edges (M : ℕ) (x : Fin N → ℕ) : PoolStep.Relation (size x) :=
  fun i => univ.filter fun v => value x v ∈ Partners.options M x (rep x i)

variable {O : Boolean N} {x : Fin N → ℕ}

theorem copies (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (f : Fin (size x) → Bool) (i : Fin N) :
    raw O M x f i ↔ lift O M x f (idx x i) := by
  have he : x (rep x (idx x i)) = x i := value_idx x i
  unfold lift raw
  change read M (x i) ((f ∘ idx x) i)
      (fun q => O (fun j => query M q (x j) ((f ∘ idx x) j)) i) ↔
    read M _ ((f ∘ idx x) (rep x (idx x i)))
      (fun q => O (fun j => query M q (x j) ((f ∘ idx x) j)) (rep x (idx x i)))
  rw [exact_mask hm _ ho x hx,exact_mask hm _ ho x hx]
  simp only [Mask,Hit,he]

theorem lift_ok (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M) :
    PoolStep.Correct (edges M x) (lift O M x) := by
  intro f i
  have e : lift O M x f i ↔ Mask M x (f ∘ idx x) (rep x i) :=
    exact_mask hm O ho x hx (f ∘ idx x) (rep x i)
  rw [e]
  simp only [Mask,Function.comp_apply,edges,mem_filter,mem_univ,true_and,Partners.mem]
  constructor
  · rintro ⟨j,r,hj,hit⟩
    exact ⟨idx x j,⟨j,r,(value_idx x j).symm,hit⟩,hj⟩
  · rintro ⟨v,⟨j,r,hj,hit⟩,hv⟩
    refine ⟨rep x v,r,by rwa [idx_rep],?_⟩
    unfold Hit at *
    rw [hj] at hit
    exact hit

theorem neighbors (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    ((edges M x (idx x i)).image (value x)) = Partners.options M x i := by
  have he : x (rep x (idx x i)) = x i := value_idx x i
  ext z
  simp only [mem_image,edges,mem_filter,mem_univ,true_and,Partners.mem,Hit,he]
  constructor
  · rintro ⟨v,⟨j,r,hj,h⟩,rfl⟩
    exact ⟨j,r,hj,h⟩
  · rintro ⟨j,r,rfl,h⟩
    exact ⟨idx x j,⟨j,r,(value_idx x j).symm,h⟩,value_idx x j⟩

def answer (M z : ℕ) : Option ℕ → ℕ
  | none => 0
  | some v => Partners.pack M v (Partners.mate M z v)

def run (O : Boolean N) (M k D : ℕ) (x : Fin N → ℕ) (i : Fin N) : ℕ :=
  let d := size x
  let ex := exists_good (d:=d) (card_pos.mpr ⟨_,BlockIndex.mem x i⟩) k
  let F := ex.choose
  let P := ex.choose_spec.choose
  answer M (x i) (PoolSearch.go (lift O M x) F P (value x) D (root d k) (1024*bits d)
      k univ (idx x i))

theorem correct (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hD : 0 < D) (hd : M ≤ 2^D) (k : ℕ) (i : Fin N) :
    Partners.Right M x i (run O M k D x i) := by
  let d := size x
  have hn : 0 < d := card_pos.mpr ⟨_,BlockIndex.mem x i⟩
  let ex := exists_good hn k
  let F := ex.choose
  let P := ex.choose_spec.choose
  have words : PoolStep.Words (value x) D := fun j => (hx _).trans_le hd
  have hpos : 0 < bits d := (show 0<1 by decide).trans_le (le_max_left _ _)
  let z := PoolSearch.go (lift O M x) F P (value x) D (root d k) (1024*bits d) k univ (idx x i)
  have hr : PoolSearch.proper ((edges M x (idx x i)).image (value x)) z :=
    PoolSearch.run (lift_ok hm ho hx) hD words ex.choose_spec.choose_spec (by positivity)
      (positive hn k) (enough d k) _
  rw [neighbors] at hr
  change Partners.Right M x i (answer M (x i) z)
  cases e : z with
  | none =>
    rw [e] at hr
    refine .inl ⟨rfl,?_⟩
    rintro ⟨j,r,h⟩
    have bad : x j ∈ Partners.options M x i := Partners.mem.mpr ⟨j,r,rfl,h⟩
    change Partners.options M x i = ∅ at hr
    simp [hr] at bad
  | some v =>
    rw [e] at hr
    exact .inr (Partners.report hx hr)

theorem quartic (hn : 4 ≤ N) (ho : Correct (N^4) O) (hx : ∀ j, x j < N^4)
    (k : ℕ) (i : Fin N) :
    Partners.Right (N^4) x i (run O (N^4) k (4*bits N) x i) := by
  have hm : 90 ≤ N^4 := le_trans (by decide : 90 ≤ 4^4) (Nat.pow_le_pow_left hn _)
  have hp : 0 < bits N := (show 0 < 1 by decide).trans_le (le_max_left _ _)
  apply correct hm ho hx (by positivity)
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow (by decide)).mp (le_max_right _ _)) _

theorem budget (hk : 2 ≤ k) (i : Fin N) :
    masks (size x) k ≤ 2^256 + BuildMasks.count (root N k) (bits N) :=
  PoolSize.budget (card_pos.mpr ⟨_,BlockIndex.mem x i⟩)
    (card_image_le.trans (by simp)) hk

end PoolMatch

end UnitPoolMatch

-- ===== PoolAudit.lean =====
section UnitPoolAudit
#check @PoolStep.Correct
#check @PoolSearch.run
#check @PoolSize.masks
#check @PoolMatch.copies
#check @PoolMatch.quartic
#check @PoolMatch.budget
#print axioms ImageTail.tail
#print axioms DenseLists.build
#print axioms ListCover.hits
#print axioms ListCover.length
#print axioms PoolMasks.shrink
#print axioms PoolMasks.dense
#print axioms PoolMasks.valid
#print axioms BuildMasks.build
#print axioms BuildMasks.tables
#print axioms PoolStep.sound
#print axioms PoolStep.survive
#print axioms PoolSearch.run
#print axioms PoolSize.fallback
#print axioms PoolSize.exists_good
#print axioms PoolSize.budget
#print axioms SameMask.exact_mask
#print axioms PoolMatch.copies
#print axioms PoolMatch.lift_ok
#print axioms PoolMatch.neighbors
#print axioms PoolMatch.correct
#print axioms PoolMatch.quartic
#print axioms PoolMatch.budget

end UnitPoolAudit
