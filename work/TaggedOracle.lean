import CountOracle
import CubicTags

/-!
A single unweighted count oracle with modulus C does all the work.
For fixed b, t and labels, three small-sum cases and ten label sums
cover the whole input. The labels never change the witness policy.
-/
noncomputable section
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
