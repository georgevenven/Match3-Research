import NarrowStates
/-!
If only the query can carry information about the left list into a right
read, a short reply requires a long query. This bound is insensitive to
rounding or arbitrary nonlinear processing of the reply. Fixing a single
target already suffices for this part of the argument.
-/
noncomputable section
namespace MultiTarget.Signed.QueryBits
open BatchTags Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool} {Q R : Type}
abbrev Mask (n : ℕ) := Fin n → Bool

def left (L : ℕ) (z : Edge n) (A : Mask n) : ListOf n L :=
  fun i => if h : i.val < n then
    if A ⟨i.val,h⟩ then some (z.2,⟨i.val,h⟩) else none
    else none

def right (L : ℕ) (z : Edge n) (B : Mask n) : ListOf n L :=
  fun i => if h : i.val < n then
    if B ⟨i.val,h⟩ then some (⟨i.val,h⟩,z.1) else none
    else none

theorem has_left (hL : n ≤ L+1) (z : Edge n) (A : Mask n) (k : Fin n) :
    (∃ i, left L z A i = some (z.2,k)) ↔ A k = true := by
  constructor
  · rintro ⟨i,e⟩
    unfold left at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    have hk := congrArg Prod.snd (Option.some.inj e)
    dsimp only at hk
    rwa [← hk]
  · intro h
    exact ⟨⟨k.val,by omega⟩,by simp [left,k.isLt,h]⟩

theorem test (hn : 3 ≤ n) (hL : n ≤ L+1) (z : Edge n) (A B : Mask n) :
    decision d strict (left L z A) (right L z B) z ↔ ∃ i, A i = true ∧ B i = true := by
  rw [by_item hn]
  constructor
  · rintro ⟨y,⟨j,e⟩,_,hx⟩
    unfold right at e
    split at e <;> try contradiction
    split at e <;> try contradiction
    refine ⟨y.1,(has_left hL z A y.1).mp hx,?_⟩
    rwa [← Option.some.inj e]
  · rintro ⟨k,ha,hb⟩
    exact ⟨(k,z.1),⟨⟨k.val,by omega⟩,by simp [right,k.isLt,hb]⟩,rfl,
      (has_left hL z A k).mpr ha⟩

def neg (A : Mask n) : Mask n := fun i => !(A i)

/-- Arbitrary alphabet R, including vectors over real numbers. -/
theorem transcripts [Fintype Q] (q : Mask n → Q) (a : Mask n → Mask n → R)
    (decode : Mask n → R → Prop)
    (access : ∀ X X', q X = q X' → ∀ Y, a X Y = a X' Y)
    (answer : ∀ X Y, decode X (a X Y) ↔ ∃ i, X i = true ∧ Y i = true)
    {s : ℕ} (bound : ∀ X, (univ.image (a X)).card ≤ s) :
    2^n ≤ Fintype.card Q * s := by
  let V := fun q₀ => (univ.filter (fun X => q X = q₀))
  let tag := fun X => a X (neg X)
  have hi : ∀ u, Set.InjOn tag ↑(V u) := by
    intro u X hx X' hx' e
    have he : q X = q X' := (mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm
    have h₁ : a X (neg X') = a X (neg X) := (access X X' he _).trans e.symm
    have h₂ : a X' (neg X) = a X' (neg X') := (access X' X he.symm _).trans e
    have ha := (answer X (neg X')).symm.trans (by rw [h₁,answer])
    have hb := (answer X' (neg X)).symm.trans (by rw [h₂,answer])
    funext i
    cases e₁ : X i <;> cases e₂ : X' i <;> try rfl
    · obtain ⟨j,hj,hj'⟩ := hb.mp ⟨i,e₂,by simp [neg,e₁]⟩
      simp [neg,hj] at hj'
    · obtain ⟨j,hj,hj'⟩ := ha.mp ⟨i,e₁,by simp [neg,e₂]⟩
      simp [neg,hj] at hj'
  have hf (u : Q) : (V u).card ≤ s := by
    rcases (V u).eq_empty_or_nonempty with h|⟨X,hX⟩
    · simp [h]
    rw [← card_image_of_injOn (hi u)]
    apply le_trans _ (bound X)
    apply card_le_card
    intro w hw
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨neg Y,mem_univ _,
      access X Y ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm) _⟩
  have h := sum_le_sum (s := univ) (fun u _ => hf u)
  have hcard := card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := q) (fun X _ => mem_univ _)
  unfold V at h
  rw [← hcard,sum_const,smul_eq_mul,card_univ,card_univ] at h
  simpa only [Mask,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

theorem lower [Fintype Q] (hn : 3 ≤ n) (hL : n ≤ L+1) (z : Edge n)
    (q : ListOf n L → Q) (reply : ListOf n L → ListOf n L → R)
    (decode : ListOf n L → R → Prop)
    (access : ∀ X X', q X = q X' → ∀ Y, reply X Y = reply X' Y)
    (answer : ∀ X Y, decode X (reply X Y) ↔ decision d strict X Y z)
    {s : ℕ} (bound : ∀ X, ∃ V : Finset R, V.card ≤ s ∧ ∀ Y, reply X Y ∈ V) :
    2^n ≤ Fintype.card Q * s := by
  apply transcripts (fun X => q (left L z X))
    (fun X Y => reply (left L z X) (right L z Y)) (fun X => decode (left L z X))
    (fun _ _ e _ => access _ _ e _)
    (fun _ _ => (answer _ _).trans (test hn hL z _ _))
  intro X
  obtain ⟨V,hv,he⟩ := bound (left L z X)
  apply le_trans _ hv
  apply card_le_card
  intro t ht
  obtain ⟨Y,_,rfl⟩ := mem_image.mp ht
  exact he _

end MultiTarget.Signed.QueryBits
#print axioms MultiTarget.Signed.QueryBits.test
#print axioms MultiTarget.Signed.QueryBits.lower
