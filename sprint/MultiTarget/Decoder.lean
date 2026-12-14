import FlatColumns
/-!
The final decoder may depend arbitrarily on the left list, the target
and the whole tuple of ratio coordinates. The joint alphabet is a bound
on the exact tuple attained at fixed left list and target.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags FiberCount Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool} {C : Type}

theorem by_mix (hn : 3 ≤ n) {X : ListOf n L} {x y z : Edge n}
    (hx : owns X x z) (hy : ¬owns X y z) (p : Box (L/2+1)) :
    decision d strict X (mix L x y p.1.val p.2.val) z ↔ 0 < p.1.val := by
  rw [by_item hn]
  constructor
  · rintro ⟨a,⟨i,hi⟩,ha⟩
    unfold mix at hi
    split at hi
    · omega
    split at hi
    · exact (hy ((Option.some.inj hi).symm ▸ ha)).elim
    · contradiction
  · intro e; exact ⟨x,⟨0,by simp [mix,e]⟩,hx⟩

namespace Decoder

abbrev Bank (n L : ℕ) (C : Type) := C → Ratio n L
variable {A : Bank n L C}

def word (A : Bank n L C) (X Y : ListOf n L) (z : Edge n) : C → ℝ :=
  fun c => (A c).result X Y z

def small (A : Bank n L C) :=
  ∀ X z, ∃ V : Finset (C → ℝ), 50 * V.card < (L/2+1)^2 ∧ ∀ Y, word A X Y z ∈ V

def decides (A : Bank n L C) (d : ℕ) (strict : Bool) :=
  ∀ X Y Y' z, word A X Y z = word A X Y' z →
    (decision d strict X Y z ↔ decision d strict X Y' z)

def limited (A : Bank n L C) (X : ListOf n L) (z : Edge n) :=
  ∃ V : Finset (C → ℝ), 50 * V.card < (L/2+1)^2 ∧ ∀ Y, word A X Y z ∈ V

def reads (A : Bank n L C) (d : ℕ) (strict : Bool) (X : ListOf n L) (z : Edge n) :=
  ∀ Y Y', word A X Y z = word A X Y' z →
    (decision d strict X Y z ↔ decision d strict X Y' z)

variable {X : ListOf n L} {z : Edge n}

theorem limited.coord (hs : limited A X z) (c : C) : (A c).bounded X z := by
  obtain ⟨V,hv,hall⟩ := hs
  exact ⟨V.image (fun v => v c),lt_of_le_of_lt (Nat.mul_le_mul_left 50 card_image_le) hv,
    fun Y => mem_image.mpr ⟨_,hall Y,rfl⟩⟩

theorem limited.repeat (hs : limited A X z) (x y : Edge n) :
    ∃ p q : Box (L/2+1), p ≠ q ∧ ∀ c, (A c).board X x y z p = (A c).board X x y z q := by
  obtain ⟨V,hv,hall⟩ := hs
  let f (p : Box (L/2+1)) : V := ⟨word A X (mix L x y p.1.val p.2.val) z,hall _⟩
  by_contra! hh
  have hi : Function.Injective f := by
    intro p q e
    by_contra ne
    obtain ⟨c,hc⟩ := hh p q ne
    exact hc (congrFun (congrArg Subtype.val e) c)
  have ht := Fintype.card_le_of_injective f hi
  simp only [Box,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,← sq] at ht
  omega

theorem limited.vertical (hs : limited A X z) (hp : ∀ c, (A c).Positive)
    (hd : reads A d strict X z) (hn : 3 ≤ n) {x y : Edge n}
    (hx : owns X x z) (hy : ¬owns X y z)
    {p q : Box (L/2+1)} (he : ∀ c, (A c).board X x y z p = (A c).board X x y z q) :
    p.1 = q.1 := by
  let k := min p.1.val q.1.val
  let r : Box (L/2+1) := (⟨p.1.val-k,by omega⟩,p.2)
  let s : Box (L/2+1) := (⟨q.1.val-k,by omega⟩,q.2)
  have h₁ : delta true p q = delta true r s := by simp [delta,FiberCount.coord,r,s,k]
  have h₂ : delta false p q = delta false r s := rfl
  have hh := hd (mix L x y r.1.val r.2.val) (mix L x y s.1.val s.2.val)
    (funext (fun c => (A c).shift (hp c) X x y z (hs.coord c) p q r s (he c) h₁ h₂))
  rw [by_mix hn hx hy r, by_mix hn hx hy s] at hh
  simp only [r,s,k] at hh
  exact Fin.ext (by omega)

theorem limited.no_effect (hs : limited A X z) (hp : ∀ c, (A c).Positive)
    (hd : reads A d strict X z) (hn : 3 ≤ n) {x y : Edge n}
    (hx : owns X x z) (hy : ¬owns X y z) {c : C} (h : (A c).visible X z x) :
    (A c).mass X y z = 0 ∧ (A c).paid X y z = 0 := by
  obtain ⟨p,q,hne,he⟩ := hs.repeat x y
  have heq := hs.vertical hp hd hn hx hy he
  exact (A c).silent (hp c) X x y z (hs.coord c) h p q hne (he c) heq

theorem reads.detect (hd : reads A d strict X z) (hp : ∀ c, (A c).Positive)
    (hn : 3 ≤ n) {x : Edge n} (hx : owns X x z) :
    ∃ c, (A c).visible X z x := by
  by_contra! hh
  have he : word A X (repeated L x 0) z = word A X (repeated L x 1) z := by
    funext c
    exact Classical.byContradiction (fun h => hh c ((A c).visible_of_ne (hp c) X z x h))
  have h₀ := (hd _ _ he).mpr ((with_one hn X z x).mpr hx)
  rw [by_item hn] at h₀
  simp [repeated] at h₀

end Decoder
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Decoder.limited.no_effect
#print axioms MultiTarget.Signed.Decoder.reads.detect
