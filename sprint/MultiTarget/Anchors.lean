import Density

/-!
Two spare inner indices serve as anchors. Every query has a known right edge
that hits the first left input only, and a second one hitting the other left
input only. The ordinary edges test the matrix product. No position labels
or external witness channels are needed.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags
variable {n L d : ℕ} {strict : Bool}

def owns (X : ListOf n L) (y z : Edge n) : Prop :=
  y.2 = z.1 ∧ ∃ i, X i = some (z.2,y.1)

theorem by_item (hn : 3 ≤ n) (X Y : ListOf n L) (z : Edge n) :
    decision d strict X Y z ↔ ∃ y, (∃ j, Y j = some y) ∧ owns X y z := by
  rw [decision_iff hn]
  constructor
  · rintro ⟨x,y,⟨i,hx⟩,hy,h₁,h₂,h₃⟩
    exact ⟨y,hy,h₂,i,by rw [hx,show (z.2,y.1) = x from Prod.ext h₃ h₁.symm]⟩
  · rintro ⟨y,hy,hy',hx⟩
    exact ⟨(z.2,y.1),y,hx,hy,rfl,hy',rfl⟩

theorem with_tray (hn : 3 ≤ n) (X : ListOf n L) {y z : Edge n} (hy : ¬owns X y z)
    (p : Edge n) {s : Option (Edge n)} (hs : s = none ∨ s = some y) :
    decision d strict X (tray L p s) z ↔ owns X p z := by
  rw [by_item hn]
  constructor
  · rintro ⟨q,hq,hq'⟩
    rcases tray_item hs hq with e|e
    · exact e ▸ hq'
    · exact (hy (e ▸ hq')).elim
  · exact fun h => ⟨p,⟨0,tray_head _ _⟩,h⟩

theorem with_one (hn : 3 ≤ n) (X : ListOf n L) (z p : Edge n) :
    decision d strict X (repeated L p 1) z ↔ owns X p z := by
  rw [by_item hn]
  constructor
  · rintro ⟨q,⟨j,hj⟩,hq⟩
    unfold repeated at hj
    split at hj
    · exact (Option.some.inj hj).symm ▸ hq
    · contradiction
  · exact fun h => ⟨p,⟨0,by simp [repeated]⟩,h⟩

namespace Anchors

def rows (L : ℕ) (k : Fin n) (p : Option (Edge n)) : ListOf n L :=
  fun i => if h : i.val < n then some (⟨i.val,h⟩,k) else p

theorem rows_iff (hn : n ≤ L) (k : Fin n) (p : Option (Edge n)) (y z : Edge n) :
    owns (rows L k p) y z ↔ y.2 = z.1 ∧ (y.1 = k ∨ p = some (z.2,y.1)) := by
  unfold owns
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,e⟩
    unfold rows at e
    split at e
    · exact Or.inl (congrArg Prod.snd (Option.some.inj e)).symm
    · exact Or.inr e
  · rintro (e|e)
    · have h := z.2.isLt
      exact ⟨⟨z.2.val,by omega⟩,by simp [rows,h,e]⟩
    · exact ⟨⟨n,by omega⟩,by simp [rows,e]⟩

def up (k : Fin n) : Fin (n+2) := ⟨k.val+2,by omega⟩
def lift (e : Edge n) : Edge (n+2) := (up e.1,up e.2)
def zero (n : ℕ) : Fin (n+2) := ⟨0,by omega⟩
def one (n : ℕ) : Fin (n+2) := ⟨1,by omega⟩
def on (L : ℕ) (x : Edge n) := rows L (zero n) (some (lift x))
def off (n L : ℕ) := rows L (one n) none
def p (z : Edge n) : Edge (n+2) := (zero n,up z.1)
def q (z : Edge n) : Edge (n+2) := (one n,up z.1)

@[simp] theorem up_eq {k l : Fin n} : up k = up l ↔ k = l := by simp [up,Fin.ext_iff]
@[simp] theorem up_zero (k : Fin n) : up k ≠ zero n := by simp [up,zero,Fin.ext_iff]
@[simp] theorem up_one (k : Fin n) : up k ≠ one n := by simp [up,one,Fin.ext_iff]
@[simp] theorem zero_one (n : ℕ) : zero n ≠ one n := by simp [zero,one]
@[simp] theorem one_zero (n : ℕ) : one n ≠ zero n := (zero_one n).symm

theorem anchor (hL : n+2 ≤ L) (x z : Edge n) :
    owns (on L x) (p z) (lift z) ∧ owns (off n L) (q z) (lift z) ∧
    ¬owns (on L x) (q z) (lift z) ∧ ¬owns (off n L) (p z) (lift z) := by
  simp [on,off,rows_iff hL,p,q,lift]

theorem hit (hL : n+2 ≤ L) (x y z : Edge n) :
    owns (on L x) (lift y) (lift z) ↔ good x y z := by
  simp [on,rows_iff hL,lift,good]
  tauto

theorem miss (hL : n+2 ≤ L) (y z : Edge n) :
    ¬owns (off n L) (lift y) (lift z) := by
  simp [off,rows_iff hL,lift]

end Anchors
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Anchors.anchor
#print axioms MultiTarget.Signed.Anchors.hit
#print axioms MultiTarget.Signed.Anchors.miss
