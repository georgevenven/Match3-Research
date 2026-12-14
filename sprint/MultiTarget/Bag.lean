import ScoreModel
/-!
Full bag semantics for the simultaneous queries. A missing item is encoded
by the same filler on both sides. Neither side needs a distinguished order.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags
open scoped Classical
variable {n L d : ℕ}

def present (X : ListOf n L) (a : Edge n) : Bool := decide (∃ i, X i = some a)

def collapse (X Y : ListOf n L) : RowsOf n L d → Rows n 1
  | .inl i => (X i).elim (.inr (.inr (.inr 0))) Sum.inl
  | .inr (.inl j) => (Y j).elim (.inr (.inr (.inr 0))) (fun y => .inr (.inl y))
  | .inr (.inr (.inl z)) => target 1 z
  | .inr (.inr (.inr _)) => .inr (.inr (.inr 0))

theorem collapse_eval (X Y : ListOf n L) (x : RowsOf n L d) :
    seq d X Y x =
      tokens 1 (modulus n L d) (present X) (present Y) (collapse X Y x) := by
  rcases x with i|j|z|p
  · cases e : X i with
    | none => simp [seq,collapse,e,tokens]
    | some a =>
      have h : present X a = true := decide_eq_true ⟨i,e⟩
      simp [seq,collapse,e,tokens,h]
  · cases e : Y j with
    | none => simp [seq,collapse,e,tokens]
    | some b =>
      have h : present Y b = true := decide_eq_true ⟨j,e⟩
      simp [seq,collapse,e,tokens,h]
  · rfl
  · rfl

theorem decision_iff (hn : 3 ≤ n) (X Y : ListOf n L) (z : Edge n) (strict : Bool) :
    decision d strict X Y z ↔
      ∃ x y, (∃ i, X i = some x) ∧ (∃ j, Y j = some y) ∧ good x y z := by
  constructor
  · rintro ⟨i,j,_,eq⟩
    have hz := (simultaneous (d := 1) (large (d := d) (L := L) hn)
      (present X) (present Y) z false).mp
    have he : product (present X) (present Y) z := by
      apply hz
      refine ⟨collapse X Y i,collapse X Y j,by simp,?_⟩
      rw [← collapse_eval,← collapse_eval]
      exact eq
    obtain ⟨k,hx,hy⟩ := he
    exact ⟨(z.2,k),(k,z.1),of_decide_eq_true hx,of_decide_eq_true hy,rfl,rfl,rfl⟩
  · rintro ⟨x,y,⟨i,hi⟩,⟨j,hj⟩,h⟩
    refine ⟨.inl i,.inr (.inl j),by simp [Counts.goal],?_⟩
    have hw := want_bounds z
    have hl := large (d := d) (L := L) hn
    have he := (match_code x y z).mpr h
    simp only [Counts.goal,seq,hi,hj,Option.elim_some]
    rw [show modulus n L d - want z + low x + high y = modulus n L d by omega, Nat.mod_self]

/-- One distinguished edge followed by L identical optional entries. -/
def tray (L : ℕ) (a : Edge n) (x : Option (Edge n)) : ListOf n L :=
  fun i => if i = 0 then some a else x

lemma tray_head (a : Edge n) (x : Option (Edge n)) : tray L a x 0 = some a := by simp [tray]

lemma tray_item {a b x : Edge n} {p : Option (Edge n)} (hp : p = none ∨ p = some x)
    (h : ∃ i, tray L a p i = some b) : b = a ∨ b = x := by
  obtain ⟨i,hi⟩ := h
  unfold tray at hi
  split at hi
  · exact Or.inl (Option.some.inj hi.symm)
  rcases hp with e|e <;> rw [e] at hi
  · contradiction
  · exact Or.inr (Option.some.inj hi.symm)

theorem tray_iff (hn : 3 ≤ n) {x y z : Edge n} (bad : ¬good x y z)
    {p q : Option (Edge n)} (hp : p = none ∨ p = some x) (hq : q = none ∨ q = some y)
    {k l : Fin n} (hk : k ≠ y.1) (hl : l ≠ x.2) (strict : Bool) :
    decision d strict (tray L (z.2,k) p) (tray L (l,z.1) q) z ↔ k = l := by
  rw [decision_iff hn]
  constructor
  · rintro ⟨a,b,ha,hb,hg⟩
    rcases tray_item hp ha with rfl'|rfl' <;> rcases tray_item hq hb with e|e <;>
      rw [rfl',e] at hg
    · exact hg.1
    · exact (hk hg.1).elim
    · exact (hl hg.1.symm).elim
    · exact (bad hg).elim
  · intro e
    exact ⟨(z.2,k),(l,z.1),⟨0,tray_head _ _⟩,⟨0,tray_head _ _⟩,e,rfl,rfl⟩

theorem tray_score (T : Signals n) (a b z : Edge n) (x y : Option (Edge n)) :
    score T (tray L a x) (tray L b y) z =
      T a b z + L * cell T (some a) y z + L * cell T x (some b) z + (L:ℝ)^2 * cell T x y z := by
  simp [score,tray,Fin.sum_univ_succ,cell]
  ring

end MultiTarget.Signed
#print axioms MultiTarget.Signed.decision_iff
#print axioms MultiTarget.Signed.tray_iff
#print axioms MultiTarget.Signed.tray_score
