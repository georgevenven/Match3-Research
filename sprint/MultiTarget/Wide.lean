import IdentityBatch
/-!
The width bound is attained by storing one value coordinate per right label.
A query-dependent linear readout counts the matching occurrences. The proof
is for every input list in the encoding, including multiplicities and fillers.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
open scoped Classical
variable {n L d : ℕ} {strict : Bool}
theorem Memory.mem_answers {H K V C : Type} [Fintype K] [Fintype V]
    (M : Memory n L H K V C) {X : ListOf n L} {z : Edge n} {w : C → ℝ} :
    w ∈ M.answers X z ↔ ∃ Y, M.word X Y z = w := by
  simp [Memory.answers]

namespace Wide

def table (n L : ℕ) : Memory n L Unit Empty (Edge n) Unit where
  head _ := ()
  key _ _ := Empty.elim
  value _ y i := if y = some i then 1 else 0
  query _ _ _ := Empty.elim
  read _ X z i := if owns X i z then 1 else 0
  outside _ _ _ := 0
  extra _ _ _ := 1
  nonneg _ _ _ := zero_le_one

def accepts (X : ListOf n L) (y : Option (Edge n)) (z : Edge n) :=
  ∃ t, y = some t ∧ owns X t z

theorem entry (X : ListOf n L) (y : Option (Edge n)) (z : Edge n) (c : Unit) :
    (table n L).weighted c X z y = if accepts X y z then 1 else 0 := by
  cases y <;> simp [Memory.weighted,Memory.amount,Memory.logit,Memory.valAt,table,
    accepts,mul_ite]

def hits (X Y : ListOf n L) (z : Edge n) :=
  univ.filter (fun i => accepts X (Y i) z)

theorem output (X Y : ListOf n L) (z : Edge n) (c : Unit) :
    (table n L).word X Y z c = ((hits X Y z).card:ℝ) / ((L:ℝ)+2) := by
  simp only [Memory.word,entry,hits,card_filter]
  simp [Memory.logit,table]
  ring

theorem count_iff (hn : 3 ≤ n) (X Y : ListOf n L) (z : Edge n) :
    0 < (hits X Y z).card ↔ decision d strict X Y z := by
  rw [card_pos,by_item hn]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨y,e,h⟩ := (mem_filter.mp hi).2
    exact ⟨y,⟨i,e⟩,h⟩
  · rintro ⟨y,⟨i,e⟩,h⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,y,e,h⟩⟩

theorem correct (hn : 3 ≤ n) : (table n L).Correct d strict := by
  refine ⟨fun _ _ w => 0 < w (),?_⟩
  intro X Y z
  dsimp only
  rw [output,← count_iff hn,lt_div_iff₀ (by positivity),zero_mul]
  exact Nat.cast_pos

theorem size (X : ListOf n L) (z : Edge n) : ((table n L).answers X z).card ≤ L+2 := by
  let out (j : Fin (L+2)) := fun _ : Unit => (j.val:ℝ) / ((L:ℝ)+2)
  have h : (table n L).answers X z ⊆ univ.image out := by
    intro w hw
    obtain ⟨Y,rfl⟩ := ((table n L).mem_answers).mp hw
    have hi : (hits X Y z).card ≤ L+1 := by simpa using card_le_univ (hits X Y z)
    exact mem_image.mpr ⟨⟨_,Nat.lt_succ_of_le hi⟩,mem_univ _,funext fun c => (output X Y z c).symm⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

theorem small (hL : 204 ≤ L) : (table n L).Small := by
  intro X z
  refine ⟨(table n L).answers X z,?_,fun Y => (Memory.mem_answers _).mpr ⟨Y,rfl⟩⟩
  have hl : L ≤ 2*(L/2)+1 := by omega
  have hi : 102 ≤ L/2 := by omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 50 (size X z))
  nlinarith only [hl,hi]

theorem width (n : ℕ) :
    Fintype.card Unit * (Fintype.card Empty + Fintype.card (Edge n)) = n^2 := by
  simp [Edge,sq]

end Wide
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Wide.correct
#print axioms MultiTarget.Signed.Wide.size
#print axioms MultiTarget.Signed.Wide.small
