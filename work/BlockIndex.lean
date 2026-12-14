import BlockShape
import Multiplicity

/-!
No positional tie breaking is used. A processor is a distinct input
value, numbered by the count of smaller distinct values. Its physical
copies perform identical work.
-/
noncomputable section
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
