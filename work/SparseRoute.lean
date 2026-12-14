import SparseCheck

/-!
Two more layers publish block endpoints and retrieve the three
blocks for each of nine lanes. Every field passed from one stage to
the next is recovered by attention, including the row's own fields.
-/
noncomputable section
namespace SparseRoute
open Finset Multiplicity BlockShape BlockIndex BlockChain SparseRank SparseCells SparseCheck
open scoped Classical
variable {N L : ℕ}

def retain (L : ℕ) (w : Fin N → State) (i : Fin N) : State :=
  let k := fun j => (w j).tok
  ⟨keep L k k i,keep L k (fun j => (w j).r) i, keep L k (fun j => (w j).D) i⟩

theorem retain_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ) :
    retain L (ranked x) = ranked x := by
  funext i
  have he (j) (h : x i = x j) : rank (support x) (x j) = rank (support x) (x i) := by rw [h]
  unfold retain
  simp only [ranked]
  rw [keep_eq hl hn x x i (fun _ h => h.symm),keep_eq hl hn x _ i he,
    keep_eq hl hn x (fun _ => #(support x)) i (fun _ _ => rfl)]

structure Plan where
  info : State
  endAt : ℕ → ℕ

def third (L : ℕ) (w : Fin N → State) (i : Fin N) : Plan :=
  ⟨retain L w i,capWire L w⟩

def scheduled (x : Fin N → ℕ) (i : Fin N) : Plan := ⟨ranked x i,endpoint (support x)⟩

theorem third_eq [NeZero N] (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ) :
    third L (ranked x) = scheduled x := by
  funext i
  rw [third,retain_eq hl hn,cap_eq hl hn]
  rfl

structure Packet where
  info : State
  label : Lane → ℕ
  flag : Lane → ℕ → ℕ

def request (M : ℕ) (w : Plan) (l : Lane) := job (groups w.info.D) M w.endAt w.info.r l

def fourth (distinct : Bool) (M L : ℕ) (w : Fin N → Plan) (i : Fin N) : Packet :=
  let r := fun j => (w j).info
  let cells := block L r
  let state := retain L r i
  let asked := request M (w i)
  ⟨state,fun l => (asked l).a,fun l t =>
    if localFlag distinct M (width state.D) cells (asked l) t then 1 else 0⟩

def flags (distinct : Bool) (M L : ℕ) (x : Fin N → ℕ) (i : Fin N) : Packet :=
  ⟨ranked x i,fun l => (assigned M x i l).a,fun l t =>
    if localFlag distinct M (width #(support x)) (block L (ranked x)) (assigned M x i l) t
      then 1 else 0⟩

theorem fourth_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → ℕ) (distinct : Bool) (M : ℕ) :
    fourth distinct M L (scheduled x) = flags distinct M L x := by
  funext i
  unfold fourth
  dsimp only [scheduled]
  rw [retain_eq hl hn]
  rfl

/-- Each of the two routes uses the other class of rows as zero-payload
references. If only one distinct value occurs, every label is zero. -/
def mask (w : Fin N → Packet) (b : Bool) (j : Fin N) : Bool :=
  decide (decide ((w j).info.r = 0) = b)

def transmit (L : ℕ) (w : Fin N → Packet) (i : Fin N) (l : Lane) (b : Bool) (t : ℕ) :=
  ExactGather.gather L (w i).info.group (fun j => (w j).label l) (mask w b)
    (fun j => (w j).flag l t)

def finish (L : ℕ) (w : Fin N → Packet) (i : Fin N) :=
  let read := retain L (fun j => (w j).info) i
  ∃ (l : Lane) (b : Bool), 0 < transmit L w i l b read.off

theorem route_valid (distinct : Bool) (M L : ℕ) (x : Fin N → ℕ) (i : Fin N)
    (l : Lane) (b : Bool) :
    let w := flags distinct M L x
    ExactGather.valid (w i).info.group (fun j => (w j).label l) (mask w b) := by
  let w := flags distinct M L x
  let S := support x
  have hp : 0 < #S := pos (BlockIndex.mem x i)
  by_cases h : ∃ j, mask w b j = false
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,Or.inl hj⟩⟩
  have hD : #S ≤ 1 := by
    by_contra! hb
    obtain ⟨j,hj⟩ := exists_processor x hp
    obtain ⟨k,hk⟩ := exists_processor x hb
    cases b
    · exact h ⟨j, by simp [mask,w,flags,ranked,hj]⟩
    · exact h ⟨k, by simp [mask,w,flags,ranked,hk]⟩
  have hG : groups #S ≤ 1 := by nlinarith [(bounds hp).2.1]
  have hi : group (support x) (x i) < groups #S := in_group (BlockIndex.mem x i)
  have hj : (assigned M x i l).a < groups #S := (in_bounds M x i l).1
  have he : group (support x) (x i) = (assigned M x i l).a := by omega
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inr he⟩⟩

private theorem hit_condition (a b : ℕ) (P Q : Prop) [Decidable P] [Decidable Q] :
    0 < (if P ∧ a = b then (if Q then 1 else 0) else 0 : ℕ) ↔ P ∧ b = a ∧ Q := by
  by_cases h : P <;> by_cases k : a = b <;> by_cases e : Q <;> simp_all [eq_comm]

theorem finish_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (distinct : Bool)
    (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    finish L (flags distinct M L x) i ↔ accepts distinct M L x i := by
  let w := flags distinct M L x
  let t := off (support x) (x i)
  have he (l : Lane) (b : Bool) :
      0 < transmit L w i l b t ↔
      ∃ p, mask w b p = true ∧ (assigned M x p l).a = group (support x) (x i) ∧
        localFlag distinct M (width #(support x)) (block L (ranked x)) (assigned M x p l) t := by
    rw [transmit,ExactGather.gather_eq hl hn _ _ _ (route_valid distinct M L x i l b)]
    rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [mem_univ,true_and]
    apply exists_congr
    intro p
    change 0 < (if mask w b p = true ∧ group (support x) (x i) = (assigned M x p l).a then
      (if localFlag distinct M (width #(support x)) (block L (ranked x)) (assigned M x p l) t
        then 1 else 0) else 0) ↔ _
    exact hit_condition _ _ _ _
  have hc : retain L (fun j => (w j).info) i = ranked x i := congrFun (retain_eq hl hn x) i
  change (∃ l b, 0 < transmit L w i l b (retain L (fun j => (w j).info) i).off) ↔ _
  rw [hc]
  constructor
  · rintro ⟨l,b,h⟩
    obtain ⟨p,_,hp⟩ := (he l b).mp h
    exact ⟨p,l,hp⟩
  · rintro ⟨p,l,hp⟩
    let b := decide ((w p).info.r = 0)
    exact ⟨l,b,(he l b).mpr ⟨p,by simp [mask,b],hp⟩⟩

end SparseRoute
