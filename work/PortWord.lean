import AnchorBank
import GatherWords
import RealWords

/-! The input to a fixed family of selector matrices. The three fields
are exactly what a head will receive as query, key and payload. -/
noncomputable section
namespace PortWord
open Finset FourierLayer Grid

structure Port (J O : Type) where
  ask : J → ℝ
  key : J → ℝ
  send : O → ℝ

abbrev Family (H J O : Type) := H → Port J O
abbrev Reply (H O : Type) := H × O → ℝ
abbrev base (L : ℕ) := (2:ℝ)^L

def grid (L : ℕ) (x : ℝ) := ∃ z : ℤ, x = (z:ℝ) / (base L)^192
def whole (x : ℝ) := ∃ z : ℤ, x = (z:ℝ)
def query (L : ℕ) (x : ℝ) := grid L x ∧ |x| ≤ (base L)^10
def key (L : ℕ) (x : ℝ) := whole x ∧ |x| ≤ (base L)^10
def value (L : ℕ) (x : ℝ) := grid L x ∧ |x| ≤ 4*(base L)^2

variable {N L : ℕ} {H J O : Type}

def Good (L : ℕ) (p : Port J O) : Prop :=
  (∀ i, query L (p.ask i)) ∧ (∀ i, key L (p.key i)) ∧ ∀ o, value L (p.send o)

def blank (J O : Type) : Port J O := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩

open scoped Classical in
def clean (L : ℕ) (p : Port J O) := if Good L p then p else blank J O

theorem zero (L : ℕ) : grid L 0 := ⟨0,by simp⟩
theorem q_grid (L : ℕ) (x : ℝ) : grid L (q (base L) x) := ⟨_,rfl⟩
theorem int_grid (L : ℕ) {x : ℝ} (h : whole x) : grid L x := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z * ((2:ℤ)^L)^192,?_⟩
  unfold base
  push_cast
  field_simp

theorem from_key {x : ℝ} (h : key L x) : query L x := ⟨int_grid L h.1,h.2⟩

theorem small_nat {x : ℕ} (hl : 2 ≤ L) (hx : x ≤ 2^L) :
    key L x ∧ value L x := by
  have hr : 4 ≤ base L := HeadError.four_le_two_pow hl
  have hv : |(x:ℝ)| ≤ base L := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    unfold base
    exact_mod_cast hx
  have hi : whole x := ⟨(x:ℤ),by simp⟩
  exact ⟨⟨hi,hv.trans (le_self_pow₀ (by linarith) (by decide))⟩,int_grid L hi,hv.trans (by nlinarith)⟩

theorem small_zero (L : ℕ) : query L 0 ∧ key L 0 ∧ value L 0 := by
  have h : whole 0 := ⟨0,by simp⟩
  simp [query,key,value,zero,h]

theorem blank_good (L : ℕ) : Good L (blank J O) :=
  ⟨fun _ => (small_zero L).1, fun _ => (small_zero L).2.1, fun _ => (small_zero L).2.2⟩

theorem clean_good (L : ℕ) (p : Port J O) : Good L (clean L p) := by
  unfold clean
  split
  · assumption
  · exact blank_good _

theorem unclean {p : Port J O} (h : Good L p) : clean L p = p := if_pos h

theorem gatherQ {a : ℕ} (hl : 2 ≤ L) (ha : a ≤ 2^L) (i : Fin 3) :
    query L (ExactGather.Q L a i) := by
  obtain ⟨z,hz,he⟩ := GatherWords.query hl ha i
  refine ⟨int_grid L ⟨z,he⟩,?_⟩
  rw [he,base,← pow_mul,Nat.mul_comm]
  exact_mod_cast hz

theorem gatherK {a : ℕ} (hl : 2 ≤ L) (ha : a ≤ 2^L) (b : Bool) (i : Fin 3) :
    key L (ExactGather.K a b i) := by
  obtain ⟨z,hz,he⟩ := GatherWords.key hl ha b i
  refine ⟨⟨z,he⟩,?_⟩
  rw [he,base,← pow_mul,Nat.mul_comm]
  exact_mod_cast hz

def dot [Fintype J] (p r : Port J O) := ∑ t, p.ask t * r.key t

def pass [Fintype J] (mode : Mode) (L : ℕ) (x : Fin N → Family H J O)
    (i : Fin N) : Reply H O := fun a =>
  GenericHead.head mode (base L) (fun j => dot (x i a.1) (x j a.1)) (fun j => (x j a.1).send a.2)

end PortWord
