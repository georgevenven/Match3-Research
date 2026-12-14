import ShiftGT
import Match3

/-!
A position-free encoding with exactly 3n indexed tokens. The modulus is the
fourth power of that length. All tags are small signed integers.
-/
noncomputable section
namespace Shift
open DisjointCounts

variable {n : ℕ} [NeZero n]

abbrev Token (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n
def ask (i : Fin n) : Token n := .inl i
def dataX (j : Fin n) : Token n := .inr (.inl j)
def dataY (s : Fin n) : Token n := .inr (.inr s)

def tag (x y : Bits n) : Token n → ℤ
  | .inl _ => -4
  | .inr (.inl j) => if x j then 1 else 7
  | .inr (.inr s) => if y s then 3 else 10

def offset : Token n → ℤ
  | .inl i => -(i.val : ℤ)
  | .inr (.inl j) => j.val
  | .inr (.inr s) => -(s.val : ℤ)

def stride (n : ℕ) : ℤ := 81 * (n : ℤ)^3
def modulus (n : ℕ) := (3*n)^4

def code (x y : Bits n) (z : Token n) : ZMod (modulus n) :=
  ((stride n * offset z + tag x y z : ℤ) : ZMod (modulus n))

theorem stride_ge (n : ℕ) [NeZero n] : 81 ≤ stride n := by
  have h : (1 : ℤ) ≤ n := by exact_mod_cast NeZero.pos n
  have hc : (1:ℤ) ≤ (n : ℤ)^3 := one_le_pow₀ h
  unfold stride
  omega

theorem split_tags (u v : ℤ) (hv : -30 ≤ v) (hv' : v ≤ 30) :
    ((stride n * u + v : ℤ) : ZMod (modulus n)) = 0 ↔
      v = 0 ∧ (u : ZMod n) = 0 := by
  rw [CharP.intCast_eq_zero_iff (ZMod (modulus n)) (modulus n),
      CharP.intCast_eq_zero_iff (ZMod n) n,
      show (modulus n : ℤ) = stride n * n by unfold modulus stride; push_cast; ring]
  have h := stride_ge n
  have hn : stride n ≠ 0 := by omega
  constructor
  · intro hd
    have h' := dvd_trans (dvd_mul_right (stride n) (n:ℤ)) hd
    have ha : stride n ∣ v := (dvd_add_right (dvd_mul_right (stride n) u)).mp h'
    have haz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha (by omega)
    rw [haz, add_zero, mul_dvd_mul_iff_left hn] at hd
    exact ⟨haz,hd⟩
  · rintro ⟨rfl,hd⟩
    rw [add_zero]; exact mul_dvd_mul_left (stride n) hd

omit [NeZero n] in
theorem tag_bounds (x y : Bits n) (t : Token n) :
    -4 ≤ tag x y t ∧ tag x y t ≤ 10 := by
  rcases t with i | (j | s)
  · norm_num [tag]
  · cases h : x j <;> norm_num [tag,h]
  · cases h : y s <;> norm_num [tag,h]

theorem split_triple (x y : Bits n) (i : Fin n) (u v : Token n) :
    code x y (ask i) + code x y u + code x y v = 0 ↔
    tag x y u + tag x y v = 4 ∧
    ((offset (ask i) + offset u + offset v : ℤ) : ZMod n) = 0 := by
  have hu := tag_bounds x y u
  have hv := tag_bounds x y v
  unfold code
  rw [← Int.cast_add, ← Int.cast_add]
  have he : tag x y (ask i) = -4 := rfl
  rw [he, show (stride n * offset (ask i) + -4 + (stride n * offset u + tag x y u) +
          (stride n * offset v + tag x y v)) =
        stride n * (offset (ask i) + offset u + offset v) +
          (-4 + tag x y u + tag x y v) by ring,
      split_tags _ _ (by omega) (by omega)]
  exact and_congr (by omega) Iff.rfl

omit [NeZero n] in
theorem who (x y : Bits n) (u v : Token n) (h : tag x y u + tag x y v = 4) :
    ∃ j s, x j = true ∧ y s = true ∧
      ((u = dataX j ∧ v = dataY s) ∨ (u = dataY s ∧ v = dataX j)) := by
  rcases u with i | (j | s) <;> rcases v with l | (p | t) <;> simp only [tag] at h
  all_goals try omega
  all_goals split_ifs at h <;> try omega
  · exact ⟨j,t,by assumption,by assumption,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨p,s,by assumption,by assumption,Or.inr ⟨rfl,rfl⟩⟩

omit [NeZero n] in
theorem off_eq (i j s : Fin n) :
    ((offset (ask i) + offset (dataX j) + offset (dataY s) : ℤ) : ZMod n) = 0 ↔
      j = i + s := by
  simp only [ask, dataX, dataY, offset]
  push_cast
  rw [show (-(i.val : ZMod n) + j.val + -(s.val : ZMod n)) =
      (j.val : ZMod n) - ↑(i.val + s.val) by push_cast; ring, sub_eq_zero,
      ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt j.isLt,
      ← Fin.val_add, Fin.val_inj]

theorem encoded (x y : Bits n) (i : Fin n) :
    (∃ u v : Token n, code x y (ask i) + code x y u + code x y v = 0) ↔ corr x y i := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨ht,ho⟩ := (split_triple x y i u v).mp h
    obtain ⟨j,s,hx,hy,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := who x y u v ht
    · exact ⟨s, (off_eq i j s).mp ho ▸ hx, hy⟩
    · rw [add_right_comm] at ho
      exact ⟨s, (off_eq i j s).mp ho ▸ hx, hy⟩
  · rintro ⟨s,hx,hy⟩
    exact ⟨dataX (i+s), dataY s, (split_triple x y i _ _).mpr
      ⟨by norm_num [dataX,dataY,tag,hx,hy], (off_eq i (i+s) s).mpr rfl⟩⟩

theorem encoded_distinct (x y : Bits n) (i : Fin n) :
    (∃ u v : Token n, u ≠ v ∧ u ≠ ask i ∧ v ≠ ask i ∧
        code x y (ask i) + code x y u + code x y v = 0) ↔ corr x y i := by
  constructor
  · rintro ⟨u,v,_,_,_,h⟩
    exact (encoded x y i).mp ⟨u,v,h⟩
  · rintro ⟨s,hx,hy⟩
    exact ⟨dataX (i+s),dataY s, by simp [dataX,dataY], by simp [ask,dataX],
      by simp [ask,dataY], (split_triple x y i _ _).mpr
        ⟨by norm_num [dataX,dataY,tag,hx,hy], (off_eq i (i+s) s).mpr rfl⟩⟩

def order (n : ℕ) : Token n ≃ Fin (3*n) :=
  Fintype.equivFinOfCardEq (by simp [Token]; omega)

/-- Direct link to the Match3.count used in AdditiveMatching.lean. -/
theorem match3_iff (x y : Bits n) (i : Fin n) :
    0 < Match3.count (code x y ∘ (order n).symm) (order n (ask i)) ↔ corr x y i := by
  rw [Match3.count_pos, ← encoded]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact ⟨fun ⟨j,k,h⟩ => ⟨(order n).symm j,(order n).symm k,h⟩,
    fun ⟨u,v,h⟩ => ⟨order n u, order n v, by simpa⟩⟩
end Shift
