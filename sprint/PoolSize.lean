import BuildMasks

/-!
A bound uniform in the number of rounds. Small d uses singleton
masks directly. Constants are deliberately loose.
-/
noncomputable section
namespace PoolSize
open Finset BuildMasks PoolStep ListCover PoolMasks
variable {d k a L : ℕ}

def bits (d : ℕ) := max 1 (Nat.clog 2 d)

def root (d k : ℕ) :=
  Nat.find (show ∃ u : ℕ, d ≤ u^(k+1) from ⟨d, Nat.le_self_pow (by omega) d⟩)

theorem root_le (h : d ≤ a^(k+1)) : root d k ≤ a := by
  unfold root
  exact Nat.find_min' _ h

theorem enough (d k : ℕ) : d ≤ (root d k)^(k+1) := by
  unfold root
  exact Nat.find_spec (show ∃ u : ℕ, d ≤ u^(k+1) from ⟨d, Nat.le_self_pow (by omega) d⟩)

theorem positive (hd : 0 < d) (k : ℕ) : 0 < root d k := by
  by_contra! hh
  have bad := enough d k
  rw [Nat.eq_zero_of_le_zero hh,zero_pow (by omega)] at bad
  omega

theorem small_cube (hd : 0 < d) (hk : 2 ≤ k) : (root d k)^3 ≤ 8*d := by
  let b := root d k
  by_cases h : 1 < b
  · have he : (b-1)^(k+1) < d := by
      by_contra! hle
      have hbad : b ≤ b-1 := root_le hle
      omega
    have e : (b-1)^3 ≤ d :=
      (Nat.pow_le_pow_right (by omega : 0 < b-1) (by omega : 3 ≤ k+1)).trans he.le
    calc
      _ ≤ (2*(b-1))^3 := Nat.pow_le_pow_left (show b ≤ 2*(b-1) by omega) _
      _ = 8*(b-1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ e
  · exact (Nat.pow_le_pow_left (show b ≤ 1 by omega) 3).trans (by simp;omega)

private theorem exponential (n : ℕ) (hn : 256 ≤ n) :
    2^127*n^12 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have le : (n+1)^12 ≤ 2*n^12 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 256^12 by decide)
      calc
        _ = (256*(n+1))^12 := (mul_pow ..).symm
        _ ≤ (257*n)^12 := Nat.pow_le_pow_left (by omega) _
        _ = 257^12*n^12 := mul_pow ..
        _ ≤ (256^12*2)*n^12 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by rw [mul_assoc]
    calc
      _ ≤ 2^127*(2*n^12) := Nat.mul_le_mul_left _ le
      _ = (2^127*n^12)*2 := by ring
      _ ≤ _ := by rw [pow_succ 2 n];exact Nat.mul_le_mul_right _ ih

theorem fallback (hd : 0 < d) (hk : 2 ≤ k)
    (h : d ≤ (count (root d k) (bits d))^2) : d ≤ 2^256 := by
  let a := root d k
  let L := bits d
  have ha : 0 < a := positive hd _
  have eq : count a L = 2^20*L^2*a := by unfold count;ring
  have hb : d ≤ (2^20*L^2*a)^2 := by rw [←eq];exact h
  have a1 : a ≤ 2^43*L^4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
    calc
      _ = a^3 := by ring
      _ ≤ 8*d := small_cube hd hk
      _ ≤ 8*(2^20*L^2*a)^2 := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  have low : d ≤ 2^126*L^12 := by
    calc
      _ ≤ (2^20*L^2*(2^43*L^4))^2 :=
        hb.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ a1) _)
      _ = _ := by ring
  by_contra! he
  have hlt : 256 < Nat.clog 2 d := by
    by_contra! hx
    exact he.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hx)
  have hl : L = Nat.clog 2 d := max_eq_right (by omega)
  have hprev : 2^(L-1)<d := by
    rw [hl]
    exact Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have pow : 2^L< 2*d := by
    conv => lhs; rw [show L=L-1+1 by omega,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hprev (by decide)
  have bad := (exponential L (by omega)).trans_lt pow
  omega

def masks (d k : ℕ) :=
  if count (root d k) (bits d) ^ 2 < d then count (root d k) (bits d) else d

theorem exists_good (hd : 0 < d) (k : ℕ) :
    ∃ F P : Family d (masks d k), Good F P (root d k) (1024*bits d) := by
  by_cases h : count (root d k) (bits d)^2 < d
  · rw [masks,if_pos h]
    have hi : d ≤ 2^(bits d) := (Nat.clog_le_iff_le_pow (by decide)).mp (le_max_right _ _)
    exact tables hi ((show 0<1 by decide).trans_le (le_max_left _ _)) (positive hd _) h
  · rw [masks,if_neg h]
    refine ⟨fun v => {v}, fun _ => ∅,PoolMasks.trivial _ _ _,fun _ => singleton_nonempty _,?_⟩
    intro T h
    obtain ⟨v,hv⟩ := h.1
    have he : part (fun z : Fin d => {z}) T v = {v} := by
      ext z
      simp only [part,mem_filter,mem_singleton]
      grind
    exact (h.2 v (by rw [he,card_singleton])).elim

theorem budget {N : ℕ} (hd : 0 < d) (hn : d ≤ N) (hk : 2 ≤ k) :
    masks d k ≤ 2^256 + count (root N k) (bits N) := by
  unfold masks
  split
  · refine le_trans ?_ (Nat.le_add_left _ _)
    have h1 : root d k ≤ root N k := root_le (hn.trans (enough N k))
    have h2 : bits d ≤ bits N := max_le_max (le_refl _) (Nat.clog_mono_right _ hn)
    unfold count
    gcongr
  · exact (fallback hd hk (by omega)).trans (Nat.le_add_right _ _)

end PoolSize
