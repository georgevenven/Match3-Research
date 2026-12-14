import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring

namespace BlockShape

def groups (D : ℕ) := Nat.sqrt D

def width (D : ℕ) := (D - 1) / groups D + 1

theorem bounds {D : ℕ} (h : 0 < D) :
    1 ≤ groups D ∧ groups D * groups D ≤ D ∧ 1 ≤ width D ∧ groups D ≤ width D ∧
      width D ≤ groups D + 2 ∧ (groups D - 1) * width D < D ∧ D ≤ groups D * width D := by
  have hg1 : 1 ≤ groups D := Nat.sqrt_pos.mpr h
  have hg_sq : groups D * groups D ≤ D := Nat.sqrt_le D
  have hg_lt : D < (groups D + 1) * (groups D + 1) := Nat.lt_succ_sqrt D
  have hw1 : 1 ≤ width D := Nat.succ_le_succ (Nat.zero_le _)
  have hq_ge : groups D - 1 ≤ (D - 1) / groups D := by
    rw [Nat.le_div_iff_mul_le hg1]
    have hmul : (groups D - 1) * groups D + groups D = groups D * groups D := by
      have : groups D - 1 + 1 = groups D := Nat.sub_add_cancel hg1
      calc
        (groups D - 1) * groups D + groups D = (groups D - 1 + 1) * groups D := by
          rw [Nat.add_mul, Nat.one_mul]
        _ = groups D * groups D := by rw [this]
    omega
  have hgw : groups D ≤ width D := by
    unfold width
    omega
  have hq_le : (D - 1) / groups D ≤ groups D + 1 := by
    have hlt : D - 1 < groups D * (groups D + 2) := by
      have hsq : (groups D + 1) * (groups D + 1) = groups D * (groups D + 2) + 1 := by ring
      omega
    have hdiv : (D - 1) / groups D < groups D + 2 := Nat.div_lt_of_lt_mul hlt
    omega
  have hwg2 : width D ≤ groups D + 2 := by
    unfold width
    omega
  have hprev : (groups D - 1) * width D < D := by
    unfold width
    have h1 : (groups D - 1) * ((D - 1) / groups D + 1) ≤
        groups D * ((D - 1) / groups D) := by
      have hsplit : groups D * ((D - 1) / groups D) =
          (groups D - 1) * ((D - 1) / groups D) + (D - 1) / groups D := by
        have : groups D - 1 + 1 = groups D := Nat.sub_add_cancel hg1
        calc
          groups D * ((D - 1) / groups D) =
              (groups D - 1 + 1) * ((D - 1) / groups D) := by rw [this]
          _ = (groups D - 1) * ((D - 1) / groups D) + (D - 1) / groups D := by
              rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add, Nat.mul_one, hsplit]
      exact Nat.add_le_add_left hq_ge _
    have h2 : groups D * ((D - 1) / groups D) ≤ D - 1 := Nat.mul_div_le (D - 1) (groups D)
    omega
  have hcov : D ≤ groups D * width D := by
    unfold width
    have hlt : D - 1 < groups D * ((D - 1) / groups D + 1) := by
      have hdm := Nat.div_add_mod (D - 1) (groups D)
      have hmod := Nat.mod_lt (D - 1) hg1
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega
  exact ⟨hg1, hg_sq, hw1, hgw, hwg2, hprev, hcov⟩

def top (D g : ℕ) := min D ((g + 1) * width D) - 1

theorem last {D g : ℕ} (h : 0 < D) (hg : g < groups D) :
    top D g < D ∧ top D g / width D = g := by
  have hb := bounds h
  have hw1 : 1 ≤ width D := hb.2.2.1
  have hprev : (groups D - 1) * width D < D := hb.2.2.2.2.2.1
  have htop_lt_D : top D g < D := by
    unfold top
    have hmin : min D ((g + 1) * width D) ≤ D := min_le_left _ _
    omega
  have hge : g * width D ≤ top D g := by
    unfold top
    have hlt_D : g * width D < D := by
      have hle : g * width D ≤ (groups D - 1) * width D :=
        Nat.mul_le_mul_right (width D) (by omega)
      omega
    have hlt_next : g * width D < (g + 1) * width D := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hlt_min : g * width D < min D ((g + 1) * width D) := lt_min hlt_D hlt_next
    omega
  have hlt : top D g < (g + 1) * width D := by
    unfold top
    have hmin : min D ((g + 1) * width D) ≤ (g + 1) * width D := min_le_right _ _
    have hpos : 0 < (g + 1) * width D := Nat.mul_pos (Nat.succ_pos g) hw1
    omega
  have hdiv_ge : g ≤ top D g / width D := (Nat.le_div_iff_mul_le hw1).mpr hge
  have hdiv_lt : top D g / width D < g + 1 := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact hlt
  exact ⟨htop_lt_D, by omega⟩

theorem covers {D r : ℕ} (h : 0 < D) (hr : r < D) :
    r / width D < groups D ∧ r ≤ top D (r / width D) ∧ (∀ g, g < r / width D → top D g < r) := by
  have hb := bounds h
  have hw1 : 1 ≤ width D := hb.2.2.1
  have hcov : D ≤ groups D * width D := hb.2.2.2.2.2.2
  have hq_lt : r / width D < groups D := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le hr hcov
  have hr_le : r ≤ top D (r / width D) := by
    unfold top
    have hlt_next : r < (r / width D + 1) * width D := by
      have hdm := Nat.div_add_mod r (width D)
      have hmod := Nat.mod_lt r hw1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / width D)]
      omega
    have hlt_min : r < min D ((r / width D + 1) * width D) := lt_min hr hlt_next
    omega
  have hprev_lt : ∀ g, g < r / width D → top D g < r := by
    intro g hg
    unfold top
    have hle1 : (g + 1) * width D ≤ (r / width D) * width D :=
      Nat.mul_le_mul_right (width D) (by omega)
    have hle2 : (r / width D) * width D ≤ r := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le r (width D)
    have hmin : min D ((g + 1) * width D) ≤ (g + 1) * width D := min_le_right _ _
    have hpos : 0 < r := by
      have : 0 < (g + 1) * width D := Nat.mul_pos (Nat.succ_pos g) hw1
      omega
    omega
  exact ⟨hq_lt, hr_le, hprev_lt⟩

end BlockShape
