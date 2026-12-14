import Mathlib.Analysis.Fourier.ZMod

/-!
An affine sequence `x i = start N + (N + 1) * i` modulo `N ^ 3` whose low
residues and quotients by `N` are both injective, whose pair sums in any
fixed residue class mod `N` have support size at most `2`, and whose
zero-sum triples modulo `N ^ 3` are precisely those with `i + j + k = N`.
-/
namespace AffineExample
open Finset

variable {N : ℕ}

def start (N : ℕ) : ℕ := (N ^ 3 - (N + 1) * N) / 3

def x (i : Fin N) : ℕ := start N + (N + 1) * i.val

private theorem two_mul_step_lt_cube (hn : 3 ≤ N) : 2 * ((N + 1) * N) < N ^ 3 := by
  have hsq : 3 * N ≤ N * N := Nat.mul_le_mul_right N hn
  have hcube : 3 * (N * N) ≤ N ^ 3 := by
    calc
      3 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) hn
      _ = N ^ 3 := by ring
  have hexp : (N + 1) * N = N * N + N := by ring
  omega

private theorem three_mul_start (hn : 3 ≤ N) (h3 : 3 ∣ N) :
    3 * start N + (N + 1) * N = N ^ 3 := by
  have hle : (N + 1) * N ≤ N ^ 3 := by
    have := two_mul_step_lt_cube hn
    omega
  have hdvd : 3 ∣ N ^ 3 - (N + 1) * N :=
    Nat.dvd_sub (dvd_pow h3 (by decide)) (dvd_mul_of_dvd_right h3 _)
  have hmul : 3 * start N = N ^ 3 - (N + 1) * N := Nat.mul_div_cancel' hdvd
  omega

private theorem x_mod (i : Fin N) : x i % N = (start N + i.val) % N := by
  unfold x
  have h : start N + (N + 1) * i.val = start N + i.val + N * i.val := by ring
  rw [h, Nat.add_mul_mod_self_left]

theorem bounds (hn : 3 ≤ N) (h3 : 3 ∣ N) (i : Fin N) :
    x i < N ^ 3 ∧ x i % N = (start N + i.val) % N := by
  refine ⟨?_, x_mod i⟩
  have hst := three_mul_start hn h3
  have hi : (N + 1) * i.val < (N + 1) * N := Nat.mul_lt_mul_of_pos_left i.isLt (by omega)
  unfold x
  omega

theorem injective (hn : 3 ≤ N) :
    Function.Injective (fun i : Fin N => x i % N) ∧
    Function.Injective (fun i : Fin N => x i / N) := by
  constructor
  · intro i j hij
    dsimp only at hij
    rw [x_mod, x_mod] at hij
    have hmod : i.val ≡ j.val [MOD N] := Nat.ModEq.add_left_cancel' (start N) hij
    exact Fin.ext (by rw [← Nat.mod_eq_of_lt i.isLt, ← Nat.mod_eq_of_lt j.isLt]; exact hmod)
  · intro i j hij
    dsimp only at hij
    have hlt : ∀ a b : Fin N, a.val < b.val → x a / N < x b / N := by
      intro a b hab
      have hstep : x a + N ≤ x b := by
        unfold x
        have : (N + 1) * (a.val + 1) ≤ (N + 1) * b.val := Nat.mul_le_mul_left _ hab
        linarith
      have h1 : x a / N + 1 = (x a + N) / N := (Nat.add_div_right (x a) (by omega)).symm
      have h2 : (x a + N) / N ≤ x b / N := Nat.div_le_div_right hstep
      omega
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij (ne_of_lt (hlt i j h))
    · exact Fin.ext h
    · exact absurd hij (ne_of_gt (hlt j i h))

theorem support (hn : 3 ≤ N) (a : ℕ) :
    #(((univ : Finset (Fin N × Fin N)).filter (fun b => (a + (x b.1 + x b.2)) % N = 0)).image
      (fun b => x b.1 + x b.2)) ≤ 2 := by
  let m := a + 2 * start N
  let r := (N - m % N) % N
  let T : Finset ℕ := {2 * start N + (N + 1) * r, 2 * start N + (N + 1) * (r + N)}
  have hN : 0 < N := by omega
  have hr_lt : r < N := Nat.mod_lt _ hN
  have hr_mod : (m + r) % N = 0 := by
    have hm : m % N < N := Nat.mod_lt _ hN
    dsimp only [r]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le hm.le, Nat.mod_self]
  have hsub :
      (((univ : Finset (Fin N × Fin N)).filter (fun b => (a + (x b.1 + x b.2)) % N = 0)).image
        (fun b => x b.1 + x b.2)) ⊆ T := by
    intro y hy
    rcases mem_image.mp hy with ⟨b, hb, rfl⟩
    have hfilt : (a + (x b.1 + x b.2)) % N = 0 := (mem_filter.mp hb).2
    let s := b.1.val + b.2.val
    have hpair : x b.1 + x b.2 = 2 * start N + (N + 1) * s := by
      unfold x
      dsimp only [s]
      ring
    have hms : (m + s) % N = 0 := by
      have heq : a + (x b.1 + x b.2) = m + s + N * s := by
        rw [hpair]
        dsimp only [m]
        ring
      rwa [heq, Nat.add_mul_mod_self_left] at hfilt
    have hmod : s ≡ r [MOD N] :=
      Nat.ModEq.add_left_cancel' m (by change (m + s) % N = (m + r) % N; rw [hms, hr_mod])
    have hs_mod : s % N = r := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hmod
    have hs_lt : s < N * 2 := by
      have h1 := b.1.isLt
      have h2 := b.2.isLt
      omega
    have hq_lt : s / N < 2 := Nat.div_lt_of_lt_mul hs_lt
    have hdiv : N * (s / N) + s % N = s := Nat.div_add_mod s N
    have hs_cases : s = r ∨ s = r + N := by
      rw [hs_mod] at hdiv
      rcases hq : s / N with _ | _ | k
      · left; simp [hq] at hdiv; exact hdiv.symm
      · right; simp [hq] at hdiv; omega
      · rw [hq] at hq_lt; omega
    rw [hpair]
    rcases hs_cases with hs | hs
    · simp [T, hs]
    · simp [T, hs]
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))

theorem hit_iff (hn : 3 ≤ N) (h3 : 3 ∣ N) (i j k : Fin N) :
    (x i + x j + x k) % (N ^ 3) = 0 ↔ i.val + j.val + k.val = N := by
  have hst := three_mul_start hn h3
  have hcube := two_mul_step_lt_cube hn
  have hsum : x i + x j + x k = 3 * start N + (N + 1) * (i.val + j.val + k.val) := by
    unfold x
    ring
  constructor
  · intro hmod
    have hpos : 0 < x i + x j + x k := by omega
    have hhi : x i + x j + x k < 2 * N ^ 3 := by
      have hijk : i.val + j.val + k.val < 3 * N := by
        have := i.isLt; have := j.isLt; have := k.isLt; omega
      have hmul : (N + 1) * (i.val + j.val + k.val) < (N + 1) * (3 * N) :=
        Nat.mul_lt_mul_of_pos_left hijk (by omega)
      have hmul3 : (N + 1) * (3 * N) = 3 * ((N + 1) * N) := by ring
      omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq1 : q = 1 := by
      have hN3 : 0 < N ^ 3 := by positivity
      have hq0 : 0 < q := by nlinarith
      have hq2 : q < 2 := by nlinarith
      omega
    have heq : x i + x j + x k = N ^ 3 := by rw [hq, hq1, mul_one]
    have hmul_eq : (N + 1) * (i.val + j.val + k.val) = (N + 1) * N := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
  · intro hijk
    rw [hsum, hijk, hst, Nat.mod_self]

end AffineExample
