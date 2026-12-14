import Mathlib.Analysis.Fourier.ZMod

namespace CubicTags

def encode (C b t c h x s : ℕ) := (3*(x%b + 3*b*s) + C - (t%b+c*b + 3*b*h)) % C

theorem test {C b t c h x y z r s u : ℕ} (hb : 0 < b) (hc : 90*b ≤ C) (h₁ : c < 3) (h₂ : h < 10)
    (hr : r ≤ 3) (hs : s ≤ 3) (hu : u ≤ 3) :
    (encode C b t c h x r + encode C b t c h y s + encode C b t c h z u) % C = 0 ↔
      x%b + y%b + z%b = t%b + c*b ∧ r+s+u = h := by
  have hx := Nat.mod_lt x hb
  have hy := Nat.mod_lt y hb
  have hz := Nat.mod_lt z hb
  have ht := Nat.mod_lt t hb
  have hcb : c * b ≤ 2 * b := Nat.mul_le_mul_right b (by omega)
  have hhb : 3 * b * h ≤ 3 * b * 9 := Nat.mul_le_mul_left (3 * b) (by omega)
  have hrb : 3 * b * r ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hr
  have hsb : 3 * b * s ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hs
  have hub : 3 * b * u ≤ 3 * b * 3 := Nat.mul_le_mul_left (3 * b) hu
  let px := x % b + 3 * b * r
  let py := y % b + 3 * b * s
  let pz := z % b + 3 * b * u
  let q := t % b + c * b + 3 * b * h
  have hq : q < 30 * b := by dsimp only [q]; omega
  have hpx : px < 10 * b := by dsimp only [px]; omega
  have hpy : py < 10 * b := by dsimp only [py]; omega
  have hpz : pz < 10 * b := by dsimp only [pz]; omega
  have hL : 3 * (px + py + pz) < C := by omega
  have hR : 3 * q < C := by omega
  have hmod :
      encode C b t c h x r + encode C b t c h y s + encode C b t c h z u ≡
        (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) [MOD C] := by
    unfold encode
    exact ((Nat.mod_modEq _ C).add (Nat.mod_modEq _ C)).add (Nat.mod_modEq _ C)
  have hsum :
      (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) + 3 * q =
        3 * (px + py + pz) + 3 * C := by omega
  constructor
  · intro h0
    have h0' : encode C b t c h x r + encode C b t c h y s + encode C b t c h z u ≡ 0 [MOD C] := by
      simpa [Nat.ModEq] using h0
    have hS0 : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) ≡ 0 [MOD C] :=
      hmod.symm.trans h0'
    have hadd : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) + 3 * q ≡ 0 + 3 * q [MOD C] :=
      hS0.add_right (3 * q)
    rw [hsum, Nat.zero_add] at hadd
    have hLR : 3 * (px + py + pz) ≡ 3 * q [MOD C] := by
      have h3C : 3 * (px + py + pz) + 3 * C ≡ 3 * (px + py + pz) [MOD C] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact h3C.symm.trans hadd
    have heqLR : 3 * (px + py + pz) = 3 * q := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hR] at hLR
      exact hLR
    have heq : x % b + y % b + z % b + 3 * b * (r + s + u) = t % b + c * b + 3 * b * h := by
      dsimp only [px, py, pz, q] at heqLR
      have hmul : 3 * b * (r + s + u) = 3 * b * r + 3 * b * s + 3 * b * u := by
        rw [Nat.mul_add, Nat.mul_add]
      omega
    have hrsu : r + s + u = h := by
      rcases lt_trichotomy (r + s + u) h with hlt | heq' | hgt
      · have hle : 3 * b * (r + s + u + 1) ≤ 3 * b * h := Nat.mul_le_mul_left (3 * b) hlt
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      · exact heq'
      · have hle : 3 * b * (h + 1) ≤ 3 * b * (r + s + u) := Nat.mul_le_mul_left (3 * b) hgt
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
    refine ⟨?_, hrsu⟩
    rw [hrsu] at heq
    omega
  · rintro ⟨hxyz, hrsu⟩
    have hmul : 3 * b * (r + s + u) = 3 * b * r + 3 * b * s + 3 * b * u := by
      rw [Nat.mul_add, Nat.mul_add]
    have hpeq : px + py + pz = q := by
      dsimp only [px, py, pz, q]
      rw [← hrsu]
      omega
    have hS : (3 * px + C - q) + (3 * py + C - q) + (3 * pz + C - q) = 3 * C := by omega
    rw [Nat.ModEq] at hmod
    rw [hmod, hS, Nat.mul_mod_left]

theorem carry {b : ℕ} (hb : 0 < b) (x y z t : ℕ) :
    (x+y+z)%b = t%b ↔ ∃ c : Fin 3, x%b + y%b + z%b = t%b + c.val*b := by
  have hmod : (x + y + z) % b = (x % b + y % b + z % b) % b :=
    (((Nat.mod_modEq x b).add (Nat.mod_modEq y b)).add (Nat.mod_modEq z b)).symm
  rw [hmod]
  constructor
  · intro heq
    have hx := Nat.mod_lt x hb
    have hy := Nat.mod_lt y hb
    have hz := Nat.mod_lt z hb
    have hlt : (x % b + y % b + z % b) / b < 3 :=
      Nat.div_lt_of_lt_mul (by omega)
    refine ⟨⟨(x % b + y % b + z % b) / b, hlt⟩, ?_⟩
    have hdiv := Nat.div_add_mod (x % b + y % b + z % b) b
    rw [heq, Nat.mul_comm] at hdiv
    dsimp only
    omega
  · rintro ⟨c, hc⟩
    rw [hc, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem unique {b : ℕ} (hb : 0 < b) (x y z t : ℕ) (c d : Fin 3)
    (hc : x%b + y%b + z%b = t%b + c.val*b) (hd : x%b + y%b + z%b = t%b + d.val*b) : c = d := by
  have hmul : c.val * b = d.val * b := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hb hmul)

end CubicTags
