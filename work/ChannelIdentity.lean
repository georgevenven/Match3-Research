import ChannelMargins

/-!
Exact pair and single-term counts recovered by Fourier readout of
quadratic forms on option-indexed channel waves.
-/
noncomputable section
namespace ChannelIdentity
open Finset ChannelMargins

variable {N M K : ℕ} [NeZero M]

abbrev Ch (K : ℕ) := Option (Fin K)

def wave (b : Fin N → ZMod M) (u : Fin N → Fin K) (r : ZMod M) : Ch K → ℂ
  | none => 1
  | some a => ∑ j, if u j = a then ZMod.stdAddChar (r * b j) else 0

def pair (w : Fin K → Fin K → Bool) : Ch K → Ch K → Bool
  | some a, some c => w a c
  | _, _ => false

def single (w : Fin K → Bool) : Ch K → Ch K → Bool
  | none, some c => w c
  | _, _ => false

private lemma form_pair (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (w : Fin K → Fin K → Bool) (r : ZMod M) :
    form (pair w) (wave b u r) =
      ∑ j, ∑ k, if w (u j) (u k) = true then
        ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0 := by
  unfold form
  rw [Fintype.sum_option]
  have hnone :
      (∑ x : Ch K, if pair w none x = true then
        wave b u r none * wave b u r x else 0) = 0 := by
    simp [pair]
  have hsome : ∀ a : Fin K,
      (∑ x : Ch K, if pair w (some a) x = true then
        wave b u r (some a) * wave b u r x else 0) =
      ∑ c : Fin K, if w a c = true then
        wave b u r (some a) * wave b u r (some c) else 0 := fun a => by
    rw [Fintype.sum_option]
    simp [pair]
  simp_rw [hnone, hsome, zero_add]
  have h2 : ∀ a c : Fin K,
      (if w a c = true then wave b u r (some a) * wave b u r (some c) else 0) =
      ∑ j, ∑ k, if u j = a then
        (if u k = c then
          (if w a c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
        else 0)
      else 0 := fun a c => by
    rw [wave, wave]
    split_ifs with hw
    · rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    · simp
  simp_rw [h2]
  have hswap :
      (∑ a : Fin K, ∑ c : Fin K, ∑ j : Fin N, ∑ k : Fin N,
        if u j = a then
          (if u k = c then
            (if w a c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
          else 0)
        else 0) =
      ∑ j : Fin N, ∑ a : Fin K, ∑ c : Fin K, ∑ k : Fin N,
        if u j = a then
          (if u k = c then
            (if w a c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
          else 0)
        else 0 := by
    trans (∑ a : Fin K, ∑ j : Fin N, ∑ c : Fin K, ∑ k : Fin N,
      if u j = a then
        (if u k = c then
          (if w a c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
        else 0)
      else 0)
    · exact sum_congr rfl fun a _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  refine sum_congr rfl fun j _ => ?_
  calc
    (∑ a : Fin K, ∑ c : Fin K, ∑ k : Fin N,
        if u j = a then
          (if u k = c then
            (if w a c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
          else 0)
        else 0)
      = ∑ a : Fin K, if u j = a then
          (∑ c : Fin K, ∑ k : Fin N,
            if u k = c then
              (if w a c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
            else 0)
        else 0 := by
          refine sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
    _ = ∑ c : Fin K, ∑ k : Fin N,
          if u k = c then
            (if w (u j) c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
          else 0 := by
          simp
    _ = ∑ k : Fin N, ∑ c : Fin K,
          if u k = c then
            (if w (u j) c = true then ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0)
          else 0 := Finset.sum_comm
    _ = ∑ k : Fin N,
          if w (u j) (u k) = true then
            ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k) else 0 := by
          refine sum_congr rfl fun k _ => ?_
          simp

private lemma form_single (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (w : Fin K → Bool) (r : ZMod M) :
    form (single w) (wave b u r) =
      ∑ j, if w (u j) = true then ZMod.stdAddChar (r * b j) else 0 := by
  unfold form
  rw [Fintype.sum_option]
  have hnone :
      (∑ x : Ch K, if single w none x = true then
        wave b u r none * wave b u r x else 0) =
      ∑ c : Fin K, if w c = true then wave b u r (some c) else 0 := by
    rw [Fintype.sum_option]
    simp [single, wave]
  have hsome : ∀ a : Fin K,
      (∑ x : Ch K, if single w (some a) x = true then
        wave b u r (some a) * wave b u r x else 0) = 0 := fun a => by
    simp [single]
  simp_rw [hnone, hsome, sum_const_zero, add_zero]
  have hterm : ∀ c : Fin K,
      (if w c = true then wave b u r (some c) else 0) =
      ∑ j, if u j = c then (if w c = true then ZMod.stdAddChar (r * b j) else 0) else 0 := fun c => by
    simp only [wave]
    split_ifs with hw
    · refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp

theorem pairs (q : ZMod M) (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (w : Fin K → Fin K → Bool) :
    Match3.readout (fun r => form (pair w) (wave b u r)) q =
      ((∑ j, ∑ k, if w (u j) (u k) = true ∧ q + b j + b k = 0 then 1 else (0 : ℕ)) : ℕ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout, div_eq_iff hm]
  simp_rw [form_pair, mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases hw : w (u j) (u k) = true
  · simp only [hw, ↓reduceIte, true_and]
    have hchar : ∀ r : ZMod M,
        ZMod.stdAddChar (q * r) * (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) =
        ZMod.stdAddChar ((q + b j + b k) * r) := fun r => by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hchar, Match3.character_sum]
    split_ifs <;> simp
  · simp [hw]

theorem singles (q : ZMod M) (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (w : Fin K → Bool) :
    Match3.readout (fun r => form (single w) (wave b u r)) q =
      ((∑ j, if w (u j) = true ∧ q + b j = 0 then 1 else (0 : ℕ)) : ℕ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout, div_eq_iff hm]
  simp_rw [form_single, mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases hw : w (u j) = true
  · simp only [hw, ↓reduceIte, true_and]
    have hchar : ∀ r : ZMod M,
        ZMod.stdAddChar (q * r) * ZMod.stdAddChar (r * b j) =
        ZMod.stdAddChar ((q + b j) * r) := fun r => by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hchar, Match3.character_sum]
    split_ifs <;> simp
  · simp [hw]

end ChannelIdentity
