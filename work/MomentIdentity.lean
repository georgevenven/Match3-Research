import BinomialLift
import WeightedMargins

/-!
Exact pair and single-term moment identities recovered by Fourier readout
of weighted quadratic forms on option-indexed power-sum spectra.
-/
noncomputable section
namespace MomentIdentity
open Finset BinomialLift WeightedMargins

variable {N M T : ℕ} [NeZero M]

def spectrum (p T : ℕ) (b : Fin N → ZMod M) (y : Fin N → ℕ) (r : ZMod M) : Option (Fin T) → ℂ
  | none => 1
  | some a => ∑ j, ZMod.stdAddChar (r * b j) * (word p (y j) a : ℂ)

def pair (p : ℕ) (t : Fin T) : Option (Fin T) → Option (Fin T) → ℕ
  | some a, some c => coefficient p t a c
  | _, _ => 0

def single (t : Fin T) : Option (Fin T) → Option (Fin T) → ℕ
  | none, some c => if c = t then 1 else 0
  | _, _ => 0

private lemma readout_pairs (q : ZMod M) (b : Fin N → ZMod M) (w : Fin N → Fin N → ℕ) :
    Match3.readout (fun r =>
      ∑ j, ∑ k, (w j k : ℂ) * (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k))) q =
    ((∑ j, ∑ k, if q + b j + b k = 0 then w j k else 0) : ℕ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout, div_eq_iff hm]
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hterm : ∀ r : ZMod M,
      ZMod.stdAddChar (q * r) *
        ((w j k : ℂ) * (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k))) =
      (w j k : ℂ) * ZMod.stdAddChar ((q + b j + b k) * r) := fun r => by
    have hchar :
        ZMod.stdAddChar (q * r) * (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) =
        ZMod.stdAddChar ((q + b j + b k) * r) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hchar]
    ring
  simp_rw [hterm, ← mul_sum, Match3.character_sum]
  split_ifs <;> simp

private lemma readout_singles (q : ZMod M) (b : Fin N → ZMod M) (w : Fin N → ℕ) :
    Match3.readout (fun r => ∑ j, (w j : ℂ) * ZMod.stdAddChar (r * b j)) q =
    ((∑ j, if q + b j = 0 then w j else 0) : ℕ) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Match3.readout, div_eq_iff hm]
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hterm : ∀ r : ZMod M,
      ZMod.stdAddChar (q * r) * ((w j : ℂ) * ZMod.stdAddChar (r * b j)) =
      (w j : ℂ) * ZMod.stdAddChar ((q + b j) * r) := fun r => by
    have hchar :
        ZMod.stdAddChar (q * r) * ZMod.stdAddChar (r * b j) =
        ZMod.stdAddChar ((q + b j) * r) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hchar]
    ring
  simp_rw [hterm, ← mul_sum, Match3.character_sum]
  split_ifs <;> simp

private lemma form_pair (p : ℕ) (t : Fin T) (b : Fin N → ZMod M) (y : Fin N → ℕ) (r : ZMod M) :
    form (pair p t) (spectrum p T b y r) =
    ∑ j, ∑ k, (BinomialLift.lift p t (y j) (y k) : ℂ) *
      (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) := by
  unfold form
  rw [Fintype.sum_option]
  have hnone :
      (∑ x : Option (Fin T),
        (pair p t none x : ℂ) * (spectrum p T b y r none * spectrum p T b y r x)) = 0 := by
    simp [pair]
  have hsome : ∀ a : Fin T,
      (∑ x : Option (Fin T),
        (pair p t (some a) x : ℂ) * (spectrum p T b y r (some a) * spectrum p T b y r x)) =
      ∑ c : Fin T, (coefficient p t a c : ℂ) *
        (spectrum p T b y r (some a) * spectrum p T b y r (some c)) := fun a => by
    rw [Fintype.sum_option]
    simp [pair]
  simp_rw [hnone, hsome, zero_add]
  have hexpand : ∀ a c : Fin T,
      (coefficient p t a c : ℂ) * (spectrum p T b y r (some a) * spectrum p T b y r (some c)) =
      ∑ j, ∑ k,
        ((coefficient p t a c : ℂ) * ((word p (y j) a : ℂ) * (word p (y k) c : ℂ))) *
          (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) := fun a c => by
    rw [spectrum, spectrum, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hexpand]
  calc
    (∑ a : Fin T, ∑ c : Fin T, ∑ j : Fin N, ∑ k : Fin N,
        ((coefficient p t a c : ℂ) * ((word p (y j) a : ℂ) * (word p (y k) c : ℂ))) *
          (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)))
      = ∑ a : Fin T, ∑ j : Fin N, ∑ c : Fin T, ∑ k : Fin N,
          ((coefficient p t a c : ℂ) * ((word p (y j) a : ℂ) * (word p (y k) c : ℂ))) *
            (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j : Fin N, ∑ a : Fin T, ∑ c : Fin T, ∑ k : Fin N,
          ((coefficient p t a c : ℂ) * ((word p (y j) a : ℂ) * (word p (y k) c : ℂ))) *
            (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) :=
        Finset.sum_comm
    _ = ∑ j : Fin N, ∑ a : Fin T, ∑ k : Fin N, ∑ c : Fin T,
          ((coefficient p t a c : ℂ) * ((word p (y j) a : ℂ) * (word p (y k) c : ℂ))) *
            (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j : Fin N, ∑ k : Fin N, ∑ a : Fin T, ∑ c : Fin T,
          ((coefficient p t a c : ℂ) * ((word p (y j) a : ℂ) * (word p (y k) c : ℂ))) *
            (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) :=
        sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j : Fin N, ∑ k : Fin N, (BinomialLift.lift p t (y j) (y k) : ℂ) *
          (ZMod.stdAddChar (r * b j) * ZMod.stdAddChar (r * b k)) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        simp only [BinomialLift.lift, Nat.cast_sum, Nat.cast_mul, sum_mul]

private lemma form_single (p : ℕ) (t : Fin T) (b : Fin N → ZMod M) (y : Fin N → ℕ) (r : ZMod M) :
    form (single t) (spectrum p T b y r) =
    ∑ j, (word p (y j) t : ℂ) * ZMod.stdAddChar (r * b j) := by
  unfold form
  rw [Fintype.sum_option]
  have hnone :
      (∑ x : Option (Fin T),
        (single t none x : ℂ) * (spectrum p T b y r none * spectrum p T b y r x)) =
      spectrum p T b y r (some t) := by
    rw [Fintype.sum_option]
    simp [single, spectrum]
  have hsome : ∀ a : Fin T,
      (∑ x : Option (Fin T),
        (single t (some a) x : ℂ) * (spectrum p T b y r (some a) * spectrum p T b y r x)) = 0 :=
    fun a => by simp [single]
  simp_rw [hnone, hsome, sum_const_zero, add_zero, spectrum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem pairs (p : ℕ) (t : Fin T) (q : ZMod M) (b : Fin N → ZMod M) (y : Fin N → ℕ) :
    Match3.readout (fun r => form (pair p t) (spectrum p T b y r)) q =
    ((∑ j, ∑ k, if q + b j + b k = 0 then BinomialLift.lift p t (y j) (y k) else 0) : ℕ) := by
  simp_rw [form_pair]
  exact readout_pairs q b (fun j k => BinomialLift.lift p t (y j) (y k))

theorem singles (p : ℕ) (t : Fin T) (q : ZMod M) (b : Fin N → ZMod M) (y : Fin N → ℕ) :
    Match3.readout (fun r => form (single t) (spectrum p T b y r)) q =
    ((∑ j, if q + b j = 0 then word p (y j) t else 0) : ℕ) := by
  simp_rw [form_single]
  exact readout_singles q b (fun j => word p (y j) t)

end MomentIdentity
