import Embedding
import Mathlib.Data.Nat.Log

/-!
Rank-free communication lower bound for finite one-layer pair-window triadic attention
via `Transcript.bits`.

Explicit model assumptions:
- Single attention layer (not a deep stack).
- Fixed public target position `0` with public token `x 0 = 1`.
- Pair-window restriction: each head sums over sender pairs `(j, l)` with `|j - l| ≤ w`.
- 2-stage bounded integer summands (not arbitrary unbounded reals):
  1. Stage 1 computes integer head denominators `denom L x h = ∑_{|j-l| ≤ w} mass h j l (x j) (x l)`
     with `|mass ...| ≤ 2 ^ pMass`.
  2. Stage 2 computes integer channel sums `output L x h r = ∑_{|j-l| ≤ w} contrib h r (denom L x h) j l (x j) (x l)`
     with `|contrib ...| ≤ 2 ^ pContrib`.
- Rank-free arbitrary local pair functions: `mass` and `contrib` may depend arbitrarily on
  head, channel, denominator, sender positions `(j, l)`, and sender tokens `(x j, x l)`.
- Arbitrary post-decoder `out : (Fin H → ℤ) → (Fin H → Fin m → ℤ) → Prop` (which subsumes
  post-decoders seeing only `output L x`, as well as arbitrary real-valued / rational / MLP readouts
  applied to the integer denominators and output sums).
-/

namespace Triadic.Protocol

open Finset Triadic.Embedding

/-! ### Constructive signed-integer and bit-vector packing -/

/-- Bit width sufficient to pack any integer in `[-C * 2 ^ p, C * 2 ^ p]`. -/
def wordBits (C p : ℕ) : ℕ :=
  p + Nat.clog 2 C + 2

/-- Offset shifting `[-C * 2 ^ p, C * 2 ^ p]` into `[0, 2 ^ wordBits C p)`. -/
def offset (C p : ℕ) : ℕ :=
  2 ^ (p + Nat.clog 2 C + 1)

/-- Pack a signed integer into `wordBits C p` bits. -/
def packInt (C p : ℕ) (x : ℤ) : Fin (2 ^ wordBits C p) :=
  ⟨(x + (offset C p : ℤ)).toNat % 2 ^ wordBits C p,
    Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩

/-- Unpack a `wordBits C p`-bit word back to `ℤ`. -/
def unpackInt (C p : ℕ) (x : Fin (2 ^ wordBits C p)) : ℤ :=
  (x.val : ℤ) - (offset C p : ℤ)

theorem unpackInt_packInt {C p : ℕ} (x : ℤ) (hx : |x| ≤ (C : ℤ) * (2 : ℤ) ^ p) :
    unpackInt C p (packInt C p x) = x := by
  have hC : (C : ℤ) ≤ (2 : ℤ) ^ Nat.clog 2 C := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) C
  have hpow : (C : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ (p + Nat.clog 2 C) := by
    calc
      (C : ℤ) * (2 : ℤ) ^ p ≤ (2 : ℤ) ^ Nat.clog 2 C * (2 : ℤ) ^ p :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (2 : ℤ) ^ (p + Nat.clog 2 C) := by
        rw [mul_comm, pow_add]
  have habs : |x| ≤ (2 : ℤ) ^ (p + Nat.clog 2 C) := hx.trans hpow
  have hle : -(2 : ℤ) ^ (p + Nat.clog 2 C) ≤ x ∧ x ≤ (2 : ℤ) ^ (p + Nat.clog 2 C) :=
    abs_le.mp habs
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (p + Nat.clog 2 C) := by positivity
  have hoff : (offset C p : ℤ) = 2 * (2 : ℤ) ^ (p + Nat.clog 2 C) := by
    unfold offset
    push_cast
    rw [pow_succ, mul_comm]
  have hbound : ((2 ^ wordBits C p : ℕ) : ℤ) = 4 * (2 : ℤ) ^ (p + Nat.clog 2 C) := by
    unfold wordBits
    push_cast
    rw [show p + Nat.clog 2 C + 2 = (p + Nat.clog 2 C) + 2 by omega, pow_add]
    ring
  have hnn : 0 ≤ x + (offset C p : ℤ) := by linarith
  have hlt_int : x + (offset C p : ℤ) < ((2 ^ wordBits C p : ℕ) : ℤ) := by
    linarith
  have hlt : (x + (offset C p : ℤ)).toNat < 2 ^ wordBits C p := by
    exact_mod_cast (by rwa [Int.toNat_of_nonneg hnn] :
      ((x + (offset C p : ℤ)).toNat : ℤ) < ((2 ^ wordBits C p : ℕ) : ℤ))
  unfold unpackInt packInt
  simp only [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  ring

theorem unpackInt_packInt_sum {α : Type*} {C p : ℕ} (s : Finset α) (f : α → ℤ)
    (hcard : s.card ≤ C) (hf : ∀ q ∈ s, |f q| ≤ (2 : ℤ) ^ p) :
    unpackInt C p (packInt C p (∑ q ∈ s, f q)) = ∑ q ∈ s, f q := by
  apply unpackInt_packInt
  have hc : (s.card : ℤ) ≤ (C : ℤ) := by exact_mod_cast hcard
  calc
    |∑ q ∈ s, f q| ≤ ∑ q ∈ s, |f q| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _q ∈ s, (2 : ℤ) ^ p := Finset.sum_le_sum hf
    _ = (s.card : ℤ) * (2 : ℤ) ^ p := by simp [Finset.sum_const]
    _ ≤ (C : ℤ) * (2 : ℤ) ^ p := mul_le_mul_of_nonneg_right hc (by positivity)

/-- Constructively pack `n` `b`-bit words into one `(n * b)`-bit word in base `2 ^ b`. -/
def packVec : ∀ {n b : ℕ}, (Fin n → Fin (2 ^ b)) → Fin (2 ^ (n * b))
  | 0, _, _ => ⟨0, by simp⟩
  | n + 1, b, f =>
    let tail := packVec (fun i : Fin n => f i.succ)
    ⟨(f 0).val + 2 ^ b * tail.val, by
      have h0 : (f 0).val < 2 ^ b := (f 0).isLt
      have ht : tail.val < 2 ^ (n * b) := tail.isLt
      have hpow : 2 ^ ((n + 1) * b) = 2 ^ b * 2 ^ (n * b) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, pow_add]
      rw [hpow]
      have hmul : 2 ^ b * tail.val + 2 ^ b ≤ 2 ^ b * 2 ^ (n * b) := by
        simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (2 ^ b) ht
      omega⟩

/-- Unpack an `(n * b)`-bit word back into `n` `b`-bit words. -/
def unpackVec : ∀ {n b : ℕ}, Fin (2 ^ (n * b)) → (Fin n → Fin (2 ^ b))
  | 0, _, _ => Fin.elim0
  | n + 1, b, x =>
    let head : Fin (2 ^ b) :=
      ⟨x.val % 2 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩
    let tail : Fin (2 ^ (n * b)) :=
      ⟨x.val / 2 ^ b, by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
        calc
          x.val < 2 ^ ((n + 1) * b) := x.isLt
          _ = 2 ^ (n * b) * 2 ^ b := by rw [Nat.add_mul, Nat.one_mul, pow_add]⟩
    Fin.cons head (unpackVec tail)

theorem unpackVec_packVec : ∀ {n b : ℕ} (f : Fin n → Fin (2 ^ b)),
    unpackVec (packVec f) = f
  | 0, _, f => by
    funext i
    exact Fin.elim0 i
  | n + 1, b, f => by
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide : 0 < 2)
    have h0 : (f 0).val < 2 ^ b := (f 0).isLt
    have hmod : ((f 0).val + 2 ^ b * (packVec (fun i : Fin n => f i.succ)).val) % 2 ^ b =
        (f 0).val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : ((f 0).val + 2 ^ b * (packVec (fun i : Fin n => f i.succ)).val) / 2 ^ b =
        (packVec (fun i : Fin n => f i.succ)).val := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, Nat.zero_add]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [packVec, unpackVec, Fin.cons_zero]
      exact Fin.ext hmod
    · intro j
      simp only [packVec, unpackVec, Fin.cons_succ]
      have harg : ∀ x : Fin (2 ^ (n * b)),
          x.val = (packVec (fun i : Fin n => f i.succ)).val → unpackVec x j = f j.succ := by
        intro x hx
        have hEq : x = packVec (fun i : Fin n => f i.succ) := Fin.ext hx
        rw [hEq, unpackVec_packVec]
      exact harg _ hdiv

/-! ### Finite one-layer pair-window triadic attention model -/

/-- Explicit finite one-layer pair-window triadic attention model at public target `0`. -/
structure PairWindowLayer (N w H m : ℕ) where
  /-- Stage-1 local pair mass summand (arbitrary function of head, pair positions, pair tokens). -/
  mass : Fin H → Fin N → Fin N → Token N → Token N → ℤ
  /-- Stage-2 local pair contribution summand (arbitrary function of head, channel,
      head total denominator, pair positions, pair tokens). -/
  contrib : Fin H → Fin m → ℤ → Fin N → Fin N → Token N → Token N → ℤ
  /-- Arbitrary post-decoder seeing all heads' total denominators and output sums. -/
  out : (Fin H → ℤ) → (Fin H → Fin m → ℤ) → Prop

/-- Helper constructor when the post-decoder depends only on the stage-2 head outputs. -/
def PairWindowLayer.ofOutputOnly {N w H m : ℕ}
    (mass : Fin H → Fin N → Fin N → Token N → Token N → ℤ)
    (contrib : Fin H → Fin m → ℤ → Fin N → Fin N → Token N → Token N → ℤ)
    (out : (Fin H → Fin m → ℤ) → Prop) : PairWindowLayer N w H m :=
  ⟨mass, contrib, fun _ y => out y⟩

/-- Stage-1 total denominator for head `h` over all sender pairs `(j, l)` with `|j - l| ≤ w`. -/
def denom {N w H m : ℕ} (L : PairWindowLayer N w H m) (x : Fin N → Token N) (h : Fin H) : ℤ :=
  ∑ q ∈ windowPairs N w, L.mass h q.1 q.2 (x q.1) (x q.2)

/-- Stage-2 contribution sum for head `h`, channel `r`, using head `h`'s total denominator. -/
def output {N w H m : ℕ} (L : PairWindowLayer N w H m) (x : Fin N → Token N)
    (h : Fin H) (r : Fin m) : ℤ :=
  ∑ q ∈ windowPairs N w, L.contrib h r (denom L x h) q.1 q.2 (x q.1) (x q.2)

/-- Boolean decision produced by the post-decoder. -/
def answers {N w H m : ℕ} (L : PairWindowLayer N w H m) (x : Fin N → Token N) : Prop :=
  L.out (denom L x) (output L x)

/-- Explicit boundedness of all stage-1 mass summands and stage-2 contribution summands
on inputs with public target `x 0 = 1`. -/
structure BoundedSummands {N w H m : ℕ} [NeZero N]
    (L : PairWindowLayer N w H m) (pMass pContrib : ℕ) : Prop where
  mass_bound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h : Fin H, ∀ q ∈ windowPairs N w,
    |L.mass h q.1 q.2 (x q.1) (x q.2)| ≤ (2 : ℤ) ^ pMass
  contrib_bound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h : Fin H, ∀ r : Fin m,
    ∀ q ∈ windowPairs N w,
      |L.contrib h r (denom L x h) q.1 q.2 (x q.1) (x q.2)| ≤ (2 : ℤ) ^ pContrib

/-! ### Communication protocol and rank-free lower bounds via `Transcript.bits` -/

/-- Core rank-free communication lower bound via `Transcript.bits`:
any finite one-layer pair-window triadic attention layer with bounded integer summands
whose decision on `x 0 = 1` lies between `StrictMatch` and `ReuseMatch` mod `N ^ 4`
must satisfy the explicit transcript bit inequality. -/
theorem lower_general {N w k H m pMass pContrib : ℕ} [NeZero N]
    (hN : 4 ≤ N) (hfit : 2 * k + w + 1 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L pMass pContrib)
    (hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x)
    (hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0) :
    k ≤ 2 * H * (pMass + Nat.clog 2 (windowPairs N w).card + 2) +
        2 * H * m * (pContrib + Nat.clog 2 (windowPairs N w).card + 2) := by
  let W := (windowPairs N w).card
  let b1 := wordBits W pMass
  let b2 := wordBits W pContrib
  let dl : (Fin k → Bool) → Fin (2 ^ (H * b1)) := fun a =>
    packVec (fun h : Fin H =>
      packInt W pMass (∑ q ∈ alicePairs N w k,
        L.mass h q.1 q.2 (leftTok N k a q.1) (leftTok N k a q.2)))
  let dr : (Fin k → Bool) → Fin (2 ^ (H * b1)) := fun b =>
    packVec (fun h : Fin H =>
      packInt W pMass (∑ q ∈ bobPairs N w k,
        L.mass h q.1 q.2 (rightTok N w k b q.1) (rightTok N w k b q.2)))
  let reconDenom : Fin (2 ^ (H * b1)) → Fin (2 ^ (H * b1)) → Fin H → ℤ := fun l1 r1 h =>
    unpackInt W pMass (unpackVec l1 h) + unpackInt W pMass (unpackVec r1 h)
  let sl : (Fin k → Bool) → Fin (2 ^ (H * b1)) → Fin (2 ^ (H * b1)) →
      Fin (2 ^ (H * (m * b2))) := fun a l1 r1 =>
    packVec (fun h : Fin H =>
      packVec (fun r : Fin m =>
        packInt W pContrib (∑ q ∈ alicePairs N w k,
          L.contrib h r (reconDenom l1 r1 h) q.1 q.2 (leftTok N k a q.1) (leftTok N k a q.2))))
  let sr : (Fin k → Bool) → Fin (2 ^ (H * b1)) → Fin (2 ^ (H * b1)) →
      Fin (2 ^ (H * (m * b2))) := fun b l1 r1 =>
    packVec (fun h : Fin H =>
      packVec (fun r : Fin m =>
        packInt W pContrib (∑ q ∈ bobPairs N w k,
          L.contrib h r (reconDenom l1 r1 h) q.1 q.2 (rightTok N w k b q.1) (rightTok N w k b q.2))))
  let reconOut : Fin (2 ^ (H * (m * b2))) → Fin (2 ^ (H * (m * b2))) →
      Fin H → Fin m → ℤ := fun l2 r2 h r =>
    unpackInt W pContrib (unpackVec (unpackVec l2 h) r) +
    unpackInt W pContrib (unpackVec (unpackVec r2 h) r)
  let ans : Fin (2 ^ (H * b1)) → Fin (2 ^ (H * b1)) →
      Fin (2 ^ (H * (m * b2))) → Fin (2 ^ (H * (m * b2))) → Prop :=
    fun l1 r1 l2 r2 => L.out (reconDenom l1 r1) (reconOut l2 r2)
  have hsim : ∀ a b : Fin k → Bool,
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
        Transcript.intersects a b := by
    intro a b
    let x := encode N w k a b
    have hx0 : x 0 = 1 := encode_target a b
    have hdenom : reconDenom (dl a) (dr b) = denom L x := by
      funext h
      simp only [reconDenom, dl, dr, unpackVec_packVec]
      have hA_eq :
          (∑ q ∈ alicePairs N w k,
            L.mass h q.1 q.2 (leftTok N k a q.1) (leftTok N k a q.2)) =
          (∑ q ∈ alicePairs N w k, L.mass h q.1 q.2 (x q.1) (x q.2)) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have ⟨h1, h2⟩ := alicePairs_encode a b hq
        simp only [x, h1, h2]
      have hB_eq :
          (∑ q ∈ bobPairs N w k,
            L.mass h q.1 q.2 (rightTok N w k b q.1) (rightTok N w k b q.2)) =
          (∑ q ∈ bobPairs N w k, L.mass h q.1 q.2 (x q.1) (x q.2)) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have ⟨h1, h2⟩ := bobPairs_encode a b hq
        simp only [x, h1, h2]
      rw [hA_eq, hB_eq]
      rw [unpackInt_packInt_sum (alicePairs N w k) _ (card_alicePairs_le N w k)
            (fun q hq => hb.mass_bound x hx0 h q (alicePairs_subset N w k hq))]
      rw [unpackInt_packInt_sum (bobPairs N w k) _ (card_bobPairs_le N w k)
            (fun q hq => hb.mass_bound x hx0 h q (bobPairs_subset N w k hq))]
      exact (sum_windowPairs_split (fun q => L.mass h q.1 q.2 (x q.1) (x q.2))).symm
    have hout : reconOut (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) = output L x := by
      funext h r
      simp only [reconOut, sl, sr, unpackVec_packVec, hdenom]
      have hA_eq :
          (∑ q ∈ alicePairs N w k,
            L.contrib h r (denom L x h) q.1 q.2 (leftTok N k a q.1) (leftTok N k a q.2)) =
          (∑ q ∈ alicePairs N w k, L.contrib h r (denom L x h) q.1 q.2 (x q.1) (x q.2)) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have ⟨h1, h2⟩ := alicePairs_encode a b hq
        simp only [x, h1, h2]
      have hB_eq :
          (∑ q ∈ bobPairs N w k,
            L.contrib h r (denom L x h) q.1 q.2 (rightTok N w k b q.1) (rightTok N w k b q.2)) =
          (∑ q ∈ bobPairs N w k, L.contrib h r (denom L x h) q.1 q.2 (x q.1) (x q.2)) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have ⟨h1, h2⟩ := bobPairs_encode a b hq
        simp only [x, h1, h2]
      rw [hA_eq, hB_eq]
      rw [unpackInt_packInt_sum (alicePairs N w k) _ (card_alicePairs_le N w k)
            (fun q hq => hb.contrib_bound x hx0 h r q (alicePairs_subset N w k hq))]
      rw [unpackInt_packInt_sum (bobPairs N w k) _ (card_bobPairs_le N w k)
            (fun q hq => hb.contrib_bound x hx0 h r q (bobPairs_subset N w k hq))]
      exact (sum_windowPairs_split
        (fun q => L.contrib h r (denom L x h) q.1 q.2 (x q.1) (x q.2))).symm
    change L.out (reconDenom (dl a) (dr b)) (reconOut (sl a (dl a) (dr b)) (sr b (dl a) (dr b))) ↔ _
    rw [hdenom, hout]
    exact between_iff_intersects hN hfit (answers L) hstrict hreuse a b
  have hbits := Transcript.bits dl dr sl sr ans hsim
  refine hbits.trans_eq ?_
  dsimp only [b1, b2, wordBits, W]
  ring

/-! ### Explicit-constant specializations -/

theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) a)
    (Nat.le_pow_clog (by decide : 1 < 2) b)

theorem clog_windowPairs_le_mul (N w : ℕ) :
    Nat.clog 2 (windowPairs N w).card ≤ Nat.clog 2 (N * (2 * w + 1)) :=
  Nat.clog_mono_right 2 (card_windowPairs_le_mul N w)

theorem clog_windowPairs_le_two_clog (N w : ℕ) :
    Nat.clog 2 (windowPairs N w).card ≤ 2 * Nat.clog 2 N := by
  have h1 : Nat.clog 2 (windowPairs N w).card ≤ Nat.clog 2 (N * N) :=
    Nat.clog_mono_right 2 (card_windowPairs_le_sq N w)
  have h2 := clog_mul_le N N
  omega

/-- Unified summand bound `pMass = pContrib = p` for `k = halfGap N w = ⌊(N - w - 1) / 2⌋`. -/
theorem lower_halfGap {N w H m p : ℕ} [NeZero N]
    (hN : 4 ≤ N) (hw : w + 1 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L p p)
    (hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x)
    (hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0) :
    halfGap N w ≤ 2 * H * (m + 1) * (p + Nat.clog 2 (windowPairs N w).card + 2) := by
  have h := lower_general hN (two_mul_halfGap_add_le hw) L hb hstrict hreuse
  refine h.trans_eq ?_
  ring

/-- Explicit window-radius bound using `#(windowPairs N w) ≤ N * (2 * w + 1)`. -/
theorem lower_window {N w H m p : ℕ} [NeZero N]
    (hN : 4 ≤ N) (hw : w + 1 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L p p)
    (hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x)
    (hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0) :
    halfGap N w ≤ 2 * H * (m + 1) * (p + Nat.clog 2 (N * (2 * w + 1)) + 2) := by
  have h := lower_halfGap hN hw L hb hstrict hreuse
  have hlog := clog_windowPairs_le_mul N w
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

/-- Explicit `N`-only bound using `#(windowPairs N w) ≤ N ^ 2`, giving `2 * Nat.clog 2 N`. -/
theorem lower_sq {N w H m p : ℕ} [NeZero N]
    (hN : 4 ≤ N) (hw : w + 1 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L p p)
    (hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x)
    (hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0) :
    halfGap N w ≤ 2 * H * (m + 1) * (p + 2 * Nat.clog 2 N + 2) := by
  have h := lower_halfGap hN hw L hb hstrict hreuse
  have hlog := clog_windowPairs_le_two_clog N w
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

/-- Linear-in-`N` explicit-constant bound (holds for all `w : ℕ`, with window-radius log term). -/
theorem lower_linear_window {N w H m p : ℕ} [NeZero N]
    (hN : 4 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L p p)
    (hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x)
    (hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0) :
    N ≤ w + 2 + 4 * H * (m + 1) * (p + Nat.clog 2 (N * (2 * w + 1)) + 2) := by
  by_cases hw : w + 1 ≤ N
  · have h := lower_window hN hw L hb hstrict hreuse
    have hNle := le_add_two_mul_halfGap N w
    have hmul : 2 * halfGap N w ≤ 4 * H * (m + 1) * (p + Nat.clog 2 (N * (2 * w + 1)) + 2) := by
      have := Nat.mul_le_mul_left 2 h
      linarith
    omega
  · omega

/-- Linear-in-`N` explicit-constant bound (holds for all `w : ℕ`, with `2 * Nat.clog 2 N` log term). -/
theorem lower_linear_sq {N w H m p : ℕ} [NeZero N]
    (hN : 4 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L p p)
    (hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x)
    (hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0) :
    N ≤ w + 2 + 4 * H * (m + 1) * (p + 2 * Nat.clog 2 N + 2) := by
  by_cases hw : w + 1 ≤ N
  · have h := lower_sq hN hw L hb hstrict hreuse
    have hNle := le_add_two_mul_halfGap N w
    have hmul : 2 * halfGap N w ≤ 4 * H * (m + 1) * (p + 2 * Nat.clog 2 N + 2) := by
      have := Nat.mul_le_mul_left 2 h
      linarith
    omega
  · omega

/-- Dedicated corollary for exact strict Match3 modulo `N ^ 4`. -/
theorem lower_strict {N w H m p : ℕ} [NeZero N]
    (hN : 4 ≤ N) (hw : w + 1 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L p p)
    (hsolves : ∀ x : Fin N → Token N, x 0 = 1 → (answers L x ↔ StrictMatch N x 0)) :
    halfGap N w ≤ 2 * H * (m + 1) * (p + Nat.clog 2 (N * (2 * w + 1)) + 2) ∧
    N ≤ w + 2 + 4 * H * (m + 1) * (p + 2 * Nat.clog 2 N + 2) := by
  have hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x :=
    fun x hx h => (hsolves x hx).mpr h
  have hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0 :=
    fun x hx h => strict_imp_reuse ((hsolves x hx).mp h)
  exact ⟨lower_window hN hw L hb hstrict hreuse, lower_linear_sq hN L hb hstrict hreuse⟩

/-- Dedicated corollary for exact reuse Match3 modulo `N ^ 4`. -/
theorem lower_reuse {N w H m p : ℕ} [NeZero N]
    (hN : 4 ≤ N) (hw : w + 1 ≤ N)
    (L : PairWindowLayer N w H m)
    (hb : BoundedSummands L p p)
    (hsolves : ∀ x : Fin N → Token N, x 0 = 1 → (answers L x ↔ ReuseMatch N x 0)) :
    halfGap N w ≤ 2 * H * (m + 1) * (p + Nat.clog 2 (N * (2 * w + 1)) + 2) ∧
    N ≤ w + 2 + 4 * H * (m + 1) * (p + 2 * Nat.clog 2 N + 2) := by
  have hstrict : ∀ x : Fin N → Token N, x 0 = 1 → StrictMatch N x 0 → answers L x :=
    fun x hx h => (hsolves x hx).mpr (strict_imp_reuse h)
  have hreuse : ∀ x : Fin N → Token N, x 0 = 1 → answers L x → ReuseMatch N x 0 :=
    fun x hx h => (hsolves x hx).mp h
  exact ⟨lower_window hN hw L hb hstrict hreuse, lower_linear_sq hN L hb hstrict hreuse⟩

end Triadic.Protocol

#print axioms Triadic.Protocol.lower_general
#print axioms Triadic.Protocol.lower_halfGap
#print axioms Triadic.Protocol.lower_window
#print axioms Triadic.Protocol.lower_sq
#print axioms Triadic.Protocol.lower_linear_window
#print axioms Triadic.Protocol.lower_linear_sq
#print axioms Triadic.Protocol.lower_strict
#print axioms Triadic.Protocol.lower_reuse
