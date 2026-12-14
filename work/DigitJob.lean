import ChannelFilter
import DigitCounts
import Palette

/-!
A carry and a choice of diagonal determine one of nine parallel jobs.
Every job computes all target colors using the same query-key scores.
-/
noncomputable section
namespace DigitJob
open Balanced ChannelIdentity ChannelNetwork ChannelFilter ChannelMargins ChannelRead
open DigitCounts FourierLayer

inductive Kind where
  | all
  | target
  | other
  deriving DecidableEq, Fintype

variable {N Q K L : ℕ}

def pack (x : ℕ) (D : Fin K → ℕ) : Info K
  | none => x
  | some a => D a

def dict (t : Info K) (a : Fin K) := t (some a)

def color [NeZero K] (N : ℕ) (t : Info K) := Palette.pick (dict t) (high N (t none))

def key (N : ℕ) (k : Kind) (x : ℕ) : ZMod (3*N) :=
  match k with
  | .other => low N x + low N x
  | _ => low N x

def query (N : ℕ) (w : Fin 3) (k : Kind) (t : Info K) : ZMod (3*N) :=
  match k with
  | .target => low N (t none) + low N (t none) - offset N w
  | _ => low N (t none) - offset N w

def test (Q : ℕ) (w : Fin 3) (k : Kind) (D : Fin K → ℕ) : Mask K
  | none => fun _ _ => false
  | some a =>
    match k with
    | .all => pair (fun b c => fits Q (D a) (D b) (D c) w)
    | .target => single (fun b => fits Q (D a) (D a) (D b) w)
    | .other => single (fun b => fits Q (D a) (D b) (D b) w)

def ideal (Q : ℕ) (w : Fin 3) (x : Fin N → ℕ) (i : Fin N) : Kind → ℕ
  | .all => allAt Q x i w
  | .target => repeatTarget Q x i w
  | .other => repeatOther Q x i w

theorem identity [NeZero N] (w : Fin 3) (k : Kind) (D : Fin K → ℕ)
    (x : Fin N → ℕ) (u : Fin N → Fin K) (hu : ∀ j, D (u j) = high N (x j)) (i : Fin N) :
    Match3.readout (fun r => form (test Q w k D (some (u i)))
      (wave (key N k ∘ x) u r)) (query N w k (pack (x i) D)) =
    (ideal Q w x i k : ℂ) := by
  have e (a b c d : ZMod (3*N)) : a-d+b+c = a+b+c-d := by ring
  have f (a b c d : ZMod (3*N)) : a+b-d+c = a+b+c-d := by ring
  have h (a b d : ZMod (3*N)) : a-d+(b+b) = a+b+b-d := by ring
  cases k with
  | all =>
    simp only [test, pairs, query, pack, hu, Function.comp_apply, key, ideal, allAt, summand,e]
  | target =>
    simp only [test, singles, query, pack, hu, Function.comp_apply, key, ideal, repeatTarget, summand,f]
  | other =>
    simp only [test, singles, query, pack, hu, Function.comp_apply, key, ideal, repeatOther, summand,h]

def run [NeZero N] [NeZero K] (mode : Mode) (g : Groups N) (L Q : ℕ)
    (w : Fin 3) (k : Kind) (pos : Fin N → Fin N) (T : Fin N → Info K) :=
  ChannelFilter.run mode g L 3 (query N w k) (fun t => test Q w k (dict t)) pos T
    (fun j => key N k (T j none)) (fun j => color N (T j))

def read [NeZero K] (g : Groups N) (z : Reply (Ch K) 3 L) : ℕ :=
  number (3*N) g z (some (color N (metadata z)))

theorem correct [NeZero N] [NeZero K] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hm : 3*N ≤ 2^L) (hk : (K+1)*(N+1) ≤ 2^L) (hq : Q ≤ 2^L)
    (w : Fin 3) (k : Kind) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ i, x i ≤ 2^L) (D : Fin K → ℕ)
    (hd : Palette.covers D (high N ∘ x) Q) (i : Fin N) :
    let z := run mode g L Q w k pos (fun j => pack (x j) D) i
    metadata z = pack (x i) D ∧ read g z = ideal Q w x i k := by
  let T := fun j => pack (x j) D
  let u := fun j => color N (T j)
  have hu (j : Fin N) : D (u j) = high N (x j) := Palette.hit hd j
  have ht (j : Fin N) (a : Ch K) : T j a ≤ 2^L := by
    rcases a with _|a
    · exact hx j
    · exact (hd.1 a).le.trans hq
  have hn := NeZero.pos N
  have he := ChannelFilter.correct mode g hL (by omega) hm (le_refl (3*N)) (by omega)
    hk (query N w k) (fun t => test Q w k (dict t)) pos hp T (key N k ∘ x) u ht
    (test Q w k D) (fun _ => rfl) i
  refine ⟨he.1,?_⟩
  dsimp only [read]
  rw [show metadata (run mode g L Q w k pos T i) = T i from he.1]
  exact he.2 _ _ (identity w k D x u hu i)

end DigitJob
