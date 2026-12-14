import MomentIdentity
import WeightedEngine
import SparseMoments

/-!
Simultaneous single-item and pair measurements. Integer evaluation
of each row precedes the reduction into the prime field.
-/
noncomputable section
namespace MomentNetwork
open Finset WeightedEngine Balanced FourierLayer ChannelRead ChannelNetwork BinomialLift

variable {N M T p L S : ℕ}

def weights (p T : ℕ) (pairs : Bool) : Coeff T
  | none => fun _ _ => 0
  | some t => if pairs then MomentIdentity.pair p t else MomentIdentity.single t

theorem weights_le [NeZero p] (pairs : Bool) (a b c : Option (Fin T)) :
    weights p T pairs a b c ≤ p := by
  rcases a with _|t
  · exact Nat.zero_le _
  cases pairs
  · rcases b with _|b <;> rcases c with _|c <;> simp [weights,MomentIdentity.single]
    have h := NeZero.pos p
    split <;> omega
  · rcases b with _|b <;> rcases c with _|c <;> simp [weights,MomentIdentity.pair]
    exact (coefficient_lt p t b c).le

def samples (p : ℕ) (g : Groups N) (M : ℕ) (z : Reply (Option (Fin T)) 1 L)
    (t : Fin T) : ZMod p := (number M g z (some t) : ZMod p)

def ps (q : ZMod M) (b : Fin N → ZMod M) :=
  (univ : Finset (Fin N × Fin N)).filter (fun a => q + b a.1 + b a.2 = 0)

def ss (q : ZMod M) (b : Fin N → ZMod M) :=
  univ.filter (fun j => q + b j = 0)

def pairValue (y : Fin N → ℕ) (a : Fin N × Fin N) := y a.1 + y a.2

theorem signal_eq [NeZero M] (p T : ℕ) (b : Fin N → ZMod M) (y : Fin N → ℕ)
    (r : ZMod M) : signal p T b y r = MomentIdentity.spectrum p T b y r := by
  funext a
  cases a <;> rfl

theorem pairs [NeZero N] [NeZero M] [NeZero p] (mode : Mode) (g : Groups N)
    (s : Size N M (2*S) p L) (q : ℕ → ZMod M)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j ≤ 2^L)
    (b : Fin N → ZMod M) (y : Fin N → ℕ) (i : Fin N) :
    let z := run mode g L p q (weights p (2*S) true) pos x b y i
    metadata z none = x i ∧ samples p g M z =
      SparseMoments.data p S (ps (q (x i)) b) (pairValue y) := by
  have he := WeightedEngine.correct mode g s q (weights p (2*S) true) (weights_le true)
    pos hp x hx b y i
  refine ⟨he.1,?_⟩
  funext t
  have h := MomentIdentity.pairs p t (q (x i)) b y
  simp_rw [← signal_eq] at h
  dsimp only [samples]
  rw [he.2 (some t) _ h]
  simp only [SparseMoments.data, ps, sum_filter, Fintype.sum_prod_type, pairValue,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mod_lift]

theorem singles [NeZero N] [NeZero M] [NeZero p] (mode : Mode) (g : Groups N)
    (s : Size N M (2*S) p L) (q : ℕ → ZMod M)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j ≤ 2^L)
    (b : Fin N → ZMod M) (y : Fin N → ℕ) (i : Fin N) :
    let z := run mode g L p q (weights p (2*S) false) pos x b y i
    metadata z none = x i ∧ samples p g M z =
      SparseMoments.data p S (ss (q (x i)) b) y := by
  have he := WeightedEngine.correct mode g s q (weights p (2*S) false) (weights_le false)
    pos hp x hx b y i
  refine ⟨he.1,?_⟩
  funext t
  have h := MomentIdentity.singles p t (q (x i)) b y
  simp_rw [← signal_eq] at h
  dsimp only [samples]
  rw [he.2 (some t) _ h]
  simp only [SparseMoments.data, ss, sum_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero,word,ZMod.natCast_zmod_val]

end MomentNetwork
