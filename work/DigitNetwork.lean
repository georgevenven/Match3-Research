import DigitJob
import UniqueRank
import PalettePrime

/-!
The two spectral passes need an address permutation. A permutation
of low digits already suffices. On injective inputs the same initial
pass that discovers a palette can also rank the full tokens.
-/
noncomputable section
namespace DigitNetwork
open Balanced ChannelIdentity ChannelNetwork ChannelFilter
open DigitCounts DigitJob FourierLayer Finset

variable {N Q K L p : ℕ}

abbrev Jobs := Fin 3 × Kind
abbrev Results (K L : ℕ) := Jobs → Reply (Ch K) 3 L

def decode [NeZero K] (g : Groups N) (d : Bool) (Q : ℕ) (y : Results K L) : ℕ :=
  DigitCounts.join d (N*Q) (metadata (y (0,.all)) none)
    (fun w => read g (y (w,.all))) (fun w => read g (y (w,.target)))
    (fun w => read g (y (w,.other)))

def solve [NeZero N] [NeZero K] (mode : Mode) (g : Groups N) (d : Bool)
    (L Q : ℕ) (pos : Fin N → Fin N) (T : Fin N → Info K) (i : Fin N) :=
  decode g d Q (fun a => DigitJob.run mode g L Q a.1 a.2 pos T i)

theorem known [NeZero N] [NeZero K] (mode : Mode) (g : Groups N) (d : Bool)
    (hL : 2 ≤ L) (hm : 3*N ≤ 2^L) (hk : (K+1)*(N+1) ≤ 2^L)
    (hq : 0 < Q) (hr : N*Q ≤ 2^L) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q) (D : Fin K → ℕ)
    (hd : Palette.covers D (high N ∘ x) Q) (i : Fin N) :
    solve mode g d L Q pos (fun j => pack (x j) D) i =
      CountOracle.spec (CountOracle.policy d) (N*Q) x i := by
  have h := fun w k => DigitJob.correct mode g hL hm hk
    ((Nat.le_mul_of_pos_left Q (NeZero.pos N)).trans hr)
    w k pos hp x (fun j => (hx j).le.trans hr) D hd i
  have hc := fun w k => (h w k).2
  simp only [solve,decode,(h 0 .all).1,hc,pack,ideal]
  exact DigitCounts.counts hq d x i

def residue [NeZero N] (x : Fin N → ℕ) := fun j => Transformer.address (N:=N) (x j)

theorem residues [NeZero N] (x : Fin N → ℕ) (hi : Function.Injective (fun i => x i % N)) :
    Function.Bijective (residue x) :=
  Finite.injective_iff_bijective.mp (fun _ _ h => hi (congrArg Fin.val h))

/-- The two-layer version only sees the input symbol at each row. -/
theorem two [NeZero N] [NeZero K] (mode : Mode) (g : Groups N) (d : Bool)
    (hL : 2 ≤ L) (hm : 3*N ≤ 2^L) (hk : (K+1)*(N+1) ≤ 2^L)
    (hq : 0 < Q) (hr : N*Q ≤ 2^L) (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q)
    (hi : Function.Injective (fun i => x i % N)) (D : Fin K → ℕ)
    (hd : Palette.covers D (high N ∘ x) Q) (i : Fin N) :
    solve mode g d L Q (residue x) (fun j => pack (x j) D) i =
      CountOracle.spec (CountOracle.policy d) (N*Q) x i :=
  known mode g d hL hm hk hq hr _ (residues x hi) x hx D hd i

def collect (mode : Mode) (L Q K p : ℕ) (x : Fin N → ℕ) (j : Fin N) : Info K :=
  let y := PaletteLayer.run mode L p K x (high N ∘ x) j
  pack (PaletteLayer.token y) (Palette.recoverAt N Q p y)

def unknown [NeZero N] (mode : Mode) (g : Groups N) (d : Bool)
    (L Q K p : ℕ) [NeZero K] (pos : Fin N → Fin N) (x : Fin N → ℕ) :=
  solve mode g d L Q pos (collect mode L Q K p x)

theorem discovered [NeZero N] [NeZero K] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (d : Bool) (hL : 2 ≤ L) (hm : 3*N ≤ 2^L) (hk : (K+1)*(N+1) ≤ 2^L)
    (hq : 0 < Q) (hr : N*Q ≤ 2^L) (hnp : N < p) (hqp : Q ≤ p) (hpL : p ≤ 2^L)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q) (hs : #(univ.image (high N ∘ x)) ≤ K)
    (i : Fin N) :
    unknown mode g d L Q K p pos x i =
      CountOracle.spec (CountOracle.policy d) (N*Q) x i := by
  let h := high N ∘ x
  have hh (j : Fin N) : h j < Q := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr
    rw [mul_comm]
    exact hx j
  have he (j) := Palette.discover mode hL hnp hpL hqp K x h
    (fun j => (hx j).le.trans hr) hh hs j
  have hd : collect mode L Q K p x = fun j => pack (x j) (Palette.listOf K (univ.image h)) := by
    funext j
    exact congrArg₂ pack (he j).1 (he j).2
  rw [unknown,hd]
  exact known mode g d hL hm hk hq hr pos hp x hx _ (Palette.covers_list hq h hh hs) i

/-- No supplied positions or labels. Each full value must occur once.
The low digits may coincide. -/
def three [NeZero N] (mode : Mode) (g : Groups N) (d : Bool)
    (L Q K p : ℕ) [NeZero K] (x : Fin N → ℕ) :=
  unknown mode g d L Q K p (UniqueRank.pos mode L x) x

theorem injective [NeZero N] [NeZero K] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (d : Bool) (hL : 2 ≤ L) (hm : 3*N ≤ 2^L) (hk : (K+1)*(N+1) ≤ 2^L)
    (hq : 0 < Q) (hr : N*Q ≤ 2^L) (hnp : N < p) (hqp : Q ≤ p) (hpL : p ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < N*Q) (hs : #(univ.image (high N ∘ x)) ≤ K)
    (hi : Function.Injective x) (i : Fin N) :
    three mode g d L Q K p x i =
      CountOracle.spec (CountOracle.policy d) (N*Q) x i :=
  discovered mode g d hL hm hk hq hr hnp hqp hpL _
    (UniqueRank.bijective mode hL (hnp.trans_le hpL) x (fun j => (hx j).trans_le hr) hi) x hx hs i

end DigitNetwork
