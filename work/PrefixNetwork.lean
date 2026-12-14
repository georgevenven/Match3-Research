import PowerBatch
import PrefixCheck
import RowMatch

/-! Per-row certification of the exact selected-support threshold.
Queries and sources stay fixed as the payload drops low bits. -/
noncomputable section
namespace PrefixNetwork
open FourierLayer Balanced MomentMatch MomentDecode MomentNetwork PrefixCheck
open ChannelNetwork ChannelIdentity Finset CountOracle
open DigitJob (Kind)
open scoped Classical

variable {N M S H L p : ℕ}

abbrev Lane (S H : ℕ) := Fin (H+1) × Ch (2 * cap S)
abbrev Responses (S H L : ℕ) := Kind → ChannelNetwork.Reply (Lane S H) 1 L

def addressAt (k : Kind) (x : ℕ) := addr N (MomentStack.source k x)
def question (k : Kind) (x : ℕ) := addr N (MomentStack.target k x)
def dropBits (k : Kind) (h : Fin (H+1)) (x : ℕ) :=
  MomentStack.source k x / 2^h.val

def parallel [NeZero N] (mode : Mode) (g : Groups N) (L p S H : ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) (i : Fin N) : Responses S H L :=
  fun k => PowerBatch.run mode g L p (0 : Fin (H+1))
    (question (N:=N) k) (weights p (2*cap S) (decide (k = .all))) pos x
    (addressAt (N:=N) k ∘ x) (fun h => dropBits k h ∘ x) i

def raw (g : Groups N) (p : ℕ) (z : Responses S H L) : PrefixCheck.Reply p S H :=
  fun h => samples p g N (fun a => z .all (h,a))

def finish (g : Groups N) (d : Bool) (M p : ℕ) (z : Responses S H L) :=
  if accept p S H (raw g p z) then
    some (MomentStack.decode g d M p (S:=cap S) (fun k a => z k (0,a)))
  else none

theorem measured [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (cfg : Config N M p (cap S) L) (H : ℕ)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    raw g p (parallel mode g L p S H pos x i) =
      measure p S H (bucket N (x i) (pairValue x) univ)
        (fun a => x a.1) (fun a => x a.2) := by
  have ht (j : Fin N) : x j ≤ 2^L := by
    have := cfg.sums; have := cfg.size.prime_le; have := hx j; omega
  funext h
  let y := fun a : Fin (H+1) => dropBits .all a ∘ x
  have he := PowerBatch.slice mode g cfg.size (0 : Fin (H+1)) (addr N)
    (weights p (2*cap S) true) pos hp x ht (addr N ∘ x) y i h
  have hm := (MomentNetwork.pairs mode g cfg.size (addr N) pos hp x ht
    (addr N ∘ x) (y h) i).2
  rw [show ps (addr N (x i)) (addr N ∘ x) =
    bucket N (x i) (pairValue x) univ from pairs_eq x i] at hm
  exact (congrArg (samples p g N) (funext he)).trans hm

theorem detects [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (cfg : Config N M p (cap S) L) (hM : M ≤ 2^H)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    accept p S H (raw g p (parallel mode g L p S H pos x i)) ↔
      #(support x i) ≤ S := by
  rw [measured mode g cfg H pos hp x hx i]
  let D := bucket N (x i) (pairValue x) univ
  have hd : #D < p := (card_le_univ _).trans_lt (by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using cfg.amount)
  have he := PrefixCheck.exact (S:=S) D (fun a => x a.1) (fun a => x a.2) hd
    (fun a _ => by dsimp; have := hx a.1; have := hx a.2; have := cfg.sums; omega)
    (fun a _ => (hx a.1).trans_le hM) (fun a _ => (hx a.2).trans_le hM)
  have hf : PrefixSums.atBit (fun a : Fin N × Fin N => x a.1) (fun a => x a.2) 0 =
      pairValue x := by funext a; simp [PrefixSums.atBit,pairValue]
  rw [PrefixSums.support,hf] at he
  exact he

def branch [NeZero N] (mode : Mode) (g : Groups N) (L p S : ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) (i : Fin N) (k : Kind) :=
  WeightedEngine.run mode g L p (question (N:=N) k)
    (weights p (2*cap S) (decide (k = .all))) pos x
    (addressAt (N:=N) k ∘ x) (MomentStack.source k ∘ x) i

theorem zero [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (cfg : Config N M p (cap S) L) (H : ℕ)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    (fun k a => parallel mode g L p S H pos x i k (0,a)) =
      branch mode g L p S pos x i := by
  have ht (j : Fin N) : x j ≤ 2^L := by
    have := cfg.sums; have := cfg.size.prime_le; have := hx j; omega
  funext k a
  have he := PowerBatch.slice mode g cfg.size (0 : Fin (H+1)) (question k)
    (weights p (2*cap S) (decide (k = .all))) pos hp x ht
    (addressAt (N:=N) k ∘ x) (fun h => dropBits k h ∘ x) i 0 a
  have h0 : dropBits k (0 : Fin (H+1)) ∘ x = MomentStack.source k ∘ x := by
    funext j
    simp [dropBits]
  rw [h0] at he
  exact he

theorem correct [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (d : Bool) (cfg : Config N M p (cap S) L) (hM : M ≤ 2^H)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    finish g d M p (parallel mode g L p S H pos x i) =
      if #(support x i) ≤ S then some (spec (policy d) M x i) else none := by
  unfold finish
  rw [if_congr (detects mode g cfg hM pos hp x hx i) rfl rfl,zero mode g cfg H pos hp x hx i]
  split
  · next hs =>
      have hhs : #(support x i) ≤ cap S := hs.trans (by unfold cap; omega)
      exact congrArg some (RowMatch.correct mode g d cfg pos hp x hx i hhs)
  · rfl

end PrefixNetwork
