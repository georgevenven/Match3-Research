import MomentDecode
import ReplicateDiagonal

/-!
All witnesses of a fixed target are recovered from the sparse integer
sum distribution in one low residue. The two diagonal distributions
have no larger supports. No colors or high-digit list are needed.
-/
noncomputable section
namespace MomentMatch
open FourierLayer Balanced MomentDecode MomentNetwork WeightedEngine
open ChannelNetwork CountOracle Finset

variable {N M p S L : ℕ}
abbrev Output (S L : ℕ) := Reply (Option (Fin (2*S))) 1 L

def addr (N a : ℕ) := (a : ZMod N)
def twice (a : ℕ) := a + a
def value (M p : ℕ) (g : Groups N) (f : ℕ → ℕ) (z : Output S L) :=
  MomentDecode.read M p S (f (metadata z none)) (samples p g N z)

def bothPass [NeZero N] (mode : Mode) (g : Groups N) (L p S : ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) :=
  run mode g L p (addr N) (weights p (2*S) true) pos x (addr N ∘ x) x

def singlePass [NeZero N] (mode : Mode) (g : Groups N) (L p S : ℕ) (f h : ℕ → ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) :=
  run mode g L p (addr N ∘ f) (weights p (2*S) false) pos x (addr N ∘ h ∘ x) (h ∘ x)

def solve [NeZero N] (mode : Mode) (g : Groups N) (d : Bool) (M L p S : ℕ)
    (pos : Fin N → Fin N) (x : Fin N → ℕ) (i : Fin N) :=
  let y := bothPass mode g L p S pos x i
  let a := metadata y none
  let n := value M p g id y
  if d then
    let u := value M p g twice (singlePass mode g L p S twice id pos x i)
    let v := value M p g id (singlePass mode g L p S id twice pos x i)
    n + 2*(if (a+a+a)%M = 0 then 1 else 0) - (u*2+v)
  else n

structure Config (N M p S L : ℕ) : Prop where
  size : Size N N (2*S) p L
  divides : N ∣ M
  sums : 2*M ≤ p
  amount : N^2 < p

theorem reuse [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (cfg : Config N M p S L) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (hs : small S x) (i : Fin N) :
    let z := bothPass mode g L p S pos x i
    metadata z none = x i ∧ value M p g id z = spec (policy false) M x i := by
  have h := MomentNetwork.pairs mode g cfg.size (addr N) pos hp x
    (fun j => by have := cfg.sums; have := cfg.size.prime_le; have := hx j; omega)
    (addr N ∘ x) x i
  refine ⟨h.1,?_⟩
  change value M p g id (run mode g L p (addr N) (weights p (2*S) true) pos x
    (addr N ∘ x) x i) = _
  rw [value,h.1,h.2,id_eq,show ps (addr N (x i)) (addr N ∘ x) =
    bucket N (x i) (pairValue x) univ from pairs_eq x i]
  have hc : #(univ : Finset (Fin N × Fin N)) < p := by
    simpa [Fintype.card_prod,pow_two] using cfg.amount
  rw [unfilter cfg.divides cfg.sums _ _ _ hc (fun j _ => by
    unfold pairValue; have := hx j.1; have := hx j.2; omega) (hs i)]
  rw [Fintype.sum_prod_type]
  simp [pairValue,spec,qty,policy,CountOracle.add,add_assoc]

theorem linear [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (cfg : Config N M p S L) (f h : ℕ → ℕ) (pos : Fin N → Fin N)
    (hp : Function.Bijective pos) (x : Fin N → ℕ) (hx : ∀ j, x j < M)
    (hy : ∀ j, h (x j) < 2*M) (i : Fin N)
    (hs : #((bucket N (f (x i)) (h ∘ x) univ).image (h ∘ x)) ≤ S) :
    value M p g f (singlePass mode g L p S f h pos x i) =
      ∑ j, if (f (x i) + h (x j)) % M = 0 then 1 else (0:ℕ) := by
  have he := MomentNetwork.singles mode g cfg.size (addr N ∘ f) pos hp x
    (fun j => by have := cfg.sums; have := cfg.size.prime_le; have := hx j; omega)
    (addr N ∘ h ∘ x) (h ∘ x) i
  have hc : #(univ : Finset (Fin N)) < p := by
    rw [card_univ,Fintype.card_fin]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt cfg.amount
  rw [value,singlePass,he.1,he.2]
  exact unfilter cfg.divides cfg.sums (f (x i)) univ (h ∘ x) hc (fun j _ => hy j) hs

theorem correct [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N) (d : Bool)
    (cfg : Config N M p S L) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (hs : small S x) :
    solve mode g d M L p S pos x = spec (policy d) M x := by
  funext i
  have he := reuse mode g cfg pos hp x hx hs i
  cases d with
  | false => exact he.2
  | true =>
    have hu := linear mode g cfg twice id pos hp x hx
      (fun j => by simp only [id_eq]; have := hx j; omega) i (target x i hs)
    have hv := linear mode g cfg id twice pos hp x hx
      (fun j => by unfold twice; have := hx j; omega) i (other x i hs)
    have hg : value M p g twice (singlePass mode g L p S twice id pos x i)*2 +
        value M p g id (singlePass mode g L p S id twice pos x i) =
        ReplicateDiagonal.diag M x i := by
      rw [hu,hv]
      simp only [ReplicateDiagonal.diag,id_eq,twice,add_assoc]
    simp only [solve,↓reduceIte,he.1,he.2,hg]
    change (spec (policy false) M x i + 2 * ReplicateDiagonal.selfHit M x i) - _ = _
    rw [← ReplicateDiagonal.split,Nat.add_sub_cancel]

end MomentMatch
