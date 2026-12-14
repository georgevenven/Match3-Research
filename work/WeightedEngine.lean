import WeightedMargins
import ChannelFilter
import BinomialLift

/-! One low transform computes an entire vector of modular power
measurements. The arithmetic before the final reduction is ordinary
integer arithmetic represented on the dyadic grid. -/
noncomputable section
namespace WeightedEngine
open Finset Balanced ChannelIdentity ChannelNetwork ChannelRead
open FourierLayer WeightedMargins BinomialLift

variable {N M T p L : ℕ}

abbrev Row (T : ℕ) := Ch T → ℕ
abbrev Coeff (T : ℕ) := Ch T → Ch T → Ch T → ℕ

def payload (p T y : ℕ) : Ch T → ℂ
  | none => 0
  | some t => word p y t

def signal [NeZero M] (p T : ℕ) (b : Fin N → ZMod M) (y : Fin N → ℕ) (r : ZMod M) :
    Ch T → ℂ := ChannelFilter.unitize
  (fun a => Transforms.exact r b (fun j => payload p T (y j) a))

def combine (L : ℕ) (w : Coeff T) (_ : Row T) (_ : ZMod M) (f : Ch T → ℂ) (a : Ch T) :=
  rounded ((2:ℝ)^L) (w a) (ChannelFilter.unitize f)

def run [NeZero N] (mode : Mode) (g : Groups N) (L p : ℕ) (q : ℕ → ZMod M)
    (w : Coeff T) (pos : Fin N → Fin N) (x : Fin N → ℕ)
    (b : Fin N → ZMod M) (y : Fin N → ℕ) :=
  network mode g L 1 none (fun t => q (t none)) (combine L w)
    pos (fun j _ => x j) b (fun j => payload p T (y j))

theorem payload_le [NeZero p] (y : ℕ) (d : Ch T) :
    ‖payload p T y d‖ ≤ (p:ℝ) := by
  rcases d with _|a
  · rw [payload,norm_zero]; positivity
  · rw [payload,Complex.norm_natCast]
    exact_mod_cast (word_lt p y a).le

theorem signal_le [NeZero M] [NeZero N] [NeZero p] (b : Fin N → ZMod M)
    (y : Fin N → ℕ) (r : ZMod M) (d : Ch T) :
    ‖signal p T b y r d‖ ≤ (N:ℝ)*p := by
  rcases d with _|a
  · rw [signal,ChannelFilter.unitize,norm_one]
    exact_mod_cast Nat.mul_pos (NeZero.pos N) (NeZero.pos p)
  · rw [signal,ChannelFilter.unitize,Transforms.exact]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin N, (p:ℝ) := by
        apply sum_le_sum
        intro j _
        rw [norm_mul,Match3.character_norm,one_mul]
        exact payload_le _ _
      _ = _ := by simp

theorem accuracy [NeZero M] [NeZero p] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hp : p ≤ 2^L) (hnp : N*p ≤ 2^L)
    (b : Fin N → ZMod M) (y : Fin N → ℕ) (r : ZMod M) (d : Ch T) :
    ‖ChannelFilter.unitize (fun a => bank mode g L r b (fun j => payload p T (y j) a)) d -
      signal p T b y r d‖ ≤ 1/((2:ℝ)^L)^8 := by
  rcases d with _|a
  · simp only [signal,ChannelFilter.unitize,sub_self,norm_zero]
    positivity
  · have hr := HeadError.four_le_two_pow hL
    have hp' : (p:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hp
    have he := accurate mode g hL hn hm r b (fun j => payload p T (y j) (some a))
      p (by nlinarith) (fun j => payload_le _ _)
    refine he.trans ?_
    rw [show (N:ℝ) * (1/((2:ℝ)^L)^10*p) = (N:ℝ)*p*(1/((2:ℝ)^L)^10) by ring]
    exact Margins.first hr (by exact_mod_cast hnp)

structure Size (N M T p L : ℕ) : Prop where
  large : 2 ≤ L
  rows : N ≤ 2^L
  freq : M ≤ N
  prime_le : p ≤ 2^L
  pair_le : N*p ≤ 2^L
  channels : (T+1)*p*(N*p+1) ≤ 2^L

theorem correct_id [NeZero N] [NeZero M] [NeZero p] (mode : Mode) (g : Groups N)
    (s : Size N M T p L) (q : ℕ → ZMod M) (w : Coeff T)
    (hw : ∀ a b c, w a b c ≤ p)
    (x : Fin N → ℕ) (hx : ∀ j, x j ≤ 2^L)
    (b : Fin N → ZMod M) (y : Fin N → ℕ) (i : Fin N) :
    let z := run mode g L p q w id x b y i
    metadata z none = x i ∧ ∀ a (n : ℕ), Match3.readout
      (fun r => form (w a) (signal p T b y r)) (q (x i)) = (n:ℂ) → number M g z a = n := by
  have hm := s.freq.trans s.rows
  have hr := HeadError.four_le_two_pow s.large
  have hp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have hp' : (p:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast s.prime_le
  have hn' : (1:ℝ) ≤ (N:ℝ)*p := by exact_mod_cast Nat.mul_pos (NeZero.pos N) (NeZero.pos p)
  have hk : (Fintype.card (Ch T):ℝ)*p*((N:ℝ)*p+1) ≤ (2:ℝ)^L := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact_mod_cast s.channels
  have he := transfer mode g s.large s.rows hm (show M ≤ 1*N by simpa using s.freq)
    (NeZero.pos M) none (fun t => q (t none)) (combine L w) (fun j _ => x j)
    b (fun j => payload p T (y j)) (fun j _ => hx j)
    (fun j a => (payload_le _ _).trans (by nlinarith)) (combine L w (fun _ => 0))
    (fun _ => rfl) (fun r a => form (w a) (signal p T b y r)) (1/((2:ℝ)^L)^4)
    (fun r a => bound hr hn' hp hk (w a) (fun u v => by exact_mod_cast hw a u v)
      _ (signal p T b y r) (signal_le b y r)
      (accuracy mode g s.large s.rows hm s.prime_le s.pair_le b y r)) i
  refine ⟨(he none).1, ?_⟩
  intro a n h
  apply recover
  rw [← h]
  exact (he a).2.trans_lt (ChannelMargins.half hr)

theorem signal_perm [NeZero M] (p T : ℕ) (b : Fin N → ZMod M) (y : Fin N → ℕ)
    (e : Fin N ≃ Fin N) (r : ZMod M) :
    signal p T (b ∘ e) (y ∘ e) r = signal p T b y r := by
  unfold signal
  apply congrArg ChannelFilter.unitize
  funext a
  exact Equiv.sum_comp e (fun j => ZMod.stdAddChar (r * b j) * payload p T (y j) a)

theorem correct [NeZero N] [NeZero M] [NeZero p] (mode : Mode) (g : Groups N)
    (s : Size N M T p L) (q : ℕ → ZMod M) (w : Coeff T)
    (hw : ∀ a b c, w a b c ≤ p) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j ≤ 2^L)
    (b : Fin N → ZMod M) (y : Fin N → ℕ) (i : Fin N) :
    let z := run mode g L p q w pos x b y i
    metadata z none = x i ∧ ∀ a (n : ℕ), Match3.readout
      (fun r => form (w a) (signal p T b y r)) (q (x i)) = (n:ℂ) → number M g z a = n := by
  let e := Equiv.ofBijective pos hp
  have he := correct_id mode g s q w hw (x ∘ e.symm) (fun j => hx _)
    (b ∘ e.symm) (y ∘ e.symm) (e i)
  have heq : run mode g L p q w id (x ∘ e.symm) (b ∘ e.symm) (y ∘ e.symm) (e i) =
      run mode g L p q w pos x b y i := by
    have h := reindex mode g L 1 none (fun t => q (t none)) (combine L w) pos
      (fun j _ => x j) b (fun j => payload p T (y j)) e.symm (e i)
    rw [show pos ∘ e.symm = id from funext fun j => e.apply_symm_apply j,e.symm_apply_apply] at h
    exact h
  dsimp only at he ⊢
  simp only [heq,signal_perm,Function.comp_apply,e.symm_apply_apply] at he
  exact he

end WeightedEngine
