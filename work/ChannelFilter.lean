import ChannelRead
import ChannelIdentity

/-!
K input indicators, an extra constant 1, and any K+1 Boolean quadratic
forms. The same construction includes linear forms in the indicators.
-/
noncomputable section
namespace ChannelFilter
open Finset Balanced FourierLayer ChannelIdentity ChannelNetwork ChannelMargins ChannelRead

variable {N M K C L : ℕ}

abbrev Mask (K : ℕ) := Ch K → Ch K → Ch K → Bool
abbrev Info (K : ℕ) := ChannelNetwork.Meta (Ch K)

def point (a : Fin K) : Ch K → ℂ
  | none => 0
  | some d => if a = d then 1 else 0

def unitize (f : Ch K → ℂ) : Ch K → ℂ
  | none => 1
  | some a => f (some a)

def combine (L : ℕ) (w : Mask K) (_ : ZMod M) (f : Ch K → ℂ) (a : Ch K) :=
  rounded ((2:ℝ)^L) (w a) (unitize f)

def run [NeZero N] (mode : Mode) (g : Groups N) (L C : ℕ)
    (q : Info K → ZMod M) (W : Info K → Mask K) (pos : Fin N → Fin N)
    (T : Fin N → Info K) (b : Fin N → ZMod M) (u : Fin N → Fin K) :=
  network mode g L C none q (fun t => combine L (W t)) pos T b (fun j => point (u j))

theorem point_le (u : Fin K) (d : Ch K) : ‖point u d‖ ≤ 1 := by
  cases d with
  | none => simp [point]
  | some a =>
    simp only [point]
    split <;> simp

theorem size [NeZero M] [NeZero N] (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (r : ZMod M) (d : Ch K) : ‖wave b u r d‖ ≤ N := by
  cases d with
  | none =>
    rw [wave,norm_one]
    exact_mod_cast NeZero.pos N
  | some a =>
    rw [wave]
    refine (norm_sum_le _ _).trans ?_
    have bound (j : Fin N) :
        ‖(if u j = a then ZMod.stdAddChar (r * b j) else 0)‖ ≤ 1 := by
      split
      · exact (Match3.character_norm _).le
      · simp
    exact (sum_le_sum (fun j _ => bound j)).trans (by simp)

theorem coordinate [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (r : ZMod M) (d : Ch K) :
    ‖unitize (fun a => bank mode g L r b (fun j => point (u j) a)) d -
      wave b u r d‖ ≤ 1/((2:ℝ)^L)^8 := by
  cases d with
  | none =>
    rw [unitize,wave,sub_self,norm_zero]
    positivity
  | some a =>
    have he := FourierLayer.unit mode g hL hn hm r b (fun j => point (u j) (some a))
      (fun j => point_le _ _)
    simpa only [Transforms.exact,point,wave,unitize,mul_ite,mul_one,mul_zero] using he

theorem correct_id [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (hk : (K+1)*(N+1) ≤ 2^L)
    (q : Info K → ZMod M) (W : Info K → Mask K) (T : Fin N → Info K)
    (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (ht : ∀ i a, T i a ≤ 2^L) (w : Mask K) (hw : ∀ i, W (T i) = w)
    (i : Fin N) :
    let z := run mode g L C q W id T b u i
    metadata z = T i ∧ ∀ a (x : ℕ), Match3.readout
      (fun r => form (w a) (wave b u r)) (q (T i)) = (x:ℂ) → number M g z a = x := by
  have hr := HeadError.four_le_two_pow hL
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hk' : (Fintype.card (Ch K):ℝ)*(N+1) ≤ (2:ℝ)^L := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact_mod_cast hk
  have he := transfer mode g hL hn hm hc hc' none q (fun t => combine L (W t)) T b
    (fun j => point (u j)) ht
    (fun j a => (point_le _ _).trans (by nlinarith)) (combine L w)
    (fun i => by simp only [hw]) (fun r a => form (w a) (wave b u r)) (1/((2:ℝ)^L)^4)
    (fun r a => bound hr hn' hk' (w a) _ (wave b u r) (size b u r)
      (coordinate mode g hL hn hm b u r)) i
  refine ⟨funext fun a => (he a).1, ?_⟩
  intro a x hx
  apply recover
  rw [← hx]
  exact (he a).2.trans_lt (half hr)

theorem wave_perm [NeZero M] (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (e : Fin N ≃ Fin N) (r : ZMod M) :
    wave (b ∘ e) (u ∘ e) r = wave b u r := by
  funext d
  cases d with
  | none => rfl
  | some a =>
    exact Equiv.sum_comp e (fun j => if u j = a then ZMod.stdAddChar (r*b j) else 0)

theorem correct [NeZero N] [NeZero M] (mode : Mode) (g : Groups N)
    (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (hk : (K+1)*(N+1) ≤ 2^L)
    (q : Info K → ZMod M) (W : Info K → Mask K) (pos : Fin N → Fin N)
    (hp : Function.Bijective pos) (T : Fin N → Info K)
    (b : Fin N → ZMod M) (u : Fin N → Fin K)
    (ht : ∀ i a, T i a ≤ 2^L) (w : Mask K) (hw : ∀ i, W (T i) = w)
    (i : Fin N) :
    let z := run mode g L C q W pos T b u i
    metadata z = T i ∧ ∀ a (x : ℕ), Match3.readout
      (fun r => form (w a) (wave b u r)) (q (T i)) = (x:ℂ) → number M g z a = x := by
  let e := Equiv.ofBijective pos hp
  have he := correct_id mode g hL hn hm hc hc' hk q W (T ∘ e.symm) (b ∘ e.symm) (u ∘ e.symm)
    (fun j => ht _) w (fun j => hw _) (e i)
  have heq : run mode g L C q W id (T ∘ e.symm) (b ∘ e.symm) (u ∘ e.symm) (e i) =
      run mode g L C q W pos T b u i := by
    have h := reindex mode g L C none q (fun t => combine L (W t)) pos T b
      (fun j => point (u j)) e.symm (e i)
    rw [show pos ∘ e.symm = id from funext fun j => e.apply_symm_apply j,e.symm_apply_apply] at h
    exact h
  dsimp only at he ⊢
  simp only [heq,wave_perm,Function.comp_apply,e.symm_apply_apply] at he
  exact he

end ChannelFilter
