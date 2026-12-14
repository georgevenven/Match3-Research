import ChannelNetwork
import MeanOps

/-! Error transfer for a vector of row-local spectral rules. -/
noncomputable section
namespace ChannelRead
open ChannelNetwork Balanced MatrixHeads FourierLayer Transformer Grid

variable {N M C L : ℕ} {A : Type} [Fintype A] [DecidableEq A]

theorem finish [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (a0 : A) (q : Meta A → ZMod M) (T : Fin N → Meta A)
    (ht : ∀ j a, T j a ≤ 2^L) (B : ZMod M → A → ℂ)
    (hb : ∀ r a, ‖B r a‖ ≤ 4*((2:ℝ)^L)^2) (i : Fin N) (a : A) :
    let z := pass mode g L a0 (ports C q T B) i
    metadata z a = T i a ∧
    ‖last M g (z a) - Match3.readout (fun r => B r a) (q (T i))‖ ≤ 1/((2:ℝ)^L)^5 := by
  let x := fun d j => ports C q T B j d
  have valid : Reachable.Valid L (x a) := by
    refine ⟨fun _ => rfl,fun j => ht j a,fun j c => ?_⟩
    simp only [x,ports]
    split
    · exact hb _ a
    · rw [norm_zero]; positivity
  have eq : pass mode g L a0 (ports C q T B) i a = attend mode g L (x a) i :=
    ChannelLayer.realize mode g L a0 x (fun _ _ => ⟨rfl,rfl,rfl⟩) i a
  dsimp only [metadata]
  rw [eq]
  refine ⟨(FourierLayer.copy mode g hL hn _ valid i).2, ?_⟩
  let φ := fun (r : ZMod M) (_ : ℂ) => B r a
  let t := fun j => q (T j)
  have he := Spectral.synthesis mode g hL hn hm hc hc' φ t t (fun _ => 0)
    (fun _ => by rw [norm_zero]; positivity) (fun r => hb r a) i
  rw [Spectral.apply_eq mode g hL hn hm _ φ t t (fun _ => 0)
    (fun _ => by rw [norm_zero]; positivity)] at he
  simp only [last,decode mode g L (x a) valid.pos]
  exact he

theorem transfer [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (a0 : A) (q : Meta A → ZMod M) (φ : Rule A M)
    (T : Fin N → Meta A) (b : Fin N → ZMod M) (v : Fin N → A → ℂ)
    (ht : ∀ j a, T j a ≤ 2^L) (hv : ∀ j a, ‖v j a‖ ≤ 4*((2:ℝ)^L)^2)
    (ψ : ZMod M → (A → ℂ) → A → ℂ) (hφ : ∀ j, φ (T j) = ψ)
    (F : ZMod M → A → ℂ) (δ : ℝ)
    (he : ∀ r a, ‖mapped mode g L ψ b v r a‖ ≤ 4*((2:ℝ)^L)^2 ∧
      ‖mapped mode g L ψ b v r a - F r a‖ ≤ δ) (i : Fin N) (a : A) :
    let z := network mode g L C a0 q φ id T b v i
    metadata z a = T i a ∧
    ‖last M g (z a) - Match3.readout (fun r => F r a) (q (T i))‖ ≤ 1/((2:ℝ)^L)^5 + δ := by
  have h := finish mode g hL hn hm hc hc' a0 q T ht (mapped mode g L ψ b v)
    (fun r d => (he r d).1) i a
  simp only [network,id_eq,middle mode g hL hn C a0 q φ T b v ht hv ψ hφ]
  exact ⟨h.1,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h.2 (Match3.readout_stable _ δ (fun r => (he r a).2)))⟩

def number (M : ℕ) (g : Groups N) (z : Reply A C L) (a : A) :=
  MeanOps.nearest (last M g (z a)).re

theorem recover {z : ℂ} {x : ℕ} (he : ‖z - (x:ℂ)‖ < 1/2) :
    MeanOps.nearest z.re = x := by
  apply MeanOps.recover
  simpa only [Complex.sub_re, Complex.natCast_re] using (Complex.abs_re_le_norm
    (z - (x:ℂ))).trans_lt he

end ChannelRead
