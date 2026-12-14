import FourierLayer

/-!
One transform, a local frequency-dependent function φ, and a second
transform. Query addresses a, source addresses b and values v are
independent. Each start row sees only its own i,a_i,b_i,v_i. The local
map in the middle reads only its own first-layer output.
-/
noncomputable section
namespace Spectral
open Finset MatrixHeads WireCount Balanced Grid FourierLayer Packed
variable {N M C L : ℕ}

def start (C : ℕ) (i : Fin N) (a b : ZMod M) (v : ℂ) : Port N M C where
  pos := i
  tok := a.val
  query := fun c => (indexOf i c : ZMod M)
  source := fun _ => b
  val := fun _ => v

def localMap [NeZero N] (g : Groups N) (φ : ZMod M → ℂ → ℂ)
    (z : Out C L → ℝ) : Port N M C where
  pos := Transformer.address ⌊z (none,0)⌋₊
  tok := ⌊z (none,1)⌋₊
  query := fun _ => (⌊z (none,1)⌋₊ : ZMod M)
  source := fun c => ((⌊z (none,0)⌋₊ + c.val*N : ℕ) : ZMod M)
  val := fun c =>
    let r := ⌊z (none,0)⌋₊ + c.val*N
    if r < M then φ r (Transformer.decodeBank g z c) else 0

def middle [NeZero N] (mode : Mode) (g : Groups N) (L C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (i : Fin N) : Port N M C :=
  localMap g φ (attend mode g L (fun j => start C j (a j) (b j) (v j)) i)

def apply [NeZero N] (mode : Mode) (g : Groups N) (L C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  Transformer.last M g (attend mode g L (middle mode g L C φ a b v) i)

def mapped (mode : Mode) (g : Groups N) (L : ℕ) (φ : ZMod M → ℂ → ℂ)
    (b : Fin N → ZMod M) (v : Fin N → ℂ) (r : ZMod M) : ℂ :=
  φ r (bank mode g L r b v)

def slot (mode : Mode) (g : Groups N) (L : ℕ) (a : ZMod M)
    (B : ZMod M → ℂ) (c : Fin C) : ℂ :=
  bank mode g L a (fun j => (indexOf j c : ZMod M))
    (fun j => if indexOf j c < M then B (indexOf j c : ZMod M) else 0)

def ports (C : ℕ) (a : Fin N → ZMod M) (B : ZMod M → ℂ) (i : Fin N) : Port N M C where
  pos := i
  tok := (a i).val
  query := fun _ => a i
  source := fun c => (indexOf i c : ZMod M)
  val := fun c => if indexOf i c < M then B (indexOf i c : ZMod M) else 0

theorem start_valid [NeZero M] (hm : M ≤ 2^L) (C : ℕ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2) :
    Reachable.Valid L (fun j => start C j (a j) (b j) (v j)) :=
  ⟨fun _ => rfl, fun j => (ZMod.val_lt (a j)).le.trans hm, fun j _ => hv j⟩

theorem ports_valid [NeZero M] (hm : M ≤ 2^L) (C : ℕ)
    (a : Fin N → ZMod M) (B : ZMod M → ℂ) (hb : ∀ r, ‖B r‖ ≤ 4*((2:ℝ)^L)^2) :
    Reachable.Valid L (ports C a B) := by
  refine ⟨fun _ => rfl, fun j => (ZMod.val_lt (a j)).le.trans hm, ?_⟩
  intro j c
  simp only [ports]
  split
  · exact hb _
  · rw [norm_zero]; positivity

theorem middle_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2) :
    middle mode g L C φ a b v = ports C a (mapped mode g L φ b v) := by
  have hs := start_valid hm C a b v hv
  have hp (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).1
  have ht (i : Fin N) := (FourierLayer.copy mode g hL hn _ hs i).2
  funext i
  simp only [middle, localMap, hp, ht, Transformer.address_val, decode mode g L _ hs.pos]
  simp only [start, ZMod.natCast_zmod_val]
  rfl

theorem apply_eq [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (C : ℕ) (φ : ZMod M → ℂ → ℂ)
    (a b : Fin N → ZMod M) (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2)
    (i : Fin N) :
    apply mode g L C φ a b v i = qc ((2:ℝ)^L)
      ((∑ c : Fin C, slot mode g L (a i) (mapped mode g L φ b v) c) / (M:ℂ)) := by
  let B := mapped mode g L φ b v
  have hp : ∀ j, (ports C a B j).pos = j := fun _ => rfl
  unfold apply
  rw [middle_eq mode g hL hn hm C φ a b v hv]
  simp only [Transformer.last, decode mode g L (ports C a (mapped mode g L φ b v)) hp]
  rfl

/-- The second layer's error against the exact normalized Fourier readout
of the actual intermediate values, including frequency packing. -/
theorem synthesis [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (φ : ZMod M → ℂ → ℂ) (a b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2)
    (hb : ∀ r, ‖mapped mode g L φ b v r‖ ≤ 4*((2:ℝ)^L)^2) (i : Fin N) :
    ‖apply mode g L C φ a b v i - Match3.readout (mapped mode g L φ b v) (a i)‖ ≤
      1/((2:ℝ)^L)^5 := by
  have hr := HeadError.four_le_two_pow hL
  let B := mapped mode g L φ b v
  have he : ‖apply mode g L C φ a b v i - TwoRound.last L a i B‖ ≤ 2/((2:ℝ)^L)^23 := by
    apply Packed.merge hr hc hc' a i B (slot mode g L (a i) B)
    · intro c
      apply FourierLayer.error mode g hL hn hm
      intro j
      split
      · exact hb _
      · rw [norm_zero]; positivity
    · rw [apply_eq mode g hL hn hm C φ a b v hv]
      exact (qc_err hr _).trans ((FixedRow.eps hr (show 24 ≤ 190 by decide)).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (TwoRound.last L a i B) _).trans
    ((add_le_add he (TwoRound.last_error (by omega : 0 < L) hm a i B _ hb)).trans
      (Margins.second hr))

/-- Any spectral rule with a uniform per-frequency implementation error
δ incurs at most δ additional error in the output. -/
theorem transfer [NeZero N] [NeZero M] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M)
    (φ : ZMod M → ℂ → ℂ) (a b : Fin N → ZMod M) (v : Fin N → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 4*((2:ℝ)^L)^2)
    (hb : ∀ r, ‖mapped mode g L φ b v r‖ ≤ 4*((2:ℝ)^L)^2)
    (B : ZMod M → ℂ) (δ : ℝ) (he : ∀ r, ‖mapped mode g L φ b v r - B r‖ ≤ δ) (i : Fin N) :
    ‖apply mode g L C φ a b v i - Match3.readout B (a i)‖ ≤ 1/((2:ℝ)^L)^5 + δ :=
  (norm_sub_le_norm_sub_add_norm_sub _ (Match3.readout (mapped mode g L φ b v) (a i)) _).trans
    (add_le_add (synthesis mode g hL hn hm hc hc' φ a b v hv hb i)
      (Match3.readout_stable _ δ he))
end Spectral
