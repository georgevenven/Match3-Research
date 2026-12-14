import MatchK
import RealWords

/-!
Both actual attention layers meet their respective word/alphabet bounds.
The maximum dimension allows zero-padding each of the sparse matrix maps.
The resource measure m p H D is the one in the Match3 conjecture. The
local Boolean-circuit expansion is a separate accounting in the paper.
-/
noncomputable section
namespace OrderCertificate
open Finset MatrixHeads WireCount Balanced FourierLayer OrderBudget

variable {N M L C d : ℕ}

def width (C L : ℕ) :=
  max (Fintype.card (Feature C L)) (max (Fintype.card (Inner L))
    (max (Fintype.card (Head C L)) (Fintype.card (Out C L))))

def cost (C L : ℕ) := width C L * (768*L) * Fintype.card (Head C L) * 2

theorem budget (hC : 1 ≤ C) (hL : 2 ≤ L) : cost C L ≤ 50000000 * C^2 * L^3 :=
  param_count_le hC hL (max_width hC hL) le_rfl rfl

/-- The rounding occurs at the output of each real weighted mean. The
+1/2 used on copy fields belongs to the subsequent local decoding map. -/
def Visible (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) :=
  ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧ ∀ i h o,
    RealHead.head ((2:ℝ)^L) (Certificate.logit g L x i h) (Certificate.val g L x h o) ∈ s

theorem visible [NeZero N] (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) : Visible g L x := by
  obtain ⟨s,hs,hv⟩ := RealWords.alphabet (N:=N) hL
  exact ⟨s,hs,fun i h o => hv _ _ (fun j => ProjectionBounds.val_bound g hL rfl hn
    (x j) (hx.tok j) (hx.val j) h o)⟩

def safe (mode : Mode) (g : Groups N) (L : ℕ) (x : Fin N → Port N M C) : Prop :=
  match mode with
  | .fixed => Certificate.Within g L x
  | .boundary => Visible g L x

theorem safe_of_valid [NeZero N] (mode : Mode) (g : Groups N) (hL : 2 ≤ L) (hn : N ≤ 2^L)
    (x : Fin N → Port N M C) (hx : Reachable.Valid L x) : safe mode g L x := by
  cases mode with
  | fixed => exact Certificate.within g hL hn x hx
  | boundary => exact visible g hL hn x hx

/-- All-input theorem for variable order, with the layer interfaces
bounded and the outputs rounded to exact natural counts. -/
theorem certified [NeZero N] [NeZero M] (mode : Mode) (hN : 2 ≤ N)
    (hc : M ≤ C*N) (hc' : C ≤ M) (d : ℕ) (x : Fin N → ZMod M) :
    let L := bits N M d
    let g := halves hN
    cost C L ≤ 50000000 * C^2 * L^3 ∧
    safe mode g L (fun j => Spectral.start C j (x j) (x j) 1) ∧
    safe mode g L (Spectral.middle mode g L C (MatchK.φ M L d) x x (fun _ => 1)) ∧
    ∀ i, ⌊(MatchK.result mode g L C d x i).re+1/2⌋₊ = KIdentity.count x d i ∧
      (MatchK.solves mode g L C d x i ↔ ∃ j : Fin d → Fin N, x i + ∑ t, x (j t) = 0) := by
  have hC : 1 ≤ C := Nat.pos_of_mul_pos_right ((NeZero.pos M).trans_le hc)
  obtain ⟨hL,hn,hm,hd⟩ := bounds N M d
  refine ⟨budget hC hL, safe_of_valid mode _ hL hn _ (Spectral.start_valid hm C x x _
    (MatchK.ones hL)), safe_of_valid mode _ hL hn _ ?_, MatchK.two_layers mode hN hc hc' d x⟩
  rw [Spectral.middle_eq mode _ hL hn hm C _ x x _ (MatchK.ones hL)]
  exact Spectral.ports_valid hm C x _ (fun r => (MatchK.mapped_error mode _ hL hn hm hd x r).2)

/-- At two slots, even orders up to the logarithmic address budget have
subpolynomial cost. The threshold on N is independent of the order. -/
theorem subpower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ d : ℕ, d+1 ≤ FixedMatch.bits N →
      (cost 2 (bits N (2*N) d) : ℝ) < (N:ℝ)^δ := by
  filter_upwards [OrderBudget.subpower hδ] with N hN
  intro d hd
  refine lt_of_le_of_lt ?_ (hN d hd)
  have hb := budget (C:=2) (by decide) (bounds N (2*N) d).1
  norm_num at hb
  exact_mod_cast hb

end OrderCertificate
