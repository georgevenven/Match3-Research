import MatrixHeads

/-!
The construction as a composition of two matrix attention layers and three
shared per-row functions. At the input each row receives only its own
public address and token. No side channel passes through either layer.
-/
noncomputable section
namespace Transformer
open MatrixHeads WireCount Finset Grid Balanced PhaseKernel

variable {N M C L : ℕ}

def decodeSide (g : Groups N) (z : Out C L → ℝ)
    (c : Fin C) (s : Bool) (h : Fin (48*L+1)) : ℂ :=
  let o := fun k => z (some (c,s,h),k)
  let read := fun k => q ((2:ℝ)^L) ((#(side g (!s)):ℝ) * o k / o 2)
  (read 0 : ℂ) + (read 1 : ℂ) * Complex.I

def decodeBank (g : Groups N) (z : Out C L → ℝ) (c : Fin C) : ℂ :=
  let R := (2:ℝ)^L
  qc R (∑ h : Fin (48*L+1), qc R (weight L h.val) *
    (decodeSide g z c false h + decodeSide g z c true h))

theorem decodeSide_run (g : Groups N) (x : Fin N → Port N M C) (hp : ∀ i, (x i).pos = i)
    (i : Fin N) (c : Fin C) (s : Bool) (h : Fin (48*L+1)) :
    decodeSide g (run g L x i) c s h =
    Network.pair (side g s) (side g (!s)) ((2:ℝ)^L) L h.val ((x i).query c)
      (fun j => (x j).source c) (fun j => (x j).val c) := by
  simp only [decodeSide, bank_out g x hp, Network.pair, Network.component]
  simp [value, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide]

theorem decodeBank_run (g : Groups N) (L : ℕ) (x : Fin N → Port N M C)
    (hp : ∀ i, (x i).pos = i) (i : Fin N) (c : Fin C) :
    decodeBank g (run g L x i) c =
    Network.bank g ((2:ℝ)^L) L ((x i).query c)
      (fun j => (x j).source c) (fun j => (x j).val c) := by
  simp only [decodeBank, Network.bank, decodeSide_run g x hp]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- Local pre-attention map. -/
def first (C : ℕ) (i : Fin N) (x : ZMod M) : Port N M C where
  pos := i
  tok := x.val
  query := fun c => (Packed.indexOf i c : ZMod M)
  source := fun _ => x
  val := fun _ => 1

def address [NeZero N] (n : ℕ) : Fin N := ⟨n % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem address_val [NeZero N] (i : Fin N) : address i.val = i := by
  ext
  exact Nat.mod_eq_of_lt i.isLt

/-- Local map between layers. It sees only one output row. -/
def second [NeZero N] (M : ℕ) (g : Groups N) (z : Out C L → ℝ) : Port N M C where
  pos := address ⌊z (none,0)⌋₊
  tok := ⌊z (none,1)⌋₊
  query := fun _ => (⌊z (none,1)⌋₊ : ZMod M)
  source := fun c => ((⌊z (none,0)⌋₊ + c.val * N : ℕ) : ZMod M)
  val := fun c => if ⌊z (none,0)⌋₊ + c.val * N < M then
                   qc ((2:ℝ)^L) ((decodeBank g z c)^2)
                 else 0

/-- Local readout, followed by a real-part threshold in the decision theorem. -/
def last (M : ℕ) (g : Groups N) (z : Out C L → ℝ) : ℂ :=
  qc ((2:ℝ)^L) ((∑ c : Fin C, decodeBank g z c) / (M:ℂ))

def mid [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : Port N M C :=
  second M g (run g L (fun j => first C j (x j)) i)

def apply [NeZero N] (g : Groups N) (L C : ℕ) (x : Fin N → ZMod M) (i : Fin N) : ℂ :=
  last M g (run g L (mid g L C x) i)

theorem mid_pos [NeZero N] (g : Groups N) (hL : 2 ≤ L) (C : ℕ) (x : Fin N → ZMod M)
    (i : Fin N) : (mid g L C x i).pos = i := by
  change address ⌊run g L (fun j => first C j (x j)) i (none,0)⌋₊ = i
  rw [copy_pos _ _ (fun _ => rfl), Network.keep_eq hL, address_val]

theorem apply_eq [NeZero N] (g : Groups N) (hL : 2 ≤ L) (C : ℕ)
    (x : Fin N → ZMod M) (i : Fin N) :
    apply g L C x i = Network.compute g L C x i := by
  have hp : ∀ j, (first C j (x j)).pos = j := fun _ => rfl
  simp only [apply, last, decodeBank_run g L _ (mid_pos g hL C x)]
  simp only [mid, second, copy_pos g _ hp, copy_tok g _ hp, decodeBank_run g L _ hp]
  rfl

theorem count_error [NeZero N] [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L) (hn' : N ≤ 2^L)
    (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M) (x : Fin N → ZMod M) (i : Fin N) :
    ‖apply (halves hn) L C x i - (Match3.count x i : ℂ)‖ < 1/2 := by
  rw [apply_eq _ hL, Network.compute_eq _ hL]
  exact FixedMatch.count_error _ hL rfl hn' hm hc hc' x i

theorem all_moduli [NeZero N] [NeZero M] (hn : 2 ≤ N) (hL : 2 ≤ L) (hn' : N ≤ 2^L)
    (hm : M ≤ 2^L) (hc : M ≤ C*N) (hc' : C ≤ M) (x : Fin N → ZMod M) (i : Fin N) :
    1/2 < (apply (halves hn) L C x i).re ↔ ∃ j k, x i + x j + x k = 0 := by
  rw [apply_eq _ hL]
  exact Network.all_moduli hn hL hn' hm hc hc' x i

/-- Two matrix attention layers, no additional rows, and exactly two slots. -/
theorem match3 [NeZero N] (hn : 2 ≤ N) (x : Fin N → ZMod (2*N)) (i : Fin N) :
    1/2 < (apply (halves hn) (FixedMatch.bits N) 2 x i).re ↔
      ∃ j k, x i + x j + x k = 0 := by
  rw [apply_eq _ (show 2 ≤ FixedMatch.bits N from le_max_left _ _)]
  exact Network.match3 hn x i

end Transformer
