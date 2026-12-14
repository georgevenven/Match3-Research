import Blend
import CharacterChart
import DistinctMatch

/-!
The shared-bank construction uses the original N rows. Row j processes
frequencies j+c*N. Each bank has 2*(48L+1) heads and serves all powers.
In the reverse pass the query and key feature roles are interchanged.
The extra copy head transmits only the row's label and address.
-/
noncomputable section
namespace SharedRows
open Finset Grid Balanced FourierLayer CharacterChart DistinctIdentity Packed
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P N L B C d : ℕ} [NeZero M] [NeZero P]

def copy (mode : Mode) (L : ℕ) (i : Fin N) (x : Fin N → ℕ) :=
  match mode with
  | .fixed => Network.keep L i x
  | .boundary => RealHead.keep L i x

theorem copy_eq (mode : Mode) (hL : 2 ≤ L) (hn : N ≤ 2^L) (i : Fin N) (x : Fin N → ℕ)
    (hx : ∀ j, x j ≤ 2^L) : copy mode L i x = x i := by
  cases mode with
  | fixed => exact Network.keep_eq hL i x
  | boundary => exact RealHead.keep_eq hL hn i x hx

def pos [NeZero N] (mode : Mode) (L : ℕ) (i : Fin N) : Fin N :=
  Transformer.address (copy mode L i Fin.val)

def symbol (mode : Mode) (L : ℕ) (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) : A :=
  code.symm (copy mode L i (fun j => (code (x j)).val) : ZMod M)

theorem pos_eq [NeZero N] (mode : Mode) (hL : 2 ≤ L) (hn : N ≤ 2^L) (i : Fin N) :
    pos mode L i = i := by
  unfold pos
  rw [copy_eq mode hL hn _ _ (fun j => j.isLt.le.trans hn), Transformer.address_val]

omit [AddCommMonoid A] [DecidableEq A] in
theorem symbol_eq (mode : Mode) (hL : 2 ≤ L) (hn : N ≤ 2^L) (hm : M ≤ 2^L)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) : symbol mode L code x i = x i := by
  unfold symbol
  rw [copy_eq mode hL hn _ _ (fun j => (ZMod.val_lt _).le.trans hm)]
  simp

/-- Attention pass one. The scalar t is absent. The samples are used
only at the K+1 indices in the finite sum defining combine. -/
def samples (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (x : Fin N → A) (r : ZMod M) : ℕ → ℂ :=
  SharedBank.sample mode g ((2:ℝ)^L) B P (fun j => F.dot r (x j)) (fun _ => 1)

def spectrum (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (x : Fin N → A) (r : ZMod M) (t : ℕ) : ℂ :=
  SharedBank.combine ((2:ℝ)^L) L B (t+1) (samples F mode g L x r)

/-- Input to the local rule is the list of recovered power sums, indexed
from zero. The concrete rules below inspect only a finite initial segment. -/
abbrev Rule (d : ℕ) := (ℕ → ℂ) → Fin (d+1) → ℂ

def intermediate (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (φ : Rule d) (x : Fin N → A) (r : ZMod M) := φ (spectrum F mode g L x r)

def source [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (φ : Rule d) (x : Fin N → A) (c : Fin C) (j : Fin N) : Fin (d+1) → ℂ :=
  if indexOf (pos mode L j) c < M then intermediate F mode g L φ x (indexOf j c : ZMod M)
  else fun _ => 0

def slot [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) (c : Fin C) : ℂ :=
  Blend.synth mode g ((2:ℝ)^L) L B P
    (fun j => F.dot (indexOf (pos mode L j) c : ZMod M) (symbol mode L code x i))
    (source F mode g L φ x c)

def apply [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L C : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) : ℂ :=
  qc ((2:ℝ)^L) ((∑ c : Fin C, slot F mode g L code φ x i c) / (M:ℂ))

/-- All scalar and dimension assumptions used for both passes. -/
structure Budget (N M P B L d : ℕ) : Prop where
  positive : 0 < B
  length : 2 ≤ L
  rows : N ≤ 2^L
  modulus : M ≤ 2^L
  roots : P ≤ 2^L
  order : (N+3)^d ≤ 2^L
  rate : (d+1)*B ≤ L

omit [NeZero M] [NeZero P] in
theorem Budget.base (h : Budget N M P B L d) : (B:ℝ) ≤ (2:ℝ)^L := by
  have hb : B ≤ L := (Nat.le_mul_of_pos_left B (Nat.succ_pos d)).trans h.rate
  exact_mod_cast hb.trans (Nat.lt_two_pow_self (n:=L)).le

omit [NeZero M] [NeZero P] in
theorem Budget.terms (h : Budget N M P B L d) : (d:ℝ)+1 ≤ (2:ℝ)^L := by
  exact_mod_cast DistinctMatch.order_le h.order

theorem scheduled (N M P d : ℕ) (hp : P ≤ max M (N+3)) :
    Budget N M P (OrderBudget.base N M) (OrderBudget.bits N M d) d := by
  obtain ⟨hL,hn,hm,hd⟩ := OrderBudget.bounds N M d
  have hmax : max M (N+3) ≤ 2^OrderBudget.base N M :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hle : OrderBudget.base N M ≤ OrderBudget.bits N M d :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _),hL,hn,hm,
    hp.trans (hmax.trans (Nat.pow_le_pow_right (by decide) hle)),hd,le_rfl⟩

theorem spec_error (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (x : Fin N → A) (r : ZMod M) (t : ℕ) (ht : t ≤ d) :
    ‖spectrum F mode g L x r t - Newton.p univ (wave F.sys x r) t‖ ≤ 1/((2:ℝ)^L)^8 := by
  have ht' := (Nat.mul_le_mul_right B (Nat.succ_le_succ ht)).trans h.rate
  have he := SharedBank.analyze mode g h.length rfl (by exact_mod_cast h.rows) h.positive
    h.base (by exact_mod_cast h.roots : (P:ℝ) ≤ (2:ℝ)^L) ht'
    (fun j => F.dot r (x j)) (fun j => F.bound r (x j)) (fun _ => 1) (fun _ => by simp)
  have hp (j : Fin N) : ZMod.stdAddChar (F.dot r (x j) : ZMod P) = F.sys.char r (x j) :=
    F.phase r (x j)
  simpa only [spectrum,samples,hp, mul_one,Newton.p,wave] using he

def idealSlot (F : Chart A J M P B) (a : A) (U : ZMod M → Fin (d+1) → ℂ) (c : Fin C)
    (N : ℕ) : ℂ :=
  ∑ j : Fin N, if indexOf j c < M then
    Blend.target (F.sys.char (indexOf j c : ZMod M) a) (U (indexOf j c : ZMod M)) else 0

theorem slot_error [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A)
    (hu : ∀ r t, ‖intermediate F mode g L φ x r t‖ ≤ (2:ℝ)^L) (i : Fin N) (c : Fin C) :
    ‖slot F mode g L code φ x i c -
      idealSlot F (x i) (intermediate F mode g L φ x) c N‖ ≤ 1/((2:ℝ)^L)^5 := by
  have hv (j : Fin N) (t : Fin (d+1)) :
      ‖source F mode g L φ x c j t‖ ≤ (2:ℝ)^L := by
    unfold source
    split
    · exact hu _ _
    · rw [norm_zero]; positivity
  let T := fun j : Fin N => F.dot (indexOf (pos mode L j) c : ZMod M) (symbol mode L code x i)
  have he := Blend.row_error mode g h.length rfl (by exact_mod_cast h.rows) h.terms
    h.positive h.base (by exact_mod_cast h.roots : (P:ℝ) ≤ (2:ℝ)^L) h.rate
    T (fun j => F.bound _ _) _ hv
  have heq : (∑ j, Blend.target (ZMod.stdAddChar (T j : ZMod P)) (source F mode g L φ x c j)) =
      idealSlot F (x i) (intermediate F mode g L φ x) c N := by
    refine sum_congr rfl fun j _ => ?_
    unfold T source
    rw [pos_eq mode h.length h.rows, symbol_eq mode h.length h.rows h.modulus]
    split
    · rw [Chart.dot, F.phase]
    · simp [Blend.target]
  rw [heq] at he
  exact he

end SharedRows
