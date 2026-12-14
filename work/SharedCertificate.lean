import SharedBounds
import SharedNetwork
import RealWords

/-!
Interface bounds at the inputs and outputs of the actual attention layers.
For exact internal softmax the same output alphabet works simultaneously
for all inputs, heads, coordinates and calls. For the grid semantics we
bound the individual masses, weighted terms and output numerators.
-/
noncomputable section
namespace SharedCertificate
open Finset Balanced FourierLayer SharedMatrix SharedNetwork SharedRows CharacterChart
open SharedBounds SparseLayer
open WireCount (Out Head)
variable {J : Type} [Fintype J] {N C L P B : ℕ}

def logits (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L)
    (i : Fin N) (h : Head C L) (j : Fin N) : ℝ :=
  ∑ t : SharedWidth.Inner J, project (embed g (x i)) (Q B P ((2:ℝ)^L) h t) *
    project (embed g (x j)) (K h t)

def values (g : Groups N) (x : Fin N → Port J N C L) (h : Head C L)
    (o : Fin 3) (j : Fin N) : ℝ := project (embed g (x j)) (W h o)

structure Within (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L) : Prop where
  exponential : ∀ i h j,
    |OneLayer.mass ((2:ℝ)^L) (logits g B P x i h j)| ≤ (2:ℤ)^(384*L)
  weighted : ∀ i h o j, |OneLayer.term ((2:ℝ)^L) (logits g B P x i h j) (values g x h o j)
    (∑ k, OneLayer.mass ((2:ℝ)^L) (logits g B P x i h k))| ≤ (2:ℤ)^(384*L)
  output : ∀ i o, ∃ z : ℤ, |z| ≤ (2:ℤ)^(384*L) ∧
    run .fixed g B P x i o = (z:ℝ)/((2:ℝ)^L)^192

def safe (mode : Mode) (g : Groups N) (B P : ℕ) (s : Finset ℝ) (x : Fin N → Port J N C L) :=
  match mode with
  | .fixed => Within g B P x
  | .boundary => ∀ i o, run .boundary g B P x i o ∈ s

theorem alphabet [NeZero N] (hL : 2 ≤ L) (hn : N ≤ 2^L) :
    ∃ s : Finset ℝ, #s ≤ 2^(384*L+2) ∧
    ∀ (mode : Mode) (g : Groups N) (B P : ℕ) (x : Fin N → Port J N C L),
      (∀ j, small (x j)) → safe mode g B P s x := by
  obtain ⟨s,hs,ht⟩ := RealWords.alphabet (N:=N) hL
  refine ⟨s,hs,?_⟩
  intro mode g B P x hx
  have hv (h : Head C L) (o : Fin 3) (j : Fin N) :
      |values g x h o j| ≤ 4*((2:ℝ)^L)^2 := val_bound g hL hn (x j) (hx j) h o
  cases mode with
  | fixed =>
    refine ⟨fun i h j => HeadWords.mass hL rfl (nonpos g B P hL (x i) (x j) h),
      fun i h o j => HeadWords.term hL rfl (logits g B P x i h) _ (hv h o) j,?_⟩
    rintro i ⟨h,k⟩
    unfold run
    rw [route_eq]
    exact HeadWords.output hL rfl hn (logits g B P x i h) _ (hv h k)
  | boundary =>
    rintro i ⟨h,k⟩
    unfold run
    rw [route_eq]
    exact ht (logits g B P x i h) _ (hv h k)

variable {A : Type} [AddCommMonoid A] [DecidableEq A] {M d : ℕ} [NeZero M] [NeZero P]

theorem first_small (F : Chart A J M P B) (h : Budget N M P B L d) (C : ℕ)
    (code : A ≃ ZMod M) (x : Fin N → A) (j : Fin N) :
    small (firstRows F L C code x j) := by
  refine ⟨(ZMod.val_lt (code (x j))).le.trans h.modulus,?_⟩
  intro c u
  change ‖(1:ℂ)‖ ≤ _
  rw [norm_one]
  nlinarith [HeadError.four_le_two_pow h.length]

theorem second_small [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (C : ℕ) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A)
    (hu : ∀ r t, ‖intermediate F mode g L φ x r t‖ ≤ (2:ℝ)^L) (j : Fin N) :
    small (secondRows F mode g L C code φ x j) := by
  rw [second_eq]
  refine ⟨Nat.zero_le _,?_⟩
  intro c k
  apply Blend.value_bound h.length rfl h.terms h.rate (source F mode g L φ x c j) _
    (mem_range.mpr k.isLt)
  intro t
  unfold source
  split
  · exact hu _ _
  · rw [norm_zero]; positivity

def cost (J : Type) [Fintype J] (C L : ℕ) :=
  SharedWidth.width J C L * (768*L) * Fintype.card (Head C L) * 2

theorem budget (F : Chart A J M P B) (h : Budget N M P B L d) (hc : M ≤ C*N) :
    SharedWidth.width J C L ≤ 300*C*L ∧ cost J C L ≤ 50000000*C^2*L^3 := by
  have hC : 1 ≤ C := Nat.pos_of_mul_pos_right ((NeZero.pos M).trans_le hc)
  have hB : B ≤ L := (Nat.le_mul_of_pos_left B (Nat.succ_pos d)).trans h.rate
  have hw := SharedWidth.bound (F.short.trans (Nat.mul_le_mul_left 2 hB)) hC h.length
  exact ⟨hw,WireCount.param_count_le hC h.length hw le_rfl rfl⟩

end SharedCertificate
