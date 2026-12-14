import SharedMatrix

/-!
The two-layer network, factored into three row maps and two calls to the
same multi-head matrix operation. The middle map gets a single row of
the first layer's output. There is no separate residual channel.
-/
noncomputable section
namespace SharedNetwork
open Finset Grid Balanced FourierLayer CharacterChart SharedRows SharedMatrix Packed
open WireCount (Out)
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {N M P C B L d : ℕ} [NeZero M] [NeZero P]

def first (F : Chart A J M P B) (L C : ℕ) (code : A ≃ ZMod M) (i : Fin N) (x : A) :
    Port J N C L where
  pos := i
  tok := (code x).val
  query := fun c => F.key (indexOf i c : ZMod M)
  source := fun _ => F.digit x
  val := fun _ _ => 1

def decode (g : Groups N) (B : ℕ) (z : Out C L → ℝ) (c : Fin C) (t : ℕ) : ℂ :=
  SharedBank.combine ((2:ℝ)^L) L B (t+1) (SharedMatrix.read g z c)

def middle [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (code : A ≃ ZMod M) (φ : Rule d) (z : Out C L → ℝ) : Port J N C L :=
  let i := Transformer.address (N:=N) (rounded mode (z (none,0)))
  let a := code.symm (rounded mode (z (none,1)) : ZMod M)
  { pos := i
    tok := 0
    query := fun _ => F.digit a
    source := fun c => F.key (indexOf i c : ZMod M)
    val := fun c h => Blend.value ((2:ℝ)^L) L B
      (if indexOf i c < M then φ (decode g B z c) else fun _ => 0) h.val }

def last (g : Groups N) (M : ℕ) (z : Out C L → ℝ) : ℂ :=
  qc ((2:ℝ)^L) ((∑ c : Fin C, Blend.scale ((2:ℝ)^L) *
    ∑ h ∈ range (48*L+1), SharedMatrix.read g z c h) / (M:ℂ))

def firstRows (F : Chart A J M P B) (L C : ℕ) (code : A ≃ ZMod M) (x : Fin N → A) :=
  fun j => first F L C code j (x j)

def secondRows [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L C : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) :=
  fun i => middle F mode g code φ (run mode g B P (firstRows F L C code x) i)

def network [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L C : ℕ)
    (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) : ℂ :=
  last g M (run mode g B P (secondRows F mode g L C code φ x) i)

theorem decode_eq (F : Chart A J M P B) (mode : Mode) (g : Groups N) (L : ℕ)
    (code : A ≃ ZMod M) (x : Fin N → A) (i : Fin N) (c : Fin C) :
    decode g B (run mode g B P (firstRows F L C code x) i) c =
      SharedRows.spectrum F mode g L x (indexOf i c : ZMod M) := by
  funext t
  unfold decode SharedRows.spectrum SharedBank.combine
  congr 1
  refine sum_congr rfl fun h hh => ?_
  rw [read_eq mode g B P _ (fun _ => rfl) i c h (mem_range.mp hh)]
  have he (j : Fin N) :
      dot (firstRows F L C code x i) (firstRows F L C code x j) c =
      F.dot (indexOf i c : ZMod M) (x j) :=
    sum_congr rfl fun _ _ => Nat.mul_comm _ _
  simp only [he]
  rfl

def specification [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (L C : ℕ) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) (i : Fin N) :
    Port J N C L where
  pos := pos mode L i
  tok := 0
  query := fun _ => F.digit (symbol mode L code x i)
  source := fun c => F.key (indexOf (pos mode L i) c : ZMod M)
  val := fun c h => Blend.value ((2:ℝ)^L) L B (source F mode g L φ x c i) h.val

theorem second_eq [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (L C : ℕ) (code : A ≃ ZMod M) (φ : Rule d) (x : Fin N → A) :
    secondRows F mode g L C code φ x = specification F mode g L C code φ x := by
  funext i
  unfold secondRows middle
  simp only [copy_pos mode g B P (firstRows F L C code x) (fun _ => rfl),
    copy_tok mode g B P (firstRows F L C code x) (fun _ => rfl),decode_eq]
  rfl

theorem network_eq [NeZero N] (F : Chart A J M P B) (mode : Mode) (g : Groups N)
    (h : Budget N M P B L d) (C : ℕ) (code : A ≃ ZMod M) (φ : Rule d)
    (x : Fin N → A) (i : Fin N) :
    network F mode g L C code φ x i = SharedRows.apply F mode g L C code φ x i := by
  let z := specification F mode g L C code φ x
  have hp : ∀ j, (z j).pos = j := pos_eq mode h.length h.rows
  unfold network
  rw [second_eq]
  unfold last SharedRows.apply
  congr 2
  refine sum_congr rfl fun c _ => ?_
  unfold slot Blend.synth
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [read_eq mode g B P _ hp i c k (mem_range.mp hk)]
  rfl

end SharedNetwork
