import PortPad
import MeanOps

/-! The same number of heads and scalar coordinates at every layer.
A reserved uniform head conveys one choice shared by all rows.
Only the data supplied to the local map depends on that choice. -/
noncomputable section
namespace PortStage
open PortWord Finset FourierLayer

abbrev H (L : ℕ) := Fin (192*(L+1))
abbrev J (L : ℕ) := Fin (L+3)
abbrev O (B : ℕ) := Fin (3*B+48)
abbrev All (L : ℕ) := Option (H L)
abbrev Data (L B : ℕ) := Family (H L) (J L) (O B)
abbrev Bus (L B : ℕ) := Family (All L) (J L) (O B)
abbrev In (L B : ℕ) := Reply (H L) (O B)
abbrev Full (L B : ℕ) := Reply (All L) (O B)

structure Stage (L B : ℕ) (X Y : Type) where
  enc : X → Data L B
  dec : In L B → Y

structure Step (L B : ℕ) (X Y : Type) where
  enc : X → Bus L B
  dec : Full L B → Y

variable {N L B : ℕ} {X Y Z U : Type}

def data (v : Full L B) : In L B := fun c => v (some c.1,c.2)

def make (f : Data L B) (b : ℕ) : Bus L B
  | none => ⟨fun _ => 0,fun _ => 0,fun _ => b⟩
  | some h => clean L (f h)

def flag (u : Full L B) := MeanOps.nearest (u (none,0))

def single (s : Stage L B X Y) : Step L B X Y :=
  ⟨fun x => make (s.enc x) 0,fun v => s.dec (data v)⟩

def branch (s : Stage L B X Y) (t : Stage L B Z U) : Step L B (X ⊕ Z) (Y ⊕ U) :=
  ⟨Sum.elim (fun x => make (s.enc x) 1) (fun z => make (t.enc z) 0),
    fun v => if flag v = 1 then .inl (s.dec (data v)) else .inr (t.dec (data v))⟩

def map (s : Step L B X Y) (f : U → X) (g : Y → Z) : Step L B U Z :=
  ⟨s.enc ∘ f,g ∘ s.dec⟩

def run (mode : Mode) (s : Step L B X Y) (x : Fin N → X) (i : Fin N) :=
  s.dec (pass mode L (s.enc ∘ x) i)

def eval (mode : Mode) (s : Stage L B X Y) (x : Fin N → X) :=
  run mode (single s) x

def Safe (s : Step L B X Y) := ∀ x h, Good L (s.enc x h)

theorem good (hl : 2 ≤ L) (f : Data L B) {b : ℕ} (hb : b ≤ 1) (h : All L) :
    Good L (make f b h) := by
  cases h
  · exact ⟨fun _ => (small_zero L).1,fun _ => (small_zero L).2.1,
      fun _ => (small_nat hl (hb.trans Nat.one_le_two_pow)).2⟩
  · exact clean_good _ _

theorem single_safe (hl : 2 ≤ L) (s : Stage L B X Y) : Safe (single s) :=
  fun x h => good hl (s.enc x) (Nat.zero_le 1) h

theorem branch_safe (hl : 2 ≤ L) (s : Stage L B X Y) (t : Stage L B Z U) :
    Safe (branch s t) := by
  rintro (x|z) h
  · exact good hl (s.enc x) le_rfl h
  · exact good hl (t.enc z) (Nat.zero_le 1) h

theorem map_safe {s : Step L B X Y} (hs : Safe s) (f : U → X) (g : Y → Z) :
    Safe (map s f g) := fun x h => hs (f x) h

theorem apply_map (mode : Mode) (s : Step L B X Y) (f : U → X) (g : Y → Z) (x : Fin N → U) :
    run mode (map s f g) x = g ∘ run mode s (f ∘ x) := rfl

theorem read_bit (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (w : Fin N → Data L B)
    {b : ℕ} (hb : b ≤ 1) (i : Fin N) :
    flag (pass mode L (fun j => make (w j) b) i) = b := by
  have he := MeanOps.copy_eq mode hl hn (fun _ : Fin N => 0) (fun _ => b) i
    (fun _ => hb.trans Nat.one_le_two_pow) (fun _ _ => rfl)
  unfold MeanOps.copy MeanOps.read ExactGather.logits at he
  simpa [flag,pass,make,dot,ExactGather.dot,SparseRank.live,ExactGather.score] using he

theorem data_flag (mode : Mode) (w : Fin N → Data L B) (b : ℕ) (i : Fin N) :
    data (pass mode L (fun j => make (w j) b) i) =
      data (pass mode L (fun j => make (w j) 0) i) := by
  funext ⟨h,o⟩
  simp only [data,pass,make]

theorem left (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (s : Stage L B X Y) (t : Stage L B Z U) (x : Fin N → X) :
    run mode (branch s t) (Sum.inl ∘ x) = Sum.inl ∘ eval mode s x := by
  funext i
  change (if flag (pass mode L (fun j => make (s.enc (x j)) 1) i) = 1 then _ else _) = _
  rw [read_bit mode hl hn _ le_rfl,if_pos rfl]
  exact congrArg (fun v => Sum.inl (β := U) (s.dec v)) (data_flag mode (s.enc ∘ x) 1 i)

theorem right (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L)
    (s : Stage L B X Y) (t : Stage L B Z U) (z : Fin N → Z) :
    run mode (branch s t) (Sum.inr ∘ z) = Sum.inr ∘ eval mode t z := by
  funext i
  change (if flag (pass mode L (fun j => make (t.enc (z j)) 0) i) = 1 then _ else _) = _
  rw [read_bit mode hl hn _ (Nat.zero_le 1),if_neg (by decide : (0:ℕ) ≠ 1)]
  rfl

def rect {A I C : Type} (e : PortPad.Layout A I C (H L) (J L) (O B))
    (p : X → Family A I C) (d : Reply A C → Y) : Stage L B X Y :=
  ⟨PortPad.pad e ∘ p,d ∘ PortPad.project e⟩

theorem rect_eq {A I C : Type} [Fintype I] (mode : Mode)
    (e : PortPad.Layout A I C (H L) (J L) (O B))
    (p : X → Family A I C) (d : Reply A C → Y) (x : Fin N → X)
    (hx : ∀ i h, Good L (p (x i) h)) :
    eval mode (rect e p d) x = d ∘ pass mode L (p ∘ x) := by
  funext i
  have he : data (pass mode L ((single (rect e p d)).enc ∘ x) i) =
      pass mode L (PortPad.pad e ∘ (p ∘ x)) i := by
    funext ⟨h,o⟩
    have hclean j := unclean (PortPad.good e _ (hx j) h)
    simp only [data,pass,single,rect,make,Function.comp_apply,hclean]
  change d (PortPad.project e (data (pass mode L ((single (rect e p d)).enc ∘ x) i))) = _
  rw [he,PortPad.realize]
  rfl

end PortStage
