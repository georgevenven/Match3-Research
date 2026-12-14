import ChannelLayer
import MatrixPerm

/-!
Vector-valued transforms. Each row keeps a short vector of public or
input-derived metadata. Both attention calls use shared scores. A spectrum
function can mix all channels locally, with no access to any other row.
-/
noncomputable section
namespace ChannelNetwork
open Balanced MatrixHeads WireCount FourierLayer Transformer Packed Grid

variable {N M C L : ℕ} {A : Type} [Fintype A] [DecidableEq A]

abbrev Meta (A : Type) := A → ℕ
abbrev Reply (A : Type) (C L : ℕ) := A → Out C L → ℝ
abbrev Rule (A : Type) (M : ℕ) := Meta A → ZMod M → (A → ℂ) → A → ℂ

def firstPort (C : ℕ) (i : Fin N) (t : Meta A) (b : ZMod M) (v : A → ℂ) (a : A) :
    Port N M C := ⟨i,t a,fun c => indexOf i c,fun _ => b,fun _ => v a⟩

def metadata (z : Reply A C L) : Meta A := fun a => ⌊z a (none,1)⌋₊

def secondPort [NeZero N] (g : Groups N) (a0 : A) (q : Meta A → ZMod M) (φ : Rule A M)
    (z : Reply A C L) (a : A) : Port N M C :=
  let n := ⌊z a0 (none,0)⌋₊
  ⟨address n, metadata z a, fun _ => q (metadata z), fun c => ((n + c.val*N : ℕ) : ZMod M),
    fun c =>
      let r := n + c.val*N
      if r < M then φ (metadata z) r (fun d => decodeBank g (z d) c) a else 0⟩

def pass (mode : Mode) (g : Groups N) (L : ℕ) (a0 : A)
    (x : Fin N → A → Port N M C) (i : Fin N) : Reply A C L :=
  ChannelLayer.run mode g L a0 (fun a j => x j a) i

theorem perm (mode : Mode) (g : Groups N) (L : ℕ) (a0 : A)
    (x : Fin N → A → Port N M C) (e : Fin N ≃ Fin N) (i : Fin N) :
    pass mode g L a0 (x ∘ e) i = pass mode g L a0 x (e i) := by
  funext a o
  unfold pass ChannelLayer.run ChannelMatrix.run
  dsimp only [Function.comp_apply]
  rw [← MatrixPerm.perm _ _ _ _ _ _ e i]
  rfl

def network [NeZero N] (mode : Mode) (g : Groups N) (L C : ℕ) (a0 : A)
    (q : Meta A → ZMod M) (φ : Rule A M) (pos : Fin N → Fin N)
    (T : Fin N → Meta A) (b : Fin N → ZMod M) (v : Fin N → A → ℂ) :
    Fin N → Reply A C L :=
  let z := pass mode g L a0 (fun j => firstPort C (pos j) (T j) (b j) (v j))
  pass mode g L a0 (fun j => secondPort g a0 q φ (z j))

theorem reindex [NeZero N] (mode : Mode) (g : Groups N) (L C : ℕ) (a0 : A)
    (q : Meta A → ZMod M) (φ : Rule A M) (pos : Fin N → Fin N)
    (T : Fin N → Meta A) (b : Fin N → ZMod M) (v : Fin N → A → ℂ)
    (e : Fin N ≃ Fin N) (i : Fin N) :
    network mode g L C a0 q φ (pos ∘ e) (T ∘ e) (b ∘ e) (v ∘ e) i =
    network mode g L C a0 q φ pos T b v (e i) := by
  let x := fun j => firstPort C (pos j) (T j) (b j) (v j)
  let y := fun j => secondPort g a0 q φ (pass mode g L a0 x j)
  change pass mode g L a0 (fun j => secondPort g a0 q φ (pass mode g L a0 (x ∘ e) j)) i =
    pass mode g L a0 y (e i)
  simp_rw [perm mode g L a0 x e]
  exact perm mode g L a0 y e i

def mapped (mode : Mode) (g : Groups N) (L : ℕ) (ψ : ZMod M → (A → ℂ) → A → ℂ)
    (b : Fin N → ZMod M) (v : Fin N → A → ℂ) (r : ZMod M) : A → ℂ :=
  ψ r (fun d => bank mode g L r b (fun j => v j d))

def ports (C : ℕ) (q : Meta A → ZMod M) (T : Fin N → Meta A) (B : ZMod M → A → ℂ)
    (i : Fin N) (a : A) : Port N M C :=
  ⟨i,T i a,fun _ => q (T i),fun c => indexOf i c,
    fun c => if indexOf i c < M then B (indexOf i c) a else 0⟩

theorem middle [NeZero N] (mode : Mode) (g : Groups N) (hL : 2 ≤ L)
    (hn : N ≤ 2^L) (C : ℕ) (a0 : A) (q : Meta A → ZMod M) (φ : Rule A M)
    (T : Fin N → Meta A) (b : Fin N → ZMod M) (v : Fin N → A → ℂ)
    (ht : ∀ j a, T j a ≤ 2^L) (hv : ∀ j a, ‖v j a‖ ≤ 4*((2:ℝ)^L)^2)
    (ψ : ZMod M → (A → ℂ) → A → ℂ) (hφ : ∀ j, φ (T j) = ψ) :
    (fun j => secondPort g a0 q φ
      (pass mode g L a0 (fun i => firstPort C i (T i) (b i) (v i)) j)) =
    ports C q T (mapped mode g L ψ b v) := by
  let x := fun i => firstPort C i (T i) (b i) (v i)
  let z := pass mode g L a0 x
  have valid (d : A) : Reachable.Valid L (fun i => x i d) :=
    ⟨fun _ => rfl,fun j => ht j d,fun j _ => hv j d⟩
  have eq (i : Fin N) (d : A) : z i d = attend mode g L (fun j => x j d) i :=
    ChannelLayer.realize mode g L a0 (fun a j => x j a)
      (fun _ _ => ⟨rfl,rfl,rfl⟩) i d
  have hp (i : Fin N) : ⌊z i a0 (none,0)⌋₊ = i.val := by
    rw [eq]
    exact (FourierLayer.copy mode g hL hn _ (valid a0) i).1
  have ht' (i : Fin N) : metadata (z i) = T i := by
    funext a
    rw [metadata,eq]
    exact (FourierLayer.copy mode g hL hn _ (valid a) i).2
  have hb (i : Fin N) (d : A) (c : Fin C) :
      decodeBank g (z i d) c = bank mode g L (indexOf i c : ZMod M) b (fun j => v j d) := by
    rw [eq,decode mode g L _ (valid d).pos]
    rfl
  funext j a
  change secondPort g a0 q φ (z j) a = _
  simp only [secondPort,hp,ht',hφ,hb,address_val]
  rfl

end ChannelNetwork
