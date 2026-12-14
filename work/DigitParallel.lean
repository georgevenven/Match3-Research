import DigitTheorem

/-! Batch a finite family of pointwise encodings. Every instance uses
the public dictionary containing the entire short high alphabet. -/
noncomputable section
namespace DigitParallel
open MatrixHeads ChannelIdentity ChannelNetwork WireCount
open ChannelMatrix (lift)
open SparseLayer Balanced FourierLayer DigitNetwork DigitJob

variable {N Q L : ℕ} {A : Type} [Fintype A] [DecidableEq A]

def pass (mode : Mode) (g : Groups N) (L : ℕ)
    (X : Fin N → A → DigitStack.Row N Q) (i : Fin N) : A → Results Q L :=
  let R := (2:ℝ)^L
  let raw := ChannelBatch.run mode R (A:= A × Jobs)
    (fun h t => lift (none : Ch Q) (MatrixHeads.Q (3*N) R h t))
    (fun h t => lift (none : Ch Q) (MatrixHeads.K h t))
    (fun h o => lift o.1 (route W h o.2))
    (fun j u p => embed g L (X u j.1 j.2 p.1) p.2)
  fun a j b o => raw i ((a,j),b,o) + ChannelLayer.adjust mode o

theorem pass_eq (mode : Mode) (g : Groups N) (L : ℕ)
    (X : Fin N → A → DigitStack.Row N Q) (i : Fin N) (a : A) :
    pass mode g L X i a = DigitStack.pass mode g L (fun j => X j a) i := by
  funext j b o
  simp only [pass,DigitStack.pass,ChannelBatch.realize]

def row (Q y : ℕ) := pack y (fun a : Fin Q => a.val)

def run [NeZero N] [NeZero Q] (mode : Mode) (g : Groups N) (d : Bool)
    (Qbits : ℕ) (pos : Fin N → Fin N) (f : A → ℕ → ℕ) (x : Fin N → ℕ) (i : Fin N) (a : A) :=
  let z := pass mode g Qbits (fun j b => DigitStack.start (pos j) (row Q (f b (x j))))
  let y := pass mode g Qbits (fun j b => DigitStack.localRow g Q (z j b))
  decode g d Q (y i a)

theorem realize [NeZero N] [NeZero Q] (mode : Mode) (g : Groups N) (d : Bool)
    (pos : Fin N → Fin N) (f : A → ℕ → ℕ) (x : Fin N → ℕ) (i : Fin N) (a : A) :
    run (Q:=Q) mode g d L pos f x i a =
      DigitNetwork.solve mode g d L Q pos (fun j => row Q (f a (x j))) i := by
  rw [← DigitStack.eq_solve]
  simp only [run,DigitStack.run,pass_eq]

theorem counts [NeZero N] [NeZero Q] (mode : Mode) (g : Groups N) (d : Bool)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (f : A → ℕ → ℕ) (hf : ∀ a y, f a y < N*Q) (x : Fin N → ℕ) (i : Fin N) (a : A) :
    run (Q:=Q) mode g d (DigitTheorem.bits N Q Q) pos f x i a =
      CountOracle.spec (CountOracle.policy d) (N*Q) (f a ∘ x) i := by
  rw [realize]
  have h := DigitTheorem.size N Q Q
  have hd : Palette.covers (fun b : Fin Q => b.val) (DigitCounts.high N ∘ f a ∘ x) Q := by
    refine ⟨fun b => b.isLt,fun j => ?_⟩
    exact ⟨⟨_,(Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by rw [mul_comm]; exact hf a (x j))⟩,rfl⟩
  exact DigitNetwork.known mode g d h.large h.low h.width (NeZero.pos Q) h.product
    pos hp (f a ∘ x) (fun j => hf a (x j)) (fun b : Fin Q => b.val) hd i

end DigitParallel
