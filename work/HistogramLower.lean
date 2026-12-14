import OrbitInput
import HistogramModel

/-! A one-layer lower bound with the promise that the number of
distinct symbols is exactly D. Only the answer at a zero target is
required, and the alphabet bound is imposed only on promised inputs. -/
noncomputable section
namespace HistogramLower
open Finset OrbitFrame DisjointCounts OrbitCount RealLower CountOracle
variable {N M D H m p n : ℕ} [NeZero N] [NeZero M]

structure Layer (N M H m : ℕ) where
  score : Fin H → Fin N → ZMod M → ℝ
  value : Fin H → Fin m → Fin N → ZMod M → ℝ
  quant : Fin H → Fin m → ℝ → ℝ
  mono : ∀ h o, Monotone (quant h o)
  out : (Fin H → Fin m → ℝ) → ℕ

def promised (D : ℕ) (x : Fin N → ZMod M) :=
  x 0 = 0 ∧ #(Multiplicity.support (ZMod.val ∘ x)) = D

def coord (T : Layer N M H m) (x : Fin N → ZMod M) (h : Fin H) (o : Fin m) :=
  T.quant h o (mean (T.score h) (T.value h o) x)

def budget (D p : ℕ) (T : Layer N M H m) :=
  ∀ h o, ∃ s : Finset ℝ, #s ≤ 2^p ∧ ∀ x, promised D x → coord T x h o ∈ s

def correct (D : ℕ) (d : Bool) (T : Layer N M H m) :=
  ∀ x : Fin N → ZMod M, promised D x →
    T.out (coord T x) = spec (policy d) M (ZMod.val ∘ x) 0

theorem reduction (d : Bool) (f : Frame N M D n) (T : Layer N M H m)
    (hb : budget D p T) (hc : correct D d T) : n ≤ 256*(H*m*p) := by
  classical
  let I := Fin H × Fin m
  let t := fun i : I => T.score i.1
  let v := fun i : I => T.value i.1 i.2
  let q := fun i : I => T.quant i.1 i.2
  let out := fun y : I → ℝ => baseline f d < T.out (fun h o => y (h,o))
  let S := OrbitInput.part f
  let l := OrbitInput.left f
  let r := OrbitInput.right f
  have he (a b : Bits n) : assemble S l r a b = OrbitInput.line f a b := OrbitInput.split f a b
  have hp (a b : Bits n) : promised D (OrbitInput.line f a b) :=
    ⟨OrbitInput.first f a b,OrbitInput.diversity f a b⟩
  have hq (i : I) : RatioProtocol.Fits
      (fun a b => mean (t i) (v i) (assemble S l r a b)) (q i) p := by
    obtain ⟨s,hsize,hmem⟩ := hb i.1 i.2
    apply le_trans _ hsize
    apply card_le_card
    intro z hz
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
    exact hmem _ (by rw [he]; exact hp a b)
  have hs (a b : Bits n) :
      out (fun i => q i (mean (t i) (v i) (assemble S l r a b))) ↔ meets a b := by
    simp only [he]
    change baseline f d < T.out (coord T (OrbitInput.line f a b)) ↔ _
    rw [hc _ (hp a b),OrbitInput.count,OrbitCount.detect]
  have hh := RealLower.lower S l r t v q out (fun i => T.mono i.1 i.2) hq hs
  simpa only [I,Fintype.card_prod,Fintype.card_fin] using hh

theorem lower (hd : 1 ≤ D) (hn : D ≤ N) (hm : D ≤ M) (d : Bool) (T : Layer N M H m)
    (hb : budget D p T) (hc : correct D d T) :
    HistogramGap.size N M D ≤ 1536*(H*m*p) + 6 := by
  obtain ⟨f⟩ := supply hd hn hm
  have hr := reduction d f T hb hc
  unfold OrbitFrame.bits at hr
  omega

end HistogramLower
