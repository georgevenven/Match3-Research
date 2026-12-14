import StarMatch
import RatioProtocol
/-!
A single exact normalized layer with monotone quantization at its output
already requires n/256 bits at one designated target. Its weights and
values may vary by sender position and by the fixed target.
-/
noncomputable section
namespace StarMasks.Single
open BatchTags MatchPrice.Tags Finset RatioProtocol
open scoped Classical
variable {n p : ℕ} {strict : Bool} {I : Type} [Fintype I]

def repeated (x : Mask n) : Bits n := fun t => x t.1

def sumAll (f : BatchTags.Rows n 0 → ℕ → ℝ) (a b : Mask n) :=
  ∑ u, f u (tags (repeated a) (repeated b) u)

def fstSum (f : BatchTags.Rows n 0 → ℕ → ℝ) (a : Mask n) :=
  ∑ i, f (.inl i) (tags (repeated a) (repeated (fun _ => false)) (.inl i))

def sndSum (f : BatchTags.Rows n 0 → ℕ → ℝ) (b : Mask n) :=
  ∑ i, f (.inr i) (tags (repeated (fun _ => false)) (repeated b) (.inr i))

lemma split (f : BatchTags.Rows n 0 → ℕ → ℝ) (a b : Mask n) :
    sumAll f a b = fstSum f a + sndSum f b := by
  unfold sumAll fstSum sndSum
  rw [Fintype.sum_sum_type]
  congr 1
  apply sum_congr rfl
  intro i _
  rcases i with _|_|_ <;> rfl

def mean (w v : BatchTags.Rows n 0 → ℕ → ℝ) (x y : Bits n) :=
  (∑ u, w u (tags x y u) * v u (tags x y u)) / ∑ u, w u (tags x y u)

lemma comparable (z : Edge n) (w v : BatchTags.Rows n 0 → ℕ → ℝ)
    (hw : ∀ j a, 0 < w j a) :
    Comparable (fun a b => mean w v (repeated a) (repeated b)) := by
  let f := fun j a => w j a * v j a
  have hh (a b : Mask n) : 0 < fstSum w a + sndSum w b := by
    have : Nonempty (BatchTags.Rows n 0) := ⟨target 0 z⟩
    rw [← split]
    exact sum_pos (fun j _ => hw j _) univ_nonempty
  change Comparable (fun a b => sumAll f a b / sumAll w a b)
  simp_rw [split]
  exact ratio _ _ _ _ hh

theorem lower (z : Edge n) (w v : I → BatchTags.Rows n 0 → ℕ → ℝ)
    (q : I → ℝ → ℝ) (out : (I → ℝ) → Prop)
    (hw : ∀ i j a, 0 < w i j a) (hq : ∀ i, Monotone (q i))
    (hb : ∀ i, ∃ V : Finset ℝ, V.card ≤ 2^p ∧ ∀ x y, q i (mean (w i) (v i) x y) ∈ V)
    (hs : ∀ x y, out (fun i => q i (mean (w i) (v i) x y)) ↔
      Accept ((3*n^2)^4) strict (tags x y) (target 0 z)) :
    n ≤ 256 * (Fintype.card I * p) := by
  apply RatioProtocol.lower (fun i a b => mean (w i) (v i) (repeated a) (repeated b))
    q out (fun i => comparable z _ _ (hw i)) hq
  · intro i
    obtain ⟨V,hv,ha⟩ := hb i
    apply le_trans _ hv
    apply card_le_card
    intro t ht
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp ht
    exact ha _ _
  · intro a b
    exact (hs _ _).trans (on_tags _ _ z)

end StarMasks.Single
#print axioms StarMasks.Single.lower
