import HistogramGap
import ValuePairs

/-! The pointwise decoder chooses a representative with exactly the
observed moments. Every choice has the same histogram. -/
noncomputable section
namespace HistogramRead
open Finset Multiplicity HistogramGap CountOracle FourierLayer
open scoped Classical
variable {N M D p L : ℕ}

def select (N M D p : ℕ) (m : Fin (2*size N M D) → ZMod p) : Fin N → ℕ :=
  if h : ∃ y : Fin N → ℕ, (∀ j, y j < M) ∧ #(support y) = D ∧
      PaletteMoments.samples p (size N M D) y = m then
    Classical.choose h
  else fun _ => 0

def get (d : Bool) (N M D p : ℕ) (r : PaletteLayer.Reply (size N M D)) :=
  let y := select N M D p (PaletteLayer.sums N p r)
  ∑ b ∈ support y, ∑ c ∈ support y,
    ValuePairs.weight d M (PaletteLayer.token r) b c (mult y b) (mult y c)

theorem same [Fact p.Prime] (hn : N < p) (hm : M ≤ p)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hd : #(support x) = D) :
    let y := select N M D p (PaletteMoments.samples p (size N M D) x)
    support y = support x ∧ mult y = mult x := by
  let m := PaletteMoments.samples p (size N M D) x
  have he : ∃ y : Fin N → ℕ, (∀ j, y j < M) ∧ #(support y) = D ∧
      PaletteMoments.samples p (size N M D) y = m := ⟨x,hx,hd,rfl⟩
  obtain ⟨hy,hd',hy'⟩ := Classical.choose_spec he
  have h := HistogramGap.unique hn hm _ x hy hx hd' hd hy'
  have hs : support (Classical.choose he) = support x := by ext a; rw [mem_iff,mem_iff,h]
  dsimp only [select]
  rw [dif_pos he]
  exact ⟨hs,h⟩

theorem correct [Fact p.Prime] (mode : Mode) (d : Bool)
    (hn : N < p) (hm : M ≤ p) (hl : 2 ≤ L) (hp : p ≤ 2^L)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hd : #(support x) = D) (i : Fin N) :
    get d N M D p (PaletteLayer.run mode L p (size N M D) x x i) = spec (policy d) M x i := by
  obtain ⟨ht,hs⟩ := PaletteLayer.correct mode hl (hn.le.trans hp) hp (size N M D) x x
    (fun j => (hx j).le.trans (hm.trans hp)) i
  obtain ⟨he,hv⟩ := same hn hm x hx hd
  simp only [get,ht,hs,he,hv]
  exact ValuePairs.counts d M x i

end HistogramRead
