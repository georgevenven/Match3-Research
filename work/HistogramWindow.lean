import GridAttain

/-! The one-layer calculation also has a minimax law over a whole
interval [A,Z], with no advice about D inside the interval. -/
noncomputable section
namespace HistogramWindow
open Finset HistogramGap Multiplicity CountOracle
open scoped Classical
variable {M N A Z D p : ℕ}

def peak (N M A Z : ℕ) := min (min Z (M+N-2*A)) ((M+N)/3)
def budget (N M A Z : ℕ) := min (min Z (M+N-2*A)) ((M+N+1)/3)

theorem maximum (ha : A ≤ Z) (hn : Z ≤ N) (hm : Z ≤ M) :
    (∃ D, A ≤ D ∧ D ≤ Z ∧ size N M D = peak N M A Z) ∧
      ∀ D, A ≤ D → D ≤ Z → size N M D ≤ peak N M A Z := by
  unfold peak size
  refine ⟨⟨max A (min Z ((M+N)/3)),by omega,by omega,by omega⟩,?_⟩
  intros; omega

theorem within (N M A Z : ℕ) :
    peak N M A Z ≤ budget N M A Z ∧ budget N M A Z ≤ peak N M A Z + 1 := by
  unfold peak budget
  omega

theorem singleton (hn : D ≤ N) (hm : D ≤ M) :
    budget N M D D = size N M D := by
  unfold size budget
  omega

def allowed (M A Z : ℕ) (x : Fin N → ℕ) :=
  (∀ i, x i < M) ∧ A ≤ #(support x) ∧ #(support x) ≤ Z

theorem bound (x y : Fin N → ℕ) (hx : allowed M A Z x) (hy : allowed M A Z y) :
    #((range M).filter fun z => mult x z ≠ mult y z) ≤ 2*budget N M A Z := by
  let s := (range M).filter fun z => mult x z ≠ mult y z
  have hu : s ⊆ support x ∪ support y := by
    intro z hz
    have := (mem_filter.mp hz).2
    rw [mem_union,mem_iff,mem_iff]
    omega
  have hv : s ⊆ defects M x ∪ defects M y := by
    intro z hz
    obtain ⟨hz,hne⟩ := mem_filter.mp hz
    simp only [mem_union,defects,mem_filter,hz,true_and]
    omega
  obtain ⟨hx,hl,hr⟩ := hx
  obtain ⟨hy,hl',hr'⟩ := hy
  have he := (card_le_card hu).trans (card_union_le ..)
  have hf := (card_le_card hv).trans (card_union_le ..)
  have hx' := defects_le x hx
  have hy' := defects_le y hy
  have cap (u : Fin N → ℕ) (h : ∀ i, u i < M) : #(support u) ≤ N ∧ #(support u) ≤ M := by
    constructor
    · simpa using card_image_le (s:=univ) (f:=u)
    · simpa using card_le_card (in_range u h)
  have := cap x hx
  have := cap y hy
  change #s ≤ 2 * budget N M A Z
  unfold budget
  omega

def select (N M A Z p : ℕ) (u : Fin (2*budget N M A Z) → ZMod p) : Fin N → ℕ :=
  if h : ∃ y : Fin N → ℕ, allowed M A Z y ∧ PaletteMoments.samples p (budget N M A Z) y = u then
    Classical.choose h
  else fun _ => 0

def read (N M A Z p : ℕ) (d : Bool) (r : PaletteLayer.Reply (budget N M A Z)) :=
  let y := select N M A Z p (PaletteLayer.sums N p r)
  ∑ b ∈ support y, ∑ c ∈ support y,
    ValuePairs.weight d M (PaletteLayer.token r) b c (mult y b) (mult y c)

theorem unique [Fact p.Prime] (hn : N < p) (hm : M ≤ p)
    (x : Fin N → ℕ) (hx : allowed M A Z x) :
    let y := select N M A Z p (PaletteMoments.samples p (budget N M A Z) x)
    support y = support x ∧ mult y = mult x := by
  let m := PaletteMoments.samples p (budget N M A Z) x
  have he : ∃ y : Fin N → ℕ, allowed M A Z y ∧ PaletteMoments.samples p (budget N M A Z) y = m :=
    ⟨x,hx,rfl⟩
  obtain ⟨hy,hy'⟩ := Classical.choose_spec he
  have h := HistogramGap.recover hn hm _ x hy.1 hx.1 (bound _ _ hy hx) hy'
  have hs : support (Classical.choose he) = support x := by ext a; rw [mem_iff,mem_iff,h]
  dsimp only [select]
  rw [dif_pos he]
  exact ⟨hs,h⟩

end HistogramWindow
