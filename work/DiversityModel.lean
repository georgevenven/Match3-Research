import DiversityScale

/-! The exact diversity envelope is realized by the existing
position-free network, including both rounding modes and both policies. -/
noncomputable section
namespace DiversityModel
open Diversity DiversityBand CubeModel FourierLayer PortMatrix CountStage CountOracle
  Finset Multiplicity
variable {N M A Z D B : ℕ} [NeZero N] [NeZero M]

def ModelOK (N M B : ℕ) [NeZero M] (d : Bool) (mode : Mode) :=
  Certificate N M B (bitsFor N M) mode d (network d N M B)

def Counts (N M B : ℕ) [NeZero M] (d : Bool) (mode : Mode) (x : Fin N → ℕ) :=
  PosFree.output (prim (bitsFor N M) mode) (network d N M B) x = spec (policy d) M x

theorem band (mode : Mode) (d : Bool) (ha : 0 < A) (haz : A ≤ Z) :
    let B := slots M A Z
    ModelOK N M B d mode ∧ ∀ x : Fin N → ℕ, (∀ i, x i < M) →
      A ≤ #(support x) → #(support x) ≤ Z → Counts N M B d mode x := by
  have hb : slots M A Z ≤ M := (min_le_left ..).trans (cap _ _)
  have hc := certified (N:=N) mode d hb
  exact ⟨hc,fun x hx hl hu => hc.exact x hx (((iff_all ha haz).mpr le_rfl) _ hl hu)⟩

theorem pointwise (mode : Mode) (d : Bool) (hd : 0 < D) :
    let B := ⌈DiversityScale.scale M D⌉₊
    ModelOK N M B d mode ∧ ∀ x : Fin N → ℕ, (∀ i, x i < M) →
      #(support x) = D → Counts N M B d mode x := by
  rw [← DiversityScale.local_eq _ hd,← point M hd]
  have hc := band (N:=N) (M:=M) mode d hd le_rfl
  exact ⟨hc.1,fun x hx he => hc.2 x hx he.ge he.le⟩

theorem worst (mode : Mode) (d : Bool) :
    let B := uniform N M
    ModelOK N M B d mode ∧ ∀ x : Fin N → ℕ, (∀ i, x i < M) → Counts N M B d mode x := by
  have hc := certified (N:=N) mode d (cap N M)
  refine ⟨hc,fun x hx => hc.exact x hx ?_⟩
  have hs : 0 < #(support x) := card_pos.mpr ⟨x 0,BlockIndex.mem x 0⟩
  exact (local_le hs).mp (local_uniform hs (RankInit.size_le x))

theorem necessary (N M B : ℕ) [NeZero N] [NeZero M] :
    (∀ x : Fin N → ℕ, (∀ i, x i < M) → CubeChain.Fits M B x) ↔ uniform N M ≤ B := by
  rw [← minimax (NeZero.pos _) (NeZero.pos _)]
  constructor
  · intro h D hD hd
    obtain ⟨x,hx,he⟩ := attainable hD (le_min_iff.mp hd).1 (le_min_iff.mp hd).2
    simpa only [CubeChain.Fits,he] using h x hx
  · intro h x hx
    have hm : support x ⊆ range M := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (hx i)
    have hb : #(support x) ≤ M := by simpa using card_le_card hm
    exact h _ (card_pos.mpr ⟨x 0,BlockIndex.mem x 0⟩) (le_min (RankInit.size_le x) hb)

def price (N M B : ℕ) := PortCompiler.width (bitsFor N M) B * precision (bitsFor N M) *
  PortCompiler.numHeads (bitsFor N M) * 5

omit [NeZero N] in
theorem price_eq (d : Bool) :
    PosFree.cost (network d N M B) (precision (bitsFor N M)) = price N M B := by
  rw [network,PortCompiler.cost,CubeChain.depth_net]
  rfl

omit [NeZero N] [NeZero M] in
theorem price_le (N M B : ℕ) : price N M B ≤ bound (bitsFor N M) B :=
  budget (parameters N M).1 _

end DiversityModel
