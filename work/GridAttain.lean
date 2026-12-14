import GridMatrix

/-! The two-head histogram construction itself satisfies the internal
tick condition of the one-layer grid lower bounds. -/
noncomputable section
namespace GridAttain
open PortMatrix PortWord HistogramGap HistogramModel GridMatrix Finset PosFree CountOracle
variable {M N D L p K : ℕ} [NeZero N] [NeZero M] [NeZero p]

omit [NeZero N] [NeZero p] in
theorem score_nonpos (p L K u v : ℕ) (h : Bool) :
    PosFree.score (block id) h (row (wire L p K u)) (row (wire L p K v)) ≤ 0 := by
  rw [score_eq]
  simp only [dot,wire,PortGather.ports,ExactGather.dot,ite_true,ExactGather.score]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (sq_nonneg _)

omit [NeZero N] [NeZero M] in
theorem good (hl : 2 ≤ L) (hp : p ≤ 2^L) {x : ℕ} (hx : x ≤ 2^L)
    (h : Bool) : Good L (wire L p K x h) := by
  refine PortGather.bounded hl _ _ _ _ h (label_le hx h) (label_le hx h) ?_
  rintro (_|t) <;> cases h <;> simp only [payload]
  · exact Nat.zero_le _
  · exact hx
  · exact (ZMod.val_lt _).le.trans hp
  · exact Nat.zero_le _

theorem safe (hl : 2 ≤ L) (hp : p ≤ 2^L) (hm : M ≤ 2^L)
    (K D : ℕ) (read : PosFree.Row (F K) → ℕ) :
    GridMatrix.safe N M D (384*L) (base L) (row ∘ wire L p K) (block id) read := by
  apply GridMatrix.natural hl
  · exact fun z u h => score_nonpos p L K z.val u.val h
  · intro u h c
    exact (RectTrace.payload (wire L p K u.val) (good hl hp (u.val_lt.le.trans hm)) h c).2

theorem upper (N M D : ℕ) [NeZero N] [NeZero M] (d : Bool) :
    let L := CountStage.bitsFor N M
    let K := size N M D
    ∃ (e : ℕ → Row (F K)) (a : Block (F K) Bool) (read : Row (F K) → ℕ),
      let T : Model (F K) Bool := ⟨e,[a],read⟩
      GridMatrix.safe N M D (384*L) (base L) e a read ∧
      PosFree.cost T (768*L) = (4*K + 14)*(768*L)*2 ∧
      TraceWords.Fits (PortAlphabet.words L) (fixed (base L)) T N M ∧
      GridMatrix.correct N M D (base L) d T ∧
      ∀ (x : Fin N → ℕ), (∀ i, x i < M) → #(Multiplicity.support x) = D →
        PosFree.output (fixed (base L)) T x = spec (policy d) M x := by
  obtain ⟨q,hq,hb,_,hw,_,hc⟩ := HistogramModel.upper N M D d
  letI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨hs,ha⟩ := hc .fixed
  obtain ⟨hl,_,hm,_⟩ := CountStage.parameters N M
  refine ⟨_,_,_,safe hl hb hm (size N M D) D (HistogramRead.get d N M D q ∘ PortMatrix.take),
    hw,hs,?_,ha⟩
  intro x hx hd i
  exact (iff_of_eq (congrArg (fun y : Fin N → ℕ => 0 < y i) (ha x hx hd))).trans
    (CountGap.threshold d x i)

end GridAttain
