import Hinge

/-!
A full finite covering lemma for the logarithm table. Long intervals
which contain a threshold can be concatenated into a chain. Coloring
by longest chain length makes each color suitable for every threshold.
-/
noncomputable section
namespace SharedHinge
open Finset
open scoped Classical
variable {X Y : Type} {s : Y → ℝ} {t : X → ℝ} {w lo ε : ℝ} {k p r : ℕ}

/-- Ordered long intervals, each containing one chosen threshold. -/
def Chain (s : Y → ℝ) (t : X → ℝ) (w : ℝ) (k : ℕ) (lo : ℝ) : Prop :=
  ∃ (a b : Fin k → Y) (u : Fin k → X),
    (∀ i, lo ≤ s (a i) ∧ w < s (b i) - s (a i) ∧
      s (a i) < t (u i) ∧ t (u i) < s (b i)) ∧
    (∀ i j, i < j → s (b i) ≤ s (a j))

theorem empty_chain (s : Y → ℝ) (t : X → ℝ) (w lo : ℝ) : Chain s t w 0 lo :=
  ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Chain.prepend {y z : Y} {x : X} (h : Chain s t w k (s z))
    (hwide : w < s z - s y) (hl : s y < t x) (hr : t x < s z) :
    Chain s t w (k+1) (s y) := by
  obtain ⟨a,b,u,hi,hij⟩ := h
  refine ⟨Fin.cons y a,Fin.cons z b,Fin.cons x u,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro (le_refl (s y)) (And.intro hwide (And.intro hl hr))
    | succ j =>
      simpa only [Fin.cons_succ] using And.intro
        ((hl.trans hr).le.trans (hi j).1) (hi j).2
  · intro i j hlt
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero _) hlt)
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa using (hi j).1
      | succ i => simpa using hij i j (Fin.succ_lt_succ_iff.mp hlt)

theorem chain_rank (he : 0 ≤ ε) (hw : 4*(p:ℝ)*(ε+1) ≤ w)
    (U : X → Fin r → ℝ) (V : Fin r → Y → ℝ)
    (h : ∀ x y, |(∑ l, U x l * V l y) - Real.log (Real.exp (s y) + Real.exp (t x))| ≤ ε)
    (hc : Chain s t w (2*p) lo) : p ≤ r := by
  obtain ⟨a,b,u,hi,hij⟩ := hc
  let left := fun i : Fin p => (⟨2*i.val,by omega⟩ : Fin (2*p))
  let right := fun i : Fin p => (⟨2*i.val+1,by omega⟩ : Fin (2*p))
  apply logsum_rank (fun j => s (a (right j))) (fun j => s (b (right j)))
    (fun i => t (u (left i))) he (fun j => hw.trans_lt (hi (right j)).2.1)
    _ _ (fun i => U (u (left i))) (fun l j => V l (a (right j))) (fun l j => V l (b (right j)))
    (fun _ _ => h _ _) (fun _ _ => h _ _)
  · intro i j hle
    exact (hi (left i)).2.2.2.le.trans (hij _ _ (by change 2 * i.val < 2 * j.val + 1; omega))
  · intro i j hlt
    exact (hij _ _ (by change 2 * j.val + 1 < 2 * i.val; omega)).trans (hi (left i)).2.2.1.le

theorem coloring_of_no_chain (hn : ∀ lo, ¬Chain s t w k lo) :
    ∃ c : Y → Fin k, ∀ y z, c y = c z → ∀ x,
      s y < t x → t x < s z → s z - s y ≤ w := by
  let A := fun y => (Iic k).filter fun j => Chain s t w j (s y)
  have hne (y : Y) : (A y).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _),empty_chain _ _ _ _⟩⟩
  let q := fun y => (A y).max' (hne y)
  have hq (y : Y) : q y ≤ k ∧ Chain s t w (q y) (s y) := by
    have h := mem_filter.mp (show q y ∈ A y from max'_mem _ _)
    exact ⟨mem_Iic.mp h.1,h.2⟩
  have hlt (y : Y) : q y < k := by
    apply lt_of_le_of_ne (hq y).1
    intro heq
    exact hn (s y) (heq ▸ (hq y).2)
  refine ⟨fun y => ⟨q y,hlt y⟩,?_⟩
  intro y z heq x hl hr
  have hsame : q y = q z := congrArg Fin.val heq
  by_contra! hwide
  have hmem : q z + 1 ∈ A y :=
    mem_filter.mpr ⟨mem_Iic.mpr (hlt z),(hq z).2.prepend hwide hl hr⟩
  have hle : q z + 1 ≤ q y := le_max' _ _ hmem
  omega

/-- On each color and for each receiver, an interval crossing the receiver's
threshold has bounded logarithmic length. The color is independent of x. -/
theorem logsum_cover (he : 0 ≤ ε)
    (U : X → Fin r → ℝ) (V : Fin r → Y → ℝ)
    (h : ∀ x y, |(∑ l, U x l * V l y) - Real.log (Real.exp (s y) + Real.exp (t x))| ≤ ε) :
    ∃ c : Y → Fin (2*(r+1)), ∀ y z, c y = c z → ∀ x,
      s y < t x → t x < s z → s z - s y ≤ 4*((r+1:ℕ):ℝ)*(ε+1) := by
  apply coloring_of_no_chain
  intro lo hc
  exact (Nat.not_succ_le_self r) (chain_rank he le_rfl U V h hc)

/-- A convenient form separating zeros as a final additional color. -/
theorem positive_cover {z : Y → ℝ} {δ : X → ℝ} (hz : ∀ y, 0 ≤ z y)
    (hd : ∀ x, 0 < δ x) (he : 0 ≤ ε)
    (U : X → Fin r → ℝ) (V : Fin r → Y → ℝ)
    (h : ∀ x y, |(∑ l, U x l * V l y) - Real.log (z y + δ x)| ≤ ε) :
    ∃ c : Y → Option (Fin (2*(r+1))),
      (∀ y, c y = none ↔ z y = 0) ∧
      ∀ i x, (∀ y, c y = i → z y ≤ δ x) ∨ (∀ y, c y = i → δ x ≤ z y) ∨
        (∀ y w, c y = i → c w = i →
          Real.log (z w) - Real.log (z y) ≤ 4*((r+1:ℕ):ℝ)*(ε+1)) := by
  let J := {y // 0 < z y}
  have ht : ∀ x (y : J), |(∑ l, U x l * V l y.val) -
      Real.log (Real.exp (Real.log (z y.val)) + Real.exp (Real.log (δ x)))| ≤ ε := by
    intro x y
    rw [Real.exp_log y.property, Real.exp_log (hd x)]
    exact h x _
  obtain ⟨c,hc⟩ := logsum_cover (s := fun y : J => Real.log (z y.val))
    (t := fun x => Real.log (δ x)) he U (fun l y => V l y.val) ht
  let C := fun y => if h : 0 < z y then some (c ⟨y,h⟩) else none
  have hC (y : Y) : C y = none ↔ z y = 0 := by
    unfold C
    split
    · rename_i hpos
      simp [hpos.ne']
    · rename_i hn
      exact iff_of_true rfl (le_antisymm (le_of_not_gt hn) (hz y))
  refine ⟨C,hC,?_⟩
  intro i x
  by_cases hl : ∀ y, C y = i → z y ≤ δ x
  · exact Or.inl hl
  by_cases hr : ∀ y, C y = i → δ x ≤ z y
  · exact Or.inr (Or.inl hr)
  push Not at hl hr
  obtain ⟨b,hb,hb'⟩ := hl
  obtain ⟨a,ha,ha'⟩ := hr
  have hbi := (hd x).trans hb'
  have hi : i ≠ none := fun eq => hbi.ne' ((hC b).mp (hb.trans eq))
  have pos {y} (hy : C y = i) : 0 < z y :=
    lt_of_le_of_ne (hz _) (fun heq => hi (hy.symm.trans ((hC y).mpr heq.symm)))
  have same {y w} (hy : C y = i) (hw : C w = i) :
      c ⟨y,pos hy⟩ = c ⟨w,pos hw⟩ := by
    have eq := hy.trans hw.symm
    simpa only [C,dif_pos (pos hy),dif_pos (pos hw),Option.some.injEq] using eq
  right
  right
  intro y w hy hw
  let l := if z y < δ x then y else a
  let u := if δ x < z w then w else b
  have ll : C l = i ∧ z l < δ x ∧ z l ≤ z y := by
    unfold l
    split
    · exact ⟨hy,by assumption,le_rfl⟩
    · rename_i hn
      exact ⟨ha,ha',ha'.le.trans (le_of_not_gt hn)⟩
  have uu : C u = i ∧ δ x < z u ∧ z w ≤ z u := by
    unfold u
    split
    · exact ⟨hw,by assumption,le_rfl⟩
    · rename_i hn
      exact ⟨hb,hb',(le_of_not_gt hn).trans hb'.le⟩
  have h0 := hc _ _ (same ll.1 uu.1) x
    (Real.log_lt_log (pos ll.1) ll.2.1) (Real.log_lt_log (hd _) uu.2.1)
  exact le_trans (sub_le_sub (Real.log_le_log (pos hw) uu.2.2)
    (Real.log_le_log (pos ll.1) ll.2.2)) h0

#print axioms SharedHinge.empty_chain
#print axioms SharedHinge.Chain.prepend
#print axioms SharedHinge.chain_rank
#print axioms SharedHinge.coloring_of_no_chain
#print axioms SharedHinge.logsum_cover
#print axioms SharedHinge.positive_cover
end SharedHinge
