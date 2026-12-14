import Loops

/-!
A decision rule for nonnegative real masses needs no calibration of the
score. For any continuous such rule the rejected inputs lie at threshold.
Only a local lower bound on the positive signal is used on true entries.
-/
noncomputable section
namespace MultiTarget
open Filter Topology Set BatchTags
open scoped Classical
variable {A B : Type} {n : ℕ}

theorem right_slope {f : ℝ → ℝ} {m c ε : ℝ}
    (hd : HasDerivAt f m 0) (he : 0 < ε)
    (h : ∀ t ∈ Ioc 0 ε, c*t ≤ f t - f 0) : c ≤ m := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT he] with t ht
  rw [smul_eq_mul,zero_add,← div_eq_inv_mul]
  exact (le_div_iff₀ ht.1).mpr (h t ht)

theorem zero_slope {f : ℝ → ℝ} {m v ε : ℝ}
    (hd : HasDerivAt f m 0) (he : 0 < ε)
    (h : ∀ t ∈ Icc 0 ε, f t = v) : m = 0 := by
  have h₀ : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,he.le⟩
  exact (uniqueDiffOn_Icc he 0 h₀).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivAt_const (0:ℝ) v).hasDerivWithinAt.congr_of_mem h h₀)

theorem Probe.quiet (p : Probe A B) (a : A) (b : B) {v ε : ℝ} (he : 0 < ε)
    (h : ∀ t ∈ Icc 0 ε, ∀ u ∈ Icc 0 ε, p.run a b t u = v) : p.xy a b = 0 := by
  apply zero_slope (p.mixed a b) (v := 0) he
  exact fun u hu => zero_slope (p.along_x a b u) he (fun t ht => h t ht u hu)

theorem Probe.lower (p : Probe A B) (a : A) (b : B) {v c ε : ℝ} (he : 0 < ε)
    (hx : ∀ t ∈ Icc 0 ε, p.run a b t 0 = v)
    (hy : ∀ u ∈ Icc 0 ε, p.run a b 0 u = v)
    (hit : ∀ t ∈ Ioc 0 ε, ∀ u ∈ Ioc 0 ε, v + c*t*u ≤ p.run a b t u) :
    c ≤ p.xy a b := by
  apply right_slope (p.mixed a b) he
  intro u hu
  rw [zero_slope (p.along_x a b 0) he hx,sub_zero]
  apply right_slope (p.along_x a b u) he
  intro t ht
  rw [hy u ⟨hu.1.le,hu.2⟩]
  linarith only [hit t ht u hu]

abbrev Mass (n : ℕ) := Edge n → ℝ
abbrev Assay (n : ℕ) := Mass n → Mass n → Edge n → ℝ

def light (x : Edge n) (t : ℝ) : Mass n := fun e => if e = x then t else 0

def witness (X Y : Mass n) (z : Edge n) :=
  ∃ k : Fin n, 0 < X (z.2,k) ∧ 0 < Y (k,z.1)

def Law (F : Assay n) (θ : Edge n → ℝ) :=
  ∀ (X Y : Mass n), (∀ x, 0 ≤ X x) → (∀ y, 0 ≤ Y y) →
    ∀ z, θ z < F X Y z ↔ witness X Y z

def Samples (F : Assay n) (Y : Outputs n) : Prop :=
  ∀ a b z t u, (Y z).run a b t u = F (light a t) (light b u) z

def StrongAt (F : Assay n) (θ : Edge n → ℝ) (i j k : Fin n) : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ t ∈ Ioc 0 ε, ∀ u ∈ Ioc 0 ε,
    θ (j,i) + c*t*u ≤ F (light (i,k) t) (light (k,j) u) (j,i)

variable {F : Assay n} {θ : Edge n → ℝ} {Y : Outputs n}

theorem light_nonneg (x : Edge n) {t : ℝ} (ht : 0 ≤ t) : ∀ a, 0 ≤ light x t a := by
  intro a; unfold light; split
  · exact ht
  · exact le_rfl

theorem light_iff (x y z : Edge n) (t u : ℝ) :
    witness (light x t) (light y u) z ↔ 0 < t ∧ 0 < u ∧ good x y z := by
  constructor
  · rintro ⟨k,hx,hy⟩
    unfold light at hx hy
    split at hx <;> split at hy <;> try exact (lt_irrefl _ (by assumption)).elim
    rename_i ha hb
    rw [← ha,← hb]
    exact ⟨hx,hy,rfl,rfl,rfl⟩
  · rintro ⟨ht,hu,h₁,h₂,h₃⟩
    exact ⟨x.2,by simpa [light,h₃],by simpa [light,h₁,← h₂]⟩

/-- From any rejected input, adding a tiny positive mass everywhere gives a
positive input. Continuity forces the original score to equal its threshold. -/
theorem Law.pinned (h : Law F θ) (hc : Continuous (Function.uncurry F))
    {X Y : Mass n} (hx : ∀ x, 0 ≤ X x) (hy : ∀ y, 0 ≤ Y y)
    (z : Edge n) (bad : ¬witness X Y z) : F X Y z = θ z := by
  refine le_antisymm (le_of_not_gt (mt (h X Y hx hy z).mp bad)) ?_
  let A (t : ℝ) := fun x => X x + t
  let B (t : ℝ) := fun x => Y x + t
  have hp : Continuous (fun t : ℝ => (A t, B t)) :=
    (continuous_pi (fun _ => continuous_const.add continuous_id)).prodMk
      (continuous_pi (fun _ => continuous_const.add continuous_id))
  have hf : Continuous (fun t => F (A t) (B t) z) :=
    (continuous_apply z).comp (hc.comp hp)
  have ht : Tendsto (fun t => F (A t) (B t) z) (𝓝[>] 0) (𝓝 (F X Y z)) := by
    simpa only [A,B,add_zero] using hf.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have hh : 0 < t := ht
  have ha : ∀ x, 0 < A t x := fun x => add_pos_of_nonneg_of_pos (hx x) hh
  have hb : ∀ y, 0 < B t y := fun y => add_pos_of_nonneg_of_pos (hy y) hh
  exact ((h _ _ (fun x => (ha x).le) (fun y => (hb y).le) z).mpr
    ⟨z.1,ha _,hb _⟩).le

theorem Law.light (h : Law F θ) (hc : Continuous (Function.uncurry F))
    (x y z : Edge n) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (bad : ¬(0 < t ∧ 0 < u ∧ good x y z)) :
    F (light x t) (light y u) z = θ z :=
  h.pinned hc (light_nonneg x ht) (light_nonneg y hu) z (mt (light_iff x y z t u).mp bad)

theorem Law.quiet (h : Law F θ) (hc : Continuous (Function.uncurry F))
    (e : Samples F Y) : Quiet (mixedTensor Y) := by
  intro a b z hz
  apply (Y z).quiet a b (v := θ z) (ε := 1) zero_lt_one
  intro t ht u hu
  rw [e]
  exact h.light hc a b z ht.1 hu.1 (fun h => hz h.2.2)

theorem Law.live (h : Law F θ) (hc : Continuous (Function.uncurry F))
    (e : Samples F Y) {i j k : Fin n} (hs : StrongAt F θ i j k) :
    gains (mixedTensor Y) i j k ≠ 0 := by
  obtain ⟨c,ε,hc',he,hh⟩ := hs
  apply ne_of_gt
  apply lt_of_lt_of_le hc'
  apply (Y (j,i)).lower (i,k) (k,j) (v := θ (j,i)) he
  · intro t ht
    rw [e]
    exact h.light hc _ _ _ ht.1 le_rfl (by simp)
  · intro u hu
    rw [e]
    exact h.light hc _ _ _ le_rfl hu.1 (by simp)
  · intro t ht u hu
    rw [e]
    exact hh t ht u hu

end MultiTarget
#print axioms MultiTarget.Law.pinned
#print axioms MultiTarget.Law.quiet
#print axioms MultiTarget.Law.live
