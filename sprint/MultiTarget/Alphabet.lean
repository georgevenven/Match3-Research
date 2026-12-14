import Directed
/-!
No spacing or uniformity is assumed of the real numbers in the alphabet.
A nonzero coefficient on an irrelevant symbol would allow a single scalar
response to encode two independent multiplicities.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Finset
variable {n L d : ℕ} {strict : Bool} {P : Response n L} {θ : Edge n → ℝ}

def mix (L : ℕ) (x y : Edge n) (p q : ℕ) : ListOf n L :=
  fun i => if i.val < p then some x else if i.val < p+q then some y else none

theorem read_mix (f : Edge n → ℝ) (x y : Edge n) {p q : ℕ} (hp : p+q ≤ L+1) :
    readSum f (mix L x y p q) = p * f x + q * f y := by
  let g (i : ℕ) :=
    (if i < p then some x else if i < p+q then some y else none).elim 0 f
  change (∑ i : Fin (L+1), g i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have h₁ : ∑ i ∈ range p, g i = p * f x := by
    rw [sum_congr rfl (g := fun _ => f x) (fun i hi => by simp [g,mem_range.mp hi])]
    simp
  have h₂ : ∑ i ∈ range q, g (p+i) = q * f y := by
    rw [sum_congr rfl (g := fun _ => f y) (fun i hi => by simp [g,mem_range.mp hi])]
    simp
  have h₃ : ∑ i ∈ range (L+1-(p+q)), g (p+q+i) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [g,show ¬p+q+i < p by omega]
  rw [← Nat.add_sub_of_le hp, sum_range_add, h₃, add_zero, sum_range_add,h₁,h₂]

abbrev Counts2 (L : ℕ) := Fin (L/2+1) × Fin (L/2+1)

theorem order_code {u v : ℝ} (h : L*|v| < u)
    (a b : Counts2 L) (ha : a.1 < b.1) :
    a.1.val * u + a.2.val * v < b.1.val * u + b.2.val * v := by
  have hu : 0 < u := lt_of_le_of_lt (by positivity) h
  have hf : (a.1.val:ℝ)+1 ≤ b.1.val := by exact_mod_cast (show a.1.val+1 ≤ b.1.val from ha)
  have hc := mul_le_mul_of_nonneg_right hf hu.le
  have hp : |(a.2.val:ℝ) - b.2.val| ≤ L := by
    apply abs_sub_le_iff.mpr
    have ha' : (a.2.val:ℝ) ≤ L := by exact_mod_cast (show a.2.val ≤ L by omega)
    have hb' : (b.2.val:ℝ) ≤ L := by exact_mod_cast (show b.2.val ≤ L by omega)
    exact ⟨(sub_le_self _ (by positivity)).trans ha',(sub_le_self _ (by positivity)).trans hb'⟩
  have hq : ((a.2.val:ℝ) - b.2.val) * v < u := by
    apply lt_of_le_of_lt _ h
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  linarith only [hc,hq]

theorem code_injective {u v : ℝ} (h : L * |v| < u) (hv : v ≠ 0) :
    Function.Injective (fun a : Counts2 L => a.1.val * u + a.2.val * v) := by
  intro a b e
  rcases lt_trichotomy a.1 b.1 with h₁|h₁|h₁
  · exact (ne_of_lt (order_code h a b h₁) e).elim
  · dsimp only at e
    rw [h₁] at e
    have hh : (a.2.val:ℝ) = b.2.val := mul_right_cancel₀ hv (add_left_cancel e)
    exact Prod.ext h₁ (Fin.ext (by exact_mod_cast hh))
  · exact (ne_of_lt (order_code h b a h₁) e.symm).elim

/-- The alphabet can depend on both the full left list and the output address. -/
def Few (P : Response n L) : Prop :=
  ∀ X z, ∃ V : Finset ℝ, V.card < (L/2+1)^2 ∧ ∀ Y, P X Y z ∈ V

def AffineRight (P : Response n L) (K : Coef n L) :=
  ∀ X z, ∃ b : ℝ, ∀ Y, P X Y z = b + addRight K X Y z

variable {K : Coef n L} {X : ListOf n L} {a y z : Edge n}

theorem AffineRight.distinct (hr : AffineRight P K) (hf : Few P)
    (hd : L * |K X y z| < K X a z) : K X y z = 0 := by
  by_contra he
  obtain ⟨b,hb⟩ := hr X z
  obtain ⟨V,hv,hV⟩ := hf X z
  let code (w : Counts2 L) := b + (w.1.val * K X a z + w.2.val * K X y z)
  have good (w : Counts2 L) : code w ∈ V := by
    have h := hV (mix L a y w.1.val w.2.val)
    rw [hb,addRight,read_mix _ _ _ (by omega)] at h
    exact h
  let f (w : Counts2 L) : V := ⟨code w, good w⟩
  have hi : Function.Injective f := by
    intro w w' h
    have : code w = code w' := congrArg Subtype.val h
    exact code_injective hd he (add_left_cancel this)
  have hw := Fintype.card_le_of_injective f hi
  simp only [Counts2,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,← sq] at hw
  exact (not_lt_of_ge hw) hv

theorem Solves.active (h : Solves P d strict θ) (hr : AffineRight P K) (hn : 3 ≤ n)
    (ha : owns X a z) : 0 < K X a z := by
  obtain ⟨b,hb⟩ := hr X z
  have ht := (h X (repeated L a 1) z).mpr ((with_one hn X z a).mpr ha)
  have h₀ : ¬decision d strict X (repeated L a 0) z := by
    rw [by_item hn]; simp [repeated]
  have hl := le_of_not_gt (mt (h _ _ _).mp h₀)
  rw [hb,addRight,read_one] at ht
  rw [hb,addRight,read_empty] at hl
  linarith only [ht,hl]

theorem Solves.separate (h : Solves P d strict θ) (hr : AffineRight P K) (hn : 3 ≤ n)
    (ha : owns X a z) (hy : ¬owns X y z) : L * |K X y z| < K X a z := by
  obtain ⟨b,hb⟩ := hr X z
  have h₀ : ¬decision d strict X (repeated L y 0) z := by
    rw [by_item hn]; simp [repeated]
  have h₁ : ¬decision d strict X (repeated L y (L+1)) z := by
    have hi (i : Fin (L+1)) : i.val ≤ L := Nat.le_of_lt_succ i.isLt
    rw [by_item hn]
    simp [repeated,hi,hy]
  have hl := le_of_not_gt (mt (h _ _ _).mp h₀)
  have hu := le_of_not_gt (mt (h _ _ _).mp h₁)
  have ht := (h X (repeated L a 1) z).mpr ((with_one hn X z a).mpr ha)
  have hs := (h X (tray L a (some y)) z).mpr ((with_tray hn X hy a (Or.inr rfl)).mpr ha)
  rw [hb,addRight,read_one] at ht
  rw [hb,addRight,read_empty] at hl
  rw [hb,addRight,read_full] at hu
  rw [hb,addRight,read_tray,Option.elim_some] at hs
  rcases le_total 0 (K X y z) with he|he
  · rw [abs_of_nonneg he]; linarith only [he,ht,hu]
  · rw [abs_of_nonpos he]; linarith only [hs,hl]

theorem Solves.vanish (h : Solves P d strict θ) (hr : AffineRight P K) (hf : Few P)
    (hn : 3 ≤ n) (ha : owns X a z) (hy : ¬owns X y z) : K X y z = 0 :=
  hr.distinct hf (h.separate hr hn ha hy)

end MultiTarget.Signed
#print axioms MultiTarget.Signed.code_injective
#print axioms MultiTarget.Signed.Solves.vanish
