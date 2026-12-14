import Bag

/-!
Arbitrary functions of either complete side are allowed. The mixed difference
on a rectangle cancels those functions. Two labelings of the corners cancel
the terms involving a single background. This is an exact sign argument.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags
variable {n L d : ℕ} {strict : Bool} {T : Signals n}

abbrev Response (n L : ℕ) := ListOf n L → ListOf n L → Edge n → ℝ

def cycle (P : Response n L) (X X' Y Y' : ListOf n L) (z : Edge n) :=
  P X Y z + P X' Y' z - P X Y' z - P X' Y z

def Mixed (P : Response n L) (T : Signals n) : Prop :=
  ∀ X X' Y Y' z, cycle P X X' Y Y' z = cycle (score T) X X' Y Y' z

theorem with_sides (T : Signals n) (f g : ListOf n L → Edge n → ℝ) :
    Mixed (fun X Y z => score T X Y z + f X z + g Y z) T := by
  intro X X' Y Y' z
  unfold cycle
  ring

def Solves (P : Response n L) (d : ℕ) (strict : Bool) (θ : Edge n → ℝ) : Prop :=
  ∀ X Y z, θ z < P X Y z ↔ decision d strict X Y z

variable {P : Response n L} {θ : Edge n → ℝ}

theorem Solves.positive (h : Solves P d strict θ) {X X' Y Y' : ListOf n L} {z : Edge n}
    (a : decision d strict X Y z) (b : decision d strict X' Y' z)
    (c : ¬ decision d strict X Y' z) (e : ¬ decision d strict X' Y z) :
    0 < cycle P X X' Y Y' z := by
  have ha := (h X Y z).mpr a
  have hb := (h X' Y' z).mpr b
  have hc := le_of_not_gt (mt (h X Y' z).mp c)
  have he := le_of_not_gt (mt (h X' Y z).mp e)
  unfold cycle
  linarith only [ha,hb,hc,he]

def gap (T : Signals n) (z : Edge n) (k l : Fin n) : ℝ :=
  T (z.2,k) (k,z.1) z + T (z.2,l) (l,z.1) z -
  T (z.2,k) (l,z.1) z - T (z.2,l) (k,z.1) z

def corners (T : Signals n) (z : Edge n) (k l : Fin n) (L : ℕ)
    (p p' q q' : Option (Edge n)) : ℝ :=
  cycle (score T) (tray L (z.2,k) p) (tray L (z.2,l) p')
                  (tray L (k,z.1) q) (tray L (l,z.1) q') z

def Fresh (x y : Edge n) (k : Fin n) := k ≠ x.2 ∧ k ≠ y.1

theorem Solves.corner (h : Solves P d strict θ) (hm : Mixed P T) (hn : 3 ≤ n)
    {x y z : Edge n} (bad : ¬good x y z) {k l : Fin n}
    (hk : Fresh x y k) (hl : Fresh x y l) (hne : k ≠ l)
    {p p' q q' : Option (Edge n)}
    (a : p = none ∨ p = some x) (a' : p' = none ∨ p' = some x)
    (b : q = none ∨ q = some y) (b' : q' = none ∨ q' = some y) :
    0 < corners T z k l L p p' q q' := by
  unfold corners
  rw [← hm]
  exact h.positive
    ((tray_iff hn bad a b hk.2 hk.1 strict).mpr rfl)
    ((tray_iff hn bad a' b' hl.2 hl.1 strict).mpr rfl)
    (mt (tray_iff hn bad a b' hk.2 hl.1 strict).mp hne)
    (mt (tray_iff hn bad a' b hl.2 hk.1 strict).mp (Ne.symm hne))

theorem balance (T : Signals n) (z : Edge n) (k l : Fin n) (L : ℕ)
    (p p' q q' : Option (Edge n)) :
    corners T z k l L p p' q q' + corners T z l k L p p' q q' =
    2 * (gap T z k l + (L:ℝ)^2 *
      (cell T p q z + cell T p' q' z - cell T p q' z - cell T p' q z)) := by
  simp only [corners,cycle,tray_score,gap]
  ring

theorem Solves.offset (h : Solves P d strict θ) (hm : Mixed P T) (hn : 3 ≤ n)
    {x y z : Edge n} (bad : ¬good x y z) {k l : Fin n}
    (hk : Fresh x y k) (hl : Fresh x y l) (hne : k ≠ l)
    {p p' q q' : Option (Edge n)}
    (a : p = none ∨ p = some x) (a' : p' = none ∨ p' = some x)
    (b : q = none ∨ q = some y) (b' : q' = none ∨ q' = some y) :
    0 < gap T z k l + (L:ℝ)^2 *
      (cell T p q z + cell T p' q' z - cell T p q' z - cell T p' q z) := by
  have he := add_pos (h.corner hm hn bad hk hl hne a a' b b')
    (h.corner hm hn bad hl hk hne.symm a a' b b')
  rw [balance] at he
  exact pos_of_mul_pos_right he (by norm_num)

theorem Solves.suppress (h : Solves P d strict θ) (hm : Mixed P T) (hn : 3 ≤ n)
    {x y z : Edge n} (bad : ¬good x y z) {k l : Fin n}
    (hk : Fresh x y k) (hl : Fresh x y l) (hne : k ≠ l) :
    (L:ℝ)^2 * |T x y z| < gap T z k l := by
  have h₁ := h.offset hm hn bad hk hl hne
    (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have h₂ := h.offset hm hn bad hk hl hne
    (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  simp only [cell, Option.elim_none, Option.elim_some] at h₁ h₂
  rcases le_total 0 (T x y z) with hx|hx
  · rw [abs_of_nonneg hx]; linarith only [h₂]
  · rw [abs_of_nonpos hx]; linarith only [h₁]

theorem Solves.gap_pos (h : Solves P d strict θ) (hm : Mixed P T) (hn : 3 ≤ n)
    (z : Edge n) {k l : Fin n} (hne : k ≠ l) : 0 < gap T z k l := by
  let A := fun i : Fin n => repeated L (z.2,i) 1
  let B := fun i : Fin n => repeated L (i,z.1) 1
  have eq (i j : Fin n) : decision d strict (A i) (B j) z ↔ i = j := by
    rw [repeated_decision hn _ _ _ _ (by omega)]
    simp [good]
  have he := h.positive ((eq k k).mpr rfl) ((eq l l).mpr rfl)
    (mt (eq k l).mp hne) (mt (eq l k).mp hne.symm)
  rw [hm] at he
  simpa only [cycle,A,B,one_score,gap] using he

end MultiTarget.Signed
#print axioms MultiTarget.Signed.Solves.suppress
#print axioms MultiTarget.Signed.Solves.gap_pos
