import PosFree

/-!
A single head per layer suffices to perform the mixed-bucket query.
The numerical interface "Detects" is explicit. The two matrix layers
do not have a residual, an index, or a free copy of the input.
-/

noncomputable section
namespace BucketNet

open PosFree SparseLayer Finset
open scoped Classical
abbrev F := Fin 6
abbrev C := Fin 4
abbrev Vec := Row F

def bit (p : Prop) : ℝ := if p then 1 else 0

structure Labels where
  key : ℕ → ℕ
  color : ℕ → C

variable {n : ℕ}

def Seen (L : Labels) (x : Fin n → ℕ) (i : Fin n) (c : C) : Prop :=
  ∃ j, L.key (x j) = L.key (x i) ∧ L.color (x j) = c

def Mixed (L : Labels) (x : Fin n → ℕ) (i : Fin n) : Prop :=
  Seen L x i 0 ∧ Seen L x i 1

def Answer (L : Labels) (x : Fin n → ℕ) (i : Fin n) : Prop :=
  Mixed L x i ∨ (Seen L x i 2 ∧ ∃ j, Mixed L x j)

def Detects (P : Primitive) (n : ℕ) (g τ : ℝ) : Prop :=
  ∀ (s : Fin n → ℝ) (a b : Fin n → Prop), (∃ j, a j) →
    (∀ j, a j → s j = 0) → (∀ j, ¬a j → s j ≤ -g) →
    (τ ≤ P.eval s (fun j => bit (b j)) ↔ ∃ j, a j ∧ b j)

def enc (L : Labels) (u : ℕ) : Vec :=
  ![1, (L.key u : ℝ), (L.key u : ℝ)^2,
    bit (L.color u = 0), bit (L.color u = 1), bit (L.color u = 2)]

def flags (m t : Prop) : Vec :=
  ![bit m, bit (¬m), bit (¬t ∧ ¬m), bit (¬t ∧ m), 0, 0]

def first (g τ : ℝ) : Block F Unit where
  Q _ := ![select 2 (-g), select 1 (2*g), select 0 (-g), 0, 0, 0]
  K _ := ![select 0 1, select 1 1, select 2 1, 0, 0, 0]
  V _ := ![select 3 1, select 4 1, select 5 1, 0, 0, 0]
  act y := flags (τ ≤ y 0 ∧ τ ≤ y 1) (τ ≤ y 2)

def last (g : ℝ) : Block F Unit where
  Q _ := ![select 2 (-g), select 3 (-g), 0, 0, 0, 0]
  K _ := ![select 0 1, select 1 1, 0, 0, 0, 0]
  V _ := ![select 0 1, 0, 0, 0, 0, 0]
  act y := y

def net (L : Labels) (g τ : ℝ) : Model F Unit where
  embed := enc L
  blocks := [first g τ, last g]
  read y := if τ ≤ y 0 then 1 else 0

theorem size (L : Labels) (g τ : ℝ) (p : ℕ) : cost (net L g τ) p = 12*p := by
  simp [cost, net, F]; ring

private theorem proj_zero (x : Vec) : project x (0 : Vec) = 0 :=
  project_zero x

private theorem six (f : F → ℝ) : (∑ i, f i) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp [F, Fin.sum_univ_succ]

theorem first_score (L : Labels) (g τ : ℝ) (x y : ℕ) :
    score (first g τ) () (enc L x) (enc L y) =
      -g * ((L.key x : ℝ) - (L.key y : ℝ))^2 := by
  rw [score, six]
  simp [first,enc,proj_zero]
  ring

theorem last_score (g : ℝ) (m t m' t' : Prop) :
    score (last g) () (flags m t) (flags m' t') =
      if t ∨ (m ↔ m') then 0 else -g := by
  rw [score, six]
  simp [last,flags,proj_zero]
  by_cases a : m <;> by_cases b : t <;> by_cases c : m' <;> simp [bit,a,b,c]

theorem first_gap (g : ℝ) (hg : 0 ≤ g) {x y : ℕ} (hne : x ≠ y) :
    -g * ((x:ℝ) - y)^2 ≤ -g := by
  have : (1:ℝ) ≤ ((x:ℝ) - y)^2 := by
    rcases lt_or_gt_of_ne hne with h|h
    · have : (x:ℝ)+1 ≤ y := by exact_mod_cast (show x+1 ≤ y by omega)
      nlinarith
    · have : (y:ℝ)+1 ≤ x := by exact_mod_cast (show y+1 ≤ x by omega)
      nlinarith
  nlinarith

variable (P : Primitive) (L : Labels) (g τ : ℝ) (x : Fin n → ℕ)

theorem read_one (hg : 0 ≤ g) (hp : Detects P n g τ)
    (i : Fin n) (o : F) (c : C)
    (ho : ∀ y, project (enc L y) ((first g τ).V () o) = bit (L.color y = c)) :
    τ ≤ raw P (first g τ) (enc L ∘ x) i o ↔ Seen L x i c := by
  unfold raw
  rw [Fintype.sum_unique]
  change τ ≤ P.eval (fun j => score (first g τ) () (enc L (x i)) (enc L (x j)))
    (fun j => project (enc L (x j)) ((first g τ).V () o)) ↔ _
  simp_rw [ho]
  apply hp _ (fun j => L.key (x j) = L.key (x i)) (fun j => L.color (x j) = c) ⟨i,rfl⟩
  · intro j h
    rw [first_score, h]
    simp
  · intro j h
    rw [first_score]
    exact first_gap g hg (Ne.symm h)

theorem first_step (hg : 0 ≤ g) (hp : Detects P n g τ) :
    step P (first g τ) (enc L ∘ x) =
      fun i => flags (Mixed L x i) (Seen L x i 2) := by
  funext i
  have h0 := read_one P L g τ x hg hp i 0 0 (by intro y; simp [first,enc])
  have h1 := read_one P L g τ x hg hp i 1 1 (by intro y; simp [first,enc])
  have h2 := read_one P L g τ x hg hp i 2 2 (by intro y; simp [first,enc])
  change flags (_ ∧ _) _ = _
  rw [h0,h1,h2]
  rfl

theorem output_eq (hg : 0 ≤ g) (hp : Detects P n g τ) (i : Fin n) :
    output P (net L g τ) x i = if Answer L x i then 1 else 0 := by
  let m := Mixed L x
  let t := fun j => Seen L x j 2
  let s := fun j => score (last g) () (flags (m i) (t i)) (flags (m j) (t j))
  let a := fun j => t i ∨ (m i ↔ m j)
  have ha : ∃ j, a j := ⟨i, Or.inr Iff.rfl⟩
  have hyes : ∀ j, a j → s j = 0 := by
    intro j hj
    exact (last_score _ _ _ _ _).trans (if_pos hj)
  have hno : ∀ j, ¬a j → s j ≤ -g := by
    intro j hj
    exact le_of_eq ((last_score _ _ _ _ _).trans (if_neg hj))
  have he : (∃ j, a j ∧ m j) ↔ Answer L x i := by
    constructor
    · rintro ⟨j, hj|hj, hm⟩
      · exact Or.inr ⟨hj, j, hm⟩
      · exact Or.inl (hj.mpr hm)
    · rintro (hi | ⟨ht,j,hm⟩)
      · exact ⟨i,.inr Iff.rfl,hi⟩
      · exact ⟨j,.inl ht,hm⟩
  have read := (hp s a m ha hyes hno).trans he
  change (if τ ≤ (step P (last g) (step P (first g τ) (enc L ∘ x)) i) 0 then 1 else 0) = _
  rw [first_step P L g τ x hg hp]
  have eq : (step P (last g) (fun j => flags (m j) (t j)) i) 0 =
      P.eval s (fun j => bit (m j)) := by
    change raw P (last g) (fun j => flags (m j) (t j)) i 0 = _
    rw [raw, Fintype.sum_unique]
    change P.eval s (fun j => project (flags (m j) (t j)) ((last g).V () 0)) = _
    simp [last,flags]
  rw [eq]
  simp only [read]

#print axioms size
#print axioms first_step
#print axioms output_eq
end BucketNet
