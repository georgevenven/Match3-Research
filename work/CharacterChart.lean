import ShortBasis
import CharacterRoot
import Walsh
import SharedPhase

/-!
A chart represents every phase by a nonnegative integer dot product.
The group and its dual need not be identified. ZMod M only *numbers*
the M frequency slots. P is the order of the root used, which can be
smaller than M (in particular P = 2 for XOR).
-/
noncomputable section
namespace CharacterChart
open Finset DistinctIdentity

structure Chart (A J : Type) [AddCommMonoid A] [DecidableEq A] [Fintype J]
    (M P B : ℕ) [NeZero M] [NeZero P] where
  sys : System A (ZMod M) M
  digit : A → J → ℕ
  key : ZMod M → J → ℕ
  short : Fintype.card J ≤ 2*B
  binary : ∀ x j, digit x j ≤ 1
  small : ∀ r j, key r j < P
  bound : ∀ r x, ∑ j, digit x j * key r j ≤ B*P
  phase : ∀ r x, ZMod.stdAddChar ((∑ j, digit x j * key r j : ℕ) : ZMod P) = sys.char r x

section
variable {A J : Type} [AddCommMonoid A] [DecidableEq A] [Fintype J]
  {M P B : ℕ} [NeZero M] [NeZero P]

def Chart.dot (F : Chart A J M P B) (r : ZMod M) (x : A) := ∑ j, F.digit x j * F.key r j

/-- Each score uses a real query-key inner product. The scalar coefficient
is a quantized public constant. -/
theorem Chart.score (F : Chart A J M P B) (R : ℝ) (r : ZMod M) (x : A) (h : ℕ) :
    SharedPhase.logitQ R B P (F.dot r x) h =
      ∑ j, (Grid.q R (FixedScores.slope B P h) * (F.key r j:ℝ)) * (F.digit x j:ℝ) := by
  unfold SharedPhase.logitQ Chart.dot
  rw [Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_mul]; ring

theorem Chart.reverse (F : Chart A J M P B) (R : ℝ) (x : A) (r : ZMod M) (h : ℕ) :
    SharedPhase.logitQ R B P (F.dot r x) h =
      ∑ j, (Grid.q R (FixedScores.slope B P h) * (F.digit x j:ℝ)) * (F.key r j:ℝ) := by
  rw [F.score]
  exact sum_congr rfl fun j _ => by ring

end

def reindex {A I : Type} [AddCommMonoid A] [DecidableEq A] [Fintype I]
    {M : ℕ} [NeZero M] (S : System A I M) (e : ZMod M ≃ I) : System A (ZMod M) M where
  char := fun r => S.char (e r)
  zero := fun r => S.zero (e r)
  add := fun r => S.add (e r)
  norm := fun r => S.norm (e r)
  orth := fun x => (Equiv.sum_comp e (fun r => S.char r x)).trans (S.orth x)

def walshEquiv (b : ℕ) : ZMod (2^b) ≃ Walsh.Word b :=
  Fintype.equivOfCardEq (by simp [Walsh.Word, ZMod.card])

def xorChart (b B : ℕ) (hb : b ≤ B) : Chart (Walsh.Word b) (Fin b) (2^b) 2 B where
  sys := reindex (Walsh.system b) (walshEquiv b)
  digit := fun x j => (x j).val
  key := fun r j => (walshEquiv b r j).val
  short := by rw [Fintype.card_fin]; omega
  binary := fun x j => Nat.le_of_lt_succ (ZMod.val_lt (x j))
  small := fun r j => ZMod.val_lt _
  bound := fun r x => (Walsh.bound x (walshEquiv b r)).trans (by omega)
  phase := fun r x => Walsh.phase _ _

section
variable (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]

def dual : System A (AddChar A ℂ) (Fintype.card A) where
  char := fun χ x => χ x
  zero := fun χ => χ.map_zero_eq_one
  add := fun χ => χ.map_add_eq_mul
  norm := fun χ => χ.norm_apply
  orth := AddChar.sum_apply_eq_ite

def frequencies : ZMod (Fintype.card A) ≃ AddChar A ℂ :=
  Fintype.equivOfCardEq (by rw [ZMod.card, AddChar.card_eq])

end

section
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem sum_character {P : ℕ} [NeZero P] (χ : AddChar A ℂ) (s : Finset A)
    (f : A → ℕ) (g : A → A)
    (he : ∀ a, ZMod.stdAddChar (f a : ZMod P) = χ (g a)) :
    ZMod.stdAddChar ((∑ a ∈ s, f a : ℕ) : ZMod P) = χ (∑ a ∈ s, g a) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Nat.cast_add, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, he, ih]

/-- A signed spanning family of size ≤ B requires two binary wires per
generator, one for each sign. At most one is used per generator. -/
theorem abelian (B : ℕ) (hb : Fintype.card A ≤ 2^B) :
    ∃ s : Finset A, Nonempty (Chart A (↥s × Bool) (Fintype.card A) (Fintype.card A) B) := by
  obtain ⟨s,ε,hs,hε,hx⟩ := ShortBasis.exists_basis A
  have hc : #s ≤ B := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hs.trans hb)
  let M := Fintype.card A
  let e := frequencies A
  choose root hroot using fun (r : ZMod M) (a : A) => CharacterRoot.represent (e r) a
  let digit := fun (x : A) (a : A) (b : Bool) =>
    if ε x a = (if b then (1:ℤ) else -1) then (1:ℕ) else 0
  let key := fun (r : ZMod M) (a : A) (b : Bool) => (root r (if b then a else -a)).val
  let f := fun r x a => digit x a true * key r a true + digit x a false * key r a false
  have hsimp (r : ZMod M) (x : A) :
      ∑ j : ↥s × Bool, digit x j.1 j.2 * key r j.1 j.2 = ∑ a ∈ s, f r x a := by
    rw [Fintype.sum_prod_type, ← sum_attach s (f r x)]
    simp only [Fintype.sum_bool]
    rfl
  have hle (r : ZMod M) (x a : A) : f r x a ≤ M := by
    rcases hε x a with h|h|h
    · simpa [f,digit,key,h] using (ZMod.val_lt (root r (-a))).le
    · simp [f,digit,h]
    · simpa [f,digit,key,h] using (ZMod.val_lt (root r a)).le
  have hchar (r : ZMod M) (x a : A) :
      ZMod.stdAddChar (f r x a : ZMod M) = e r (ε x a • a) := by
    rcases hε x a with h|h|h
    · simpa [f,digit,key,h] using hroot r (-a)
    · simp [f,digit,h,AddChar.map_zero_eq_one]
    · simpa [f,digit,key,h] using hroot r a
  refine ⟨s, ⟨⟨reindex (dual A) e,fun x j => digit x j.1 j.2,fun r j => key r j.1 j.2,
    ?_,?_,?_,?_,?_⟩⟩⟩
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    omega
  · intro x j; dsimp only [digit]; split_ifs <;> omega
  · intro r j; exact ZMod.val_lt _
  · intro r x
    rw [hsimp]
    refine (sum_le_sum (fun a _ => hle r x a)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  · intro r x
    rw [hsimp, sum_character (e r) s (f r x) (fun a => ε x a • a) (hchar r x), hx]
    rfl

end
end CharacterChart
