import Mathlib.Data.Fintype.Card

/-!
An upper bound on a *positive* Match3 diagonal under independent encodings.
Rows may repeat. The owner may even choose a different target row for each
of its inputs, provided that row belongs to the owner. The predicate on the
three labels is arbitrary. No arithmetic property of addition is used.
-/
namespace ArithmeticCap

inductive Owner | first | second | third
  deriving DecidableEq

variable {D I V : Type}

structure Encoding (D I V : Type) where
  owner : I → Owner
  label : D → D → D → I → V
  first : ∀ x y z x' i, owner i ≠ .first → label x y z i = label x' y z i
  second : ∀ x y z y' i, owner i ≠ .second → label x y z i = label x y' z i
  third : ∀ x y z z' i, owner i ≠ .third → label x y z i = label x y z' i
  target : D → I
  owned : ∀ x, owner (target x) = .first

variable (E : Encoding D I V) (hit : V → V → V → Prop) (strict : Bool)

def Legal (x : D) (j k : I) : Prop :=
  strict = true → E.target x ≠ j ∧ E.target x ≠ k ∧ j ≠ k

def Yes (x y z : D) : Prop :=
  ∃ j k, Legal E strict x j k ∧
    hit (E.label x y z (E.target x)) (E.label x y z j) (E.label x y z k)

def address (x : D) : V := E.label x x x (E.target x)

theorem target_value (x y z : D) :
    E.label x y z (E.target x) = address E x := by
  rw [E.second x y z x _ (by rw [E.owned]; decide),
      E.third x x z x _ (by rw [E.owned]; decide)]
  rfl

/-- Any diagonal witness has to involve both other owners. A collision of
two target labels would therefore keep a witness when the first input changes. -/
theorem injective_address (diag : ∀ x y z, Yes E hit strict x y z ↔ x = y ∧ x = z) :
    Function.Injective (address E) := by
  intro a b ha
  by_contra ab
  obtain ⟨j,k,legal,h⟩ := (diag a a a).mpr ⟨rfl,rfl⟩
  have hjk : E.owner j = .second ∨ E.owner k = .second := by
    by_contra bad
    have hj : E.owner j ≠ .second := fun e => bad (.inl e)
    have hk : E.owner k ≠ .second := fun e => bad (.inr e)
    apply ab
    apply ((diag a b a).mp ?_).1
    refine ⟨j,k,legal,?_⟩
    rw [target_value, E.second a b a a j hj, E.second a b a a k hk]
    exact h
  have hkj : E.owner j = .third ∨ E.owner k = .third := by
    by_contra bad
    have hj : E.owner j ≠ .third := fun e => bad (.inl e)
    have hk : E.owner k ≠ .third := fun e => bad (.inr e)
    apply ab
    apply ((diag a a b).mp ?_).2
    refine ⟨j,k,legal,?_⟩
    rw [target_value, E.third a a b a j hj, E.third a a b a k hk]
    exact h
  have hb : E.owner j ≠ .first ∧ E.owner k ≠ .first := by
    cases ej : E.owner j <;> cases ek : E.owner k <;> simp_all
  have hl : Legal E strict b j k := by
    intro hs
    exact ⟨fun e => hb.1 (e ▸ E.owned b), fun e => hb.2 (e ▸ E.owned b),
      (legal hs).2.2⟩
  apply ab
  apply Eq.symm
  apply ((diag b a a).mp ?_).1
  refine ⟨j,k,hl,?_⟩
  rw [target_value, ← ha, E.first b a a a j hb.1, E.first b a a a k hb.2]
  exact h

theorem positive_cap [Fintype D] [Fintype V]
    (diag : ∀ x y z, Yes E hit strict x y z ↔ x = y ∧ x = z) :
    Fintype.card D ≤ Fintype.card V :=
  Fintype.card_le_of_injective _ (injective_address E hit strict diag)

theorem public_cap (diag : ∀ x y z, Yes E hit strict x y z ↔ x = y ∧ x = z)
    (constant : ∀ a b, address E a = address E b) : Subsingleton D :=
  ⟨fun a b => injective_address E hit strict diag (constant a b)⟩

#print axioms injective_address
#print axioms positive_cap
#print axioms public_cap

end ArithmeticCap
