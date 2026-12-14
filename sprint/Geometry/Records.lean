import Comparison

/-!
# Exact row records

A row receives a symbol and a vector of rounded means. An arbitrary lookup
can act on the resulting record. The finite alphabet is imposed on reachable
head outputs only, independently of the number of possible real coefficients.
-/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical

variable {F X Y J I L S : Type} [Field F]

structure RowRead (X Y S I L : Type) [LinearOrder L] (U : Finset L) where
  sym : X → Y → S
  right : S → Y → Prop
  left : S → X → Prop
  rect : ∀ x y s, sym x y = s ↔ left s x ∧ right s y
  means : S → I → Read X Y
  round : S → I → ℝ → L
  mono : ∀ s i, Monotone (round s i)
  fits : ∀ x y i, round (sym x y) i ((means (sym x y) i).val x y) ∈ U

abbrev Record (S I : Type) {L : Type} (U : Finset L) := S × (I → ↥U)

namespace RowRead
variable [LinearOrder L] {U : Finset L} (A : RowRead X Y S I L U)
def record (x : X) (y : Y) : Record S I U :=
  ⟨A.sym x y, fun i => ⟨_, A.fits x y i⟩⟩

theorem record_eq (x : X) (y : Y) (s : S) (t : I → ↥U) :
    A.record x y = (s,t) ↔ (A.left s x ∧ A.right s y) ∧
      ∀ i, A.round s i ((A.means s i).val x y) = (t i : L) := by
  rw [← A.rect]
  constructor
  · intro h
    have hs := congrArg Prod.fst h
    change A.sym x y = s at hs
    subst s
    exact ⟨rfl, fun i => congrArg (fun z : Record S I U => (z.2 i : L)) h⟩
  · rintro ⟨rfl,ht⟩
    exact Prod.ext rfl (funext (fun i => Subtype.ext (ht i)))

theorem cell [Fintype X] [Fintype I] {n : ℕ} (hX : Fintype.card X ≤ 2^n)
    (t : Record S I U) :
    Factors (fun x y => bit F (A.record x y = t))
      ((2*(n+1)) ^ Fintype.card I) ((2*(n+1)) ^ Fintype.card I) := by
  rcases t with ⟨s,t⟩
  have hw := Factors.rankOne (fun x => bit F (A.left s x)) (fun y => bit F (A.right s y))
  have hh := Factors.prod univ
    (fun i x y => bit F (A.round s i ((A.means s i).val x y) = (t i : L)))
    (fun i _ => (A.means s i).cell hX (A.round s i) (A.mono s i) (t i : L))
  have he (x : X) (y : Y) : bit F (A.record x y = (s,t)) =
      bit F (A.left s x) * bit F (A.right s y) *
      ∏ i, bit F (A.round s i ((A.means s i).val x y) = (t i : L)) := by
    rw [A.record_eq, bit_and, bit_and]
    by_cases ha : ∀ i, A.round s i ((A.means s i).val x y) = (t i : L)
    · simp [ha, bit]
    · have hn := not_forall.mp ha
      obtain ⟨i,hi⟩ := hn
      rw [bit_zero _ ha, prod_eq_zero (mem_univ i) (bit_zero _ hi)]
  simpa only [he, card_univ, one_mul] using hw.mul hh

end RowRead

/-- Local maps, interactions on up to k row states and arbitrary linear
superposition. Missing slots may be filled by repeating a row. -/
def Tables {R : Type} (E : J → X → Y → R) (k : ℕ) (M : X → Y → F)
    [Fintype J] : Prop :=
  ∃ f : (Fin k → J) → (Fin k → R) → F,
    ∀ x y, M x y = ∑ z, f z (fun i => E (z i) x y)

lemma table_cost {R : Type} [Fintype J] [Fintype R] {k d : ℕ} {M : X → Y → F}
    {E : J → X → Y → R} (h : Tables E k M)
    (hc : ∀ j t, Factors (fun x y => bit F (E j x y = t)) d d) :
    Factors M ((Fintype.card J * Fintype.card R * d)^k)
      ((Fintype.card J * Fintype.card R * d)^k) := by
  obtain ⟨f,eq⟩ := h
  let G (z : Fin k → J) (t : Fin k → R) (x : X) (y : Y) :=
    f z t * ∏ i, bit F (E (z i) x y = t i)
  have hw (z : Fin k → J) (t : Fin k → R) : Factors (G z t) (d^k) (d^k) := by
    have ht := Factors.prod univ (fun i x y => bit F (E (z i) x y = t i))
      (fun i _ => hc (z i) (t i))
    simpa [G] using ht.scale (fun _ => f z t) (fun _ => 1)
  have hh := Factors.sum univ (fun z x y => ∑ t, G z t x y)
    (fun z _ => Factors.sum univ (G z) (fun t _ => hw z t))
  have he : M = fun x y => ∑ z, ∑ t, G z t x y := by
    funext x y
    rw [eq]
    refine sum_congr rfl fun z _ => ?_
    dsimp only [G]
    rw [sum_eq_single (fun i => E (z i) x y)]
    · simp [bit]
    · intro t _ ht
      have hn : ¬∀ i, E (z i) x y = t i := fun e => ht (funext e).symm
      obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [prod_eq_zero (mem_univ i) (bit_zero _ hi), mul_zero]
    · simp
  rw [he]
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, mul_pow, mul_assoc] using hh

variable [Fintype X] [Fintype I] [Fintype J] [Fintype S] [LinearOrder L] {U : Finset L}

theorem read_cost (A : J → RowRead X Y S I L U) {k n : ℕ} {M : X → Y → F}
    (hX : Fintype.card X ≤ 2^n) (h : Tables (fun j => (A j).record) k M) :
    let B := Fintype.card J * Fintype.card S * (#U * (2*(n+1))) ^ Fintype.card I
    Factors M (B^k) (B^k) := by
  have hh := table_cost h (fun j t => (A j).cell hX t)
  simp only [Record, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, mul_pow, mul_assoc] at hh ⊢
  exact hh

end MatchPrice
