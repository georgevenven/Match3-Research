import Tags
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The n² ordered output entries of a Boolean product are simultaneous Match3 queries.
The query for (i,j) is indexed by (j,i) to agree with matrixCoefficients.
No position is supplied to the solver. Padding rows may be absent.
-/
namespace BatchTags
open MatchPrice.Tags
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Rows (n d : ℕ) := Edge n ⊕ (Edge n ⊕ (Edge n ⊕ Fin d))
variable {n d M : ℕ}

def target (d : ℕ) (z : Edge n) : Rows n d := .inr (.inr (.inl z))

theorem size : Fintype.card (Rows n d) = 3*n^2+d := by
  simp only [Rows, Edge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

def pack (n a b c : ℕ) := n * (n*a+b) + c
private lemma below {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    pack n a b c < n^3 := by
  have h1 := Nat.mul_le_mul_left n ha
  have h2 : n*a+b < n*n := by rw [Nat.mul_succ] at h1; omega
  have h3 := Nat.mul_le_mul_left n h2
  rw [Nat.mul_succ] at h3
  rw [show n^3 = n*(n*n) by ring]
  unfold pack
  omega

private lemma splitDigit {a b i j : ℕ} (hi : i < n) (hj : j < n)
    (h : n*a+i = n*b+j) : a = b ∧ i = j := by
  have eq : a = b := by
    rcases lt_trichotomy a b with lt|eq|gt
    · have h1 := Nat.mul_le_mul_left n lt
      rw [Nat.mul_succ] at h1
      omega
    · exact eq
    · have h1 := Nat.mul_le_mul_left n gt
      rw [Nat.mul_succ] at h1
      omega
  subst b
  exact ⟨rfl, by omega⟩

def good (x y z : Edge n) : Prop := x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1

def low (x : Edge n) := 2*n^3 + pack n x.1.val 0 x.2.val
def high (y : Edge n) := 6*n^3 + pack n 0 y.2.val (n-1-y.1.val)
def want (z : Edge n) := 8*n^3 + pack n z.2.val z.1.val (n-1)

theorem low_bounds (x : Edge n) : 2*n^3 ≤ low x ∧ low x < 3*n^3 := by
  have := below x.1.isLt (Nat.zero_lt_of_lt x.1.isLt) x.2.isLt
  unfold low
  omega

theorem high_bounds (y : Edge n) : 6*n^3 ≤ high y ∧ high y < 7*n^3 := by
  have := below (Nat.zero_lt_of_lt y.1.isLt) y.2.isLt (show n-1-y.1.val < n by omega)
  unfold high
  omega

theorem want_bounds (z : Edge n) : 8*n^3 ≤ want z ∧ want z < 9*n^3 := by
  have := below z.2.isLt z.1.isLt (show n-1 < n by have := z.1.isLt; omega)
  unfold want
  omega

theorem match_code (x y z : Edge n) : low x + high y = want z ↔ good x y z := by
  unfold low high want pack good
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_add]
  constructor
  · intro eq
    have he : n*(n*x.1.val+y.2.val)+x.2.val = n*(n*z.2.val+z.1.val)+y.1.val := by
      rw [Nat.mul_add, Nat.mul_add n (n*z.2.val)]; omega
    obtain ⟨e₁,e₂⟩ := splitDigit x.2.isLt y.1.isLt he
    obtain ⟨e₃,e₄⟩ := splitDigit y.2.isLt z.1.isLt e₁
    exact ⟨Fin.ext e₂, Fin.ext e₄, Fin.ext e₃.symm⟩
  · rintro ⟨h, h', h''⟩
    rw [h, h', h'']
    omega

def tokens (d M : ℕ) (X Y : Edge n → Bool) : Rows n d → ℕ
  | .inl x => if X x then low x else 20*n^3
  | .inr (.inl y) => if Y y then high y else 20*n^3
  | .inr (.inr (.inl z)) => M - want z
  | .inr (.inr (.inr _)) => 20*n^3

lemma modulus (hn : 0 < n) : 48*n^3 < (3*n^2 + d)^4 := by
  have ha : n^3 ≤ n^8 := Nat.pow_le_pow_right hn (by decide)
  have hb : (3*n^2)^4 ≤ (3*n^2 + d)^4 := by gcongr; omega
  have hp : 0 < n^3 := by positivity
  rw [show (3*n^2)^4 = 81*n^8 by ring] at hb
  omega

theorem proper (hn : 0 < n) (hm : 48*n^3 < M) (X Y : Edge n → Bool) (u : Rows n d) :
    0 < tokens d M X Y u ∧ tokens d M X Y u < M := by
  have hp : 0 < n^3 := by positivity
  rcases u with a|b|c|e
  · have := low_bounds a; simp only [tokens]; split_ifs <;> omega
  · have := high_bounds b; simp only [tokens]; split_ifs <;> omega
  · have := want_bounds c; simp only [tokens]; omega
  · simp only [tokens]; omega

private lemma wraps {a b q : ℕ} (hq : 0 < q ∧ q < M) (ha : a < M) (hb : b < M)
    (h : (M-q+a+b)%M = 0) : a+b=q ∨ a+b=M+q := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
  have h3 : k < 3 := by
    by_contra! hh
    have := Nat.mul_le_mul_left M hh
    omega
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> omega

def product (X Y : Edge n → Bool) (z : Edge n) : Prop :=
  ∃ k : Fin n, X (z.2,k) = true ∧ Y (k,z.1) = true

private lemma decode (X Y : Edge n → Bool) (x y z : Edge n)
    (hx : X x = true) (hy : Y y = true) (he : low x + high y = want z) : product X Y z := by
  obtain ⟨h₁,h₂,h₃⟩ := (match_code x y z).mp he
  refine ⟨x.2, ?_, ?_⟩
  · rwa [h₃, Prod.mk.eta]
  · rwa [h₁, ← h₂, Prod.mk.eta]

theorem simultaneous (hm : 48*n^3 < M) (X Y : Edge n → Bool) (z : Edge n) (strict : Bool) :
    Accept M strict (tokens d M X Y) (target d z) ↔ product X Y z := by
  have hn : 0 < n := Nat.zero_lt_of_lt z.1.isLt
  have hp : 0 < n^3 := by positivity
  have hw := want_bounds z
  constructor
  · rintro ⟨u,v,_,h⟩
    change (M-want z + tokens d M X Y u + tokens d M X Y v) % M = 0 at h
    have eq := wraps (by omega : 0 < want z ∧ want z < M)
      (proper hn hm X Y u).2 (proper hn hm X Y v).2 h
    clear h
    rcases u with x|y|t|p <;> rcases v with x'|y'|t'|p' <;>
      (try have h₁ := low_bounds x) <;> (try have h₂ := high_bounds y) <;>
      (try have h₃ := want_bounds t) <;> (try have h₄ := low_bounds x') <;>
      (try have h₅ := high_bounds y') <;> (try have h₆ := want_bounds t') <;>
      simp only [tokens] at eq <;> (try split_ifs at eq) <;> try omega
    · exact decode X Y x y' z (by assumption) (by assumption) (by omega)
    · exact decode X Y x' y z (by assumption) (by assumption) (by omega)
  · rintro ⟨k,hx,hy⟩
    refine ⟨.inl (z.2,k), .inr (.inl (k,z.1)), by simp [target], ?_⟩
    simp only [target,tokens,hx,hy,ite_true]
    have he := (match_code (z.2,k) (k,z.1) z).mpr ⟨rfl,rfl,rfl⟩
    rw [show M-want z + low (z.2,k)+high (k,z.1) = M by omega, Nat.mod_self]

theorem quartic_batch (X Y : Edge n → Bool) (strict : Bool) :
    let N := Fintype.card (Rows n d)
    ∀ z : Edge n, Accept (N^4) strict (tokens d (N^4) X Y) (target d z) ↔ product X Y z := by
  intro N z
  have hn : 0 < n := Nat.zero_lt_of_lt z.1.isLt
  apply simultaneous
  dsimp only [N]
  rw [size]
  exact modulus hn
end BatchTags
#print axioms BatchTags.proper
#print axioms BatchTags.quartic_batch
