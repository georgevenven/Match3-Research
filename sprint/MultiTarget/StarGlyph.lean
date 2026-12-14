import StarMatch
/-!
A local alphabet for the grouped algorithm. The numeric token determines
its role and indices. No token position enters this decoding.
-/
noncomputable section
namespace StarMasks
open BatchTags
variable {n M : ℕ}

inductive Letter (n : ℕ)
| X (x : Edge n)
| Y (y : Edge n)
| T (z : Edge n)
| pad
deriving DecidableEq, Inhabited

namespace Letter
def code (M : ℕ) : Letter n → ℕ
  | .X x => low x
  | .Y y => high y
  | .T z => M - want z
  | .pad => 20*n^3

theorem inside (hn : 0 < n) (hm : 60*n^3 < M) (a : Letter n) :
    0 < code M a ∧ code M a < M := by
  have hp : 0 < n^3 := by positivity
  cases a with
  | X x => have := low_bounds x; simp only [code]; omega
  | Y y => have := high_bounds y; simp only [code]; omega
  | T z => have := want_bounds z; simp only [code]; omega
  | pad => simp only [code]; omega

lemma low_inj : Function.Injective (low (n := n)) := by
  intro x y he
  have h := (match_code y (x.2,x.1) (x.1,x.1)).mp
    (by rw [← he]; exact (match_code _ _ _).mpr ⟨rfl,rfl,rfl⟩)
  exact Prod.ext h.2.2 h.1.symm

lemma high_inj : Function.Injective (high (n := n)) := by
  intro x y he
  have h := (match_code (x.1,x.1) y (x.2,x.1)).mp
    (by rw [← he]; exact (match_code _ _ _).mpr ⟨rfl,rfl,rfl⟩)
  exact Prod.ext h.1 h.2.1.symm

lemma want_inj : Function.Injective (want (n := n)) := by
  intro x y he
  have h := (match_code (x.2,x.1) (x.1,x.1) y).mp
    (by rw [← he]; exact (match_code _ _ _).mpr ⟨rfl,rfl,rfl⟩)
  exact Prod.ext h.2.1 h.2.2.symm

theorem injective (hm : 60*n^3 < M) : Function.Injective (code (n := n) M) := by
  intro x y he
  cases x <;> cases y <;> simp only [code] at he
  all_goals try exact congrArg X (low_inj he)
  all_goals try exact congrArg Y (high_inj he)
  all_goals try rfl
  all_goals
    try
      rename_i a b
      have a₁ := low_bounds a
      have a₂ := high_bounds a
      have a₃ := want_bounds a
      have b₁ := low_bounds b
      have b₂ := high_bounds b
      have b₃ := want_bounds b
      first | omega | exact congrArg T (want_inj (by omega))
    try
      rename_i a
      have a₁ := low_bounds a
      have a₂ := high_bounds a
      have a₃ := want_bounds a
      omega

def decode (n M : ℕ) : ℕ → Letter n := Function.invFun (code M)
theorem recover (hm : 60*n^3 < M) (a : Letter n) : decode n M (code M a) = a :=
  Function.leftInverse_invFun (injective hm) a

def triple : Letter n → Letter n → Letter n → Prop
  | .X x, .Y y, .T z | .X x, .T z, .Y y
  | .Y y, .X x, .T z | .Y y, .T z, .X x
  | .T z, .X x, .Y y | .T z, .Y y, .X x => good x y z
  | _,_,_ => False

theorem wraps (hn : 0 < n) (hm : 60*n^3 < M) (a b c : Letter n)
    (h : (code M a + code M b + code M c) % M = 0) :
    code M a + code M b + code M c = M ∨ code M a + code M b + code M c = 2*M := by
  have ha := inside hn hm a
  have hb := inside hn hm b
  have hc := inside hn hm c
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
  have ht : k < 3 := by
    by_contra! he
    have := Nat.mul_le_mul_left M he
    omega
  have hor : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hor with rfl|rfl|rfl <;> omega

set_option maxHeartbeats 4500000 in
theorem valid (hn : 0 < n) (hm : 60*n^3 < M) (a b c : Letter n)
    (h : (code M a + code M b + code M c) % M = 0) : triple a b c := by
  have hw := wraps hn hm a b c h
  clear h
  have hp : 0 < n^3 := by positivity
  rcases a with x|y|z|_ <;> rcases b with x'|y'|z'|_ <;> rcases c with x''|y''|z''|_ <;>
    (try have a₁ := low_bounds x) <;> (try have a₂ := high_bounds y) <;>
    (try have a₃ := want_bounds z) <;> (try have b₁ := low_bounds x') <;>
    (try have b₂ := high_bounds y') <;> (try have b₃ := want_bounds z') <;>
    (try have c₁ := low_bounds x'') <;> (try have c₂ := high_bounds y'') <;>
    (try have c₃ := want_bounds z'') <;>
    simp only [code] at hw <;> simp only [triple,← match_code] <;> omega

end Letter
end StarMasks
#print axioms StarMasks.Letter.injective
#print axioms StarMasks.Letter.valid
