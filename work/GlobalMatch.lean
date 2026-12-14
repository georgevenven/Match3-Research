import GlobalReadout
import PalettePrime

/-! Deterministic recovery for small doubling. This is an algebraic
algorithm on the distinct-value table, with a test of its own promise. -/
noncomputable section
namespace GlobalMatch
open Finset GlobalStep GlobalReadout DoubleMoments CountOracle Multiplicity
variable {N M p : ℕ}

def sums (x : Fin N → ℕ) := univ.image (pairs x)

def fits (b : ℕ) (x : Fin N → ℕ) : Prop := #(sums x) ≤ b * #(support x)

instance (b : ℕ) (x : Fin N → ℕ) : Decidable (fits b x) := Nat.decLe _ _

def algorithm (d : Bool) (M p : ℕ) [Fact p.Prime] (H b r u : ℕ)
    (s : Finset ℕ) (w : ℕ → ℕ) (a : ℕ) :=
  (GlobalAccess.all p H (b * #s) r u s w).map fun t => answer d M t.value w a

theorem digit_zero (x : Fin N → ℕ) : digit x 0 = x := by funext i; simp [digit]

theorem certified [Fact p.Prime] (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M)
    (H b r u : ℕ) (hu : 6*(b * #(support x))+1 ≤ r^u)
    (hn : N^2 < p) (hm : 2*M ≤ p) (hp : p ≤ 2^H) (i : Fin N) :
    algorithm d M p H b r u (support x) (mult x) (x i) =
      if fits b x then some (spec (policy d) M x i) else none := by
  have hxp (i j) : x i + x j < p := by have := hx i; have := hx j; omega
  rw [algorithm,GlobalAccess.exact x _ _ _ _ hu hn hp hxp,GlobalRecover.specification]
  have he : keys x 0 = sums x := by rw [keys,digit_zero]; rfl
  by_cases hs : fits b x
  · rw [if_pos hs,he,if_pos (show #(sums x) ≤ b * #(support x) from hs),Option.map_some,truth]
    simp only [digit_zero]
    exact congrArg some (GlobalReadout.correct d x hx i)
  · rw [if_neg hs,he,if_neg (show ¬ #(sums x) ≤ b * #(support x) from hs)]
    rfl

def bits (N M : ℕ) := max 2 (Nat.clog 2 (max (2*M) (N^2)))

theorem choose (N M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N^2 < p ∧ 2*M ≤ p ∧ p ≤ 2^(6*bits N M) := by
  obtain ⟨p,hp,hl,hu⟩ := PalettePrime.choose (show 2 ≤ bits N M from le_max_left ..)
  have h : max (2*M) (N^2) ≤ 2^bits N M := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  exact ⟨p,hp,by omega,by omega,hu⟩

theorem cube (N M b : ℕ) (hb : b^3 ≤ N) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, p ≤ 2^(6*bits N M) ∧
      ∀ (x : Fin N → ℕ), (∀ i, x i < M) →
      ∀ (d : Bool) (i : Fin N),
        algorithm d M p (6*bits N M) b 2 (6*bits N M) (support x) (mult x) (x i) =
        if fits b x then some (spec (policy d) M x i) else none := by
  obtain ⟨p,hp,hn,hm,hpow⟩ := choose N M
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, inferInstance,hpow,?_⟩
  intro x hx d i
  apply certified d x hx _ _ _ _ _ hn hm hpow
  have hd : #(support x) ≤ N := by simpa using card_image_le (s := univ) (f := x)
  have hb' : b ≤ N := by
    rcases Nat.eq_zero_or_pos b with h | h
    · omega
    · exact (le_self_pow₀ h (by decide : (3:ℕ) ≠ 0)).trans hb
  have hbd : b * #(support x) ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul hb' hd
  have h : N^2 ≤ 2^bits N M := (le_max_right _ _).trans
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right ..)))
  have h' : bits N M + 3 ≤ 6*bits N M := by have : 2 ≤ bits N M := le_max_left ..; omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h')
  rw [pow_add]
  have := Nat.one_le_two_pow (n := bits N M)
  omega

end GlobalMatch
