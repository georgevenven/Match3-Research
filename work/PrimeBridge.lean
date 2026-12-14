import CountGreedy
import PrimeGrowth

/-!
Exact deterministic transfer from a fixed count oracle at C. The final
tests use pair labels to impose a second congruence without consuming
the product modulus b*p. That distinction keeps the vocabulary at C.
-/
noncomputable section
namespace PrimeBridge
open Finset CountOracle TaggedOracle PrimeLoss CountGreedy PrimePool
open scoped Classical
variable {N C L b R : ℕ} {r : Rule N} {O : Oracle N} {P Q : Finset ℕ}

def finish (O : Oracle N) (C b : ℕ) (Q : Finset ℕ) (x : Fin N → ℕ) (t : ℕ) (i : Fin N) :=
  let f := fun p => refineCount O C b t p x i
  f (pick Q f)

theorem clear (r : Rule N) (x : Fin N → ℕ) (t b p : ℕ)
    (h : extra r x t b p = 0) :
    both r x t b p = exactAt r x t := by
  have he := total_both r x t b p
  rw [h,add_zero] at he
  funext i
  by_contra hne
  have hh := sum_lt_sum (s:=univ) (fun j _ => exact_le r x t b p j)
    ⟨i,mem_univ _, lt_of_le_of_ne (exact_le r x t b p i) (Ne.symm hne)⟩
  exact (ne_of_lt hh) he.symm

theorem clean_prime (hq : ∀ p ∈ Q, Nat.Prime p) (r : Rule N) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t b : ℕ) (ht : t < 2^L)
    (hf : bad r x t b * L < #Q) :
    ∃ p ∈ Q, both r x t b p = exactAt r x t := by
  have hs := (shrink r x t b Q hq hx ht).trans_lt hf
  by_contra! h
  have hh : (∑ _ ∈ Q, (1:ℕ)) ≤ ∑ p ∈ Q, extra r x t b p := by
    exact sum_le_sum fun p hp => Nat.pos_of_ne_zero fun hh => h p hp (clear r x t b p hh)
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  exact (not_le.mpr hs) hh

theorem finish_eq (ho : implements r C O) (hb : 0 < b) (hc : 90*b ≤ C)
    (hq : ∀ p ∈ Q, Nat.Prime p) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (hf : bad r x t b * L < #Q) :
    finish O C b Q x t = exactAt r x t := by
  obtain ⟨p,hp,he⟩ := clean_prime hq r x hx t b ht hf
  funext i
  let f := fun q => refineCount O C b t q x i
  have ha := best (show Q.Nonempty from ⟨p,hp⟩) f
  have hv (q) (h : q ∈ Q) : f q = both r x t b q i :=
    congrFun (refine_eq ho hb hc t q (hq q h).pos x) i
  change f (pick Q f) = _
  apply le_antisymm
  · exact (ha.2 p hp).trans_eq ((hv _ hp).trans (congrFun he i))
  · rw [hv _ ha.1]; exact exact_le _ _ _ _ _ _

def solve (O : Oracle N) (C : ℕ) (P Q : Finset ℕ) (s : ℕ) (x : Fin N → ℕ) (t : ℕ) :=
  finish O C (CountGreedy.run O C P x t s) Q x t

theorem solve_eq (ho : implements r C O) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ Q, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (x : Fin N → ℕ)
    (hx : ∀ i j k, CountOracle.add x i j k < 2^L) (t : ℕ) (ht : t < 2^L)
    (s : ℕ) (hc : 90*R^s ≤ C) (hf : N^3 * L^(s+1) < #Q * #P^s) :
    solve O C P Q s x t = exactAt r x t := by
  obtain ⟨ha,ha',h⟩ := CountGreedy.bound ho hP hp hr hR x hx t ht s hc
  apply finish_eq ho ha ((Nat.mul_le_mul_left _ ha').trans hc) hq x hx t ht
  have hu := Nat.mul_le_mul_right L h
  rw [mul_assoc, mul_assoc, ← pow_succ] at hu
  rw [mul_comm #Q] at hf
  exact Nat.lt_of_mul_lt_mul_left (hu.trans_lt hf)

def transfer (O : Oracle N) (C M : ℕ) (P Q : Finset ℕ) (s : ℕ) : Oracle N :=
  fun x i => ∑ w : Fin 3, solve O C P Q s x (w.val*M) i

theorem transfer_eq {M s : ℕ} (ho : implements r C O) (hP : P.Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ Q, Nat.Prime p)
    (hr : ∀ p ∈ P, p ≤ R) (hR : 0 < R) (hm : 3*M < 2^L)
    (hc : 90*R^s ≤ C) (hf : N^3 * L^(s+1) < #Q * #P^s) :
    implements r M (transfer O C M P Q s) := by
  intro x hx
  have ha (i j k) : CountOracle.add x i j k < 2^L := by
    have := hx i; have := hx j; have := hx k
    unfold CountOracle.add; omega
  funext i
  rw [transfer,← wraps r x hx i]
  apply sum_congr rfl
  intro w _
  have hw := Nat.mul_le_mul_right M w.isLt.le
  rw [solve_eq ho hP hp hq hr hR x ha _ (hw.trans_lt hm) s hc hf]

def cubicTo (O : Oracle N) (M : ℕ) : Oracle N :=
  let a := PrimeGrowth.scale N
  transfer O (N^3) M (pool (PrimeBudget.R a)) (pool (PrimeBudget.Q a)) (PrimeBudget.steps a)

theorem reduction {M : ℕ} (hn : 2^27 ≤ N) (hm : M ≤ N^4)
    (ho : implements r (N^3) O) : implements r M (cubicTo O M) := by
  let a := PrimeGrowth.scale N
  obtain ⟨ha,h₁,h₂⟩ := PrimeGrowth.sandwich hn
  have hR : 2 ≤ PrimeBudget.R a := by
    have h : 1 ≤ a^2-1 := by change 3 ≤ a at ha; nlinarith [Nat.sub_add_cancel (show 1 ≤ a^2 by nlinarith)]
    exact (show 2^1 ≤ 2^(a^2-1) from Nat.pow_le_pow_right (by decide) h)
  have hP : (pool (PrimeBudget.R a)).Nonempty :=
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hp (k p : ℕ) (h : p ∈ pool k) := (mem_filter.mp h).2
  have hr (p : ℕ) (h : p ∈ pool (PrimeBudget.R a)) : p ≤ PrimeBudget.R a :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have ht : 3*M < 2^PrimeBudget.bits a := by
    have hn' : N^4 < (2^((a+1)^3))^4 := Nat.pow_lt_pow_left h₂ (by decide)
    unfold PrimeBudget.bits
    rw [pow_add,mul_comm 4 ((a+1)^3),pow_mul]
    omega
  exact transfer_eq ho hP (hp _) (hp _) hr (by omega) ht (PrimeBudget.room ha h₁)
    (PrimeBudget.final ha h₂)

theorem quartic (hn : 2^27 ≤ N) (ho : implements r (N^3) O) :
    implements r (N^4) (cubicTo O (N^4)) :=
  reduction hn le_rfl ho

end PrimeBridge
