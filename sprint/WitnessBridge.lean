import WitnessBatch
import PalettePrime

/-!
A depth-preserving reduction in the actual PosFree matrix model.
Both input policies on precision are covered by quantifying over the
same primitive P. The task here is Boolean Match3 with index reuse.
-/
noncomputable section
namespace WitnessBridge
open PosFree TraceWords SameMask AffineMasks Partners OracleCarry
open scoped Classical
variable {F H : Type} {n M D p r : ℕ} [Fact p.Prime]

def network (T : Model F H) (M D : ℕ) (U : Fin r → Draw p) :=
  OracleCarry.model T D (WitnessBatch.ask M D U) (WitnessBatch.report M U)

def lanes (r D : ℕ) := 1+3499200*r*(D+1)*D*2+D

variable [Fintype F] [Fintype H]
variable {P : Primitive} {T : Model F H} {x : Fin n → ℕ}

theorem compute (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hd : M ≤ 2^D) (hx : ∀ j, x j < M) (U : Fin r → Draw p) (i : Fin n) :
    output P (network T M D U) x i = WitnessBatch.run (solve P T) M D U x i :=
  OracleCarry.realize (by omega) ho _ _ x (fun j => (hx j).trans_le hd) i

theorem always (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hd : M ≤ 2^D) (hx : ∀ j, x j < M) (U : Fin r → Draw p) (i : Fin n) :
    output P (network T M D U) x i = 1 ∨ Right M x i (output P (network T M D U) x i) := by
  rw [compute ho hm hd hx]
  exact WitnessBatch.sound hm ho hx hd U i

theorem same_words {S : Finset ℝ} (hz : (0:ℝ) ∈ S) (hm : 90 ≤ M)
    (ht : Fits S P T n M) (D : ℕ) (U : Fin r → Draw p) :
    Fits S P (network T M D U) n M :=
  OracleCarry.alphabet (by omega) hz ht (WitnessBatch.ask M D U) _
    (fun q x hx => WitnessBatch.valid U q x hx)

theorem resources (T : Model F H) (M D b : ℕ) (U : Fin r → Draw p) :
    (network T M D U).blocks.length = T.blocks.length ∧
    cost (network T M D U) b = lanes r D ^ 2 * cost T b := by
  have h := OracleCarry.budget T D b (WitnessBatch.ask M D U) (WitnessBatch.report M U)
  rw [WitnessBatch.card] at h
  exact h

def mistakes (P : Primitive) (T : Model F H) (M p D r : ℕ) [Fact p.Prime] (x : Fin n → ℕ) :=
  Finset.univ.filter fun U : Fin r → Draw p => ∃ i, ¬Right M x i (output P (network T M D U) x i)

theorem bound (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hp : M ≤ p) (hn : 3*n ≤ p) (hd : p ≤ 2^D) (hx : ∀ j, x j < M) (r : ℕ) :
    (mistakes P T M p D r x).card * 9^r ≤ n*7^r*(Fintype.card (Fin r → Draw p)) := by
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold mistakes
  simp_rw [compute ho hm (hp.trans hd) hx]
  exact WitnessBatch.all_targets hm ho hx hp hn hd r

omit [Fact p.Prime] in
theorem scale {L : ℕ} (hN : n ≤ 2^L) :
    n^4 * 7^(12*L) ≤ 9^(12*L) := by
  calc
    _ ≤ (2^L)^4*7^(12*L) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN 4)
    _ = (16*7^12)^L := by
      rw [mul_pow,pow_mul (7:ℕ), show (16:ℕ)=2^4 by decide,←pow_mul,←pow_mul (2:ℕ) 4 L]
      rw [Nat.mul_comm L 4]
    _ ≤ (9^12)^L := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm

theorem simultaneous {L : ℕ} (ho : Correct M (solve (n:=n) P T)) (hm : 90 ≤ M)
    (hp : M ≤ p) (hn : 3*n ≤ p) (hd : p ≤ 2^D) (hx : ∀ j, x j < M) (hN : n ≤ 2^L) :
    (mistakes P T M p D (12*L) x).card * n^3 ≤ Fintype.card (Fin (12*L) → Draw p) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 9^(12*L) by positivity)
  have h := Nat.mul_le_mul_right (n^3) (bound ho hm hp hn hd hx (12*L))
  apply le_trans (by rw [mul_right_comm]; exact h : _ ≤ n*7^(12*L)*Fintype.card (Fin (12*L) → Draw p)*n^3)
  calc
    _ = Fintype.card (Fin (12*L) → Draw p)*(n^4*7^(12*L)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (scale hN)

omit [Fact p.Prime] in
theorem params {L : ℕ} (hn : 4 ≤ n) (hN : n ≤ 2^L) :
    90 ≤ n^4 ∧ ∃ p : ℕ, p.Prime ∧ n^4 ≤ p ∧ 3*n ≤ p ∧ p ≤ 2^(24*L) := by
  have hl : 1 ≤ L := by
    by_contra! h
    have : L = 0 := by omega
    rw [this, pow_zero] at hN
    omega
  have hm : 90 ≤ n^4 := le_trans (by decide : 90 ≤ 4^4) (Nat.pow_le_pow_left hn _)
  obtain ⟨q,hq,lo,hi⟩ := PalettePrime.choose (B:=4*L) (by omega)
  have he : n^4 ≤ q := by
    apply le_trans (Nat.pow_le_pow_left hN 4)
    rw [← pow_mul, Nat.mul_comm L 4]
    exact lo.le
  have h3 : 3*n ≤ n^4 := by
    have h3' := (show 3 ≤ 4^3 by decide).trans (Nat.pow_le_pow_left hn _)
    rw [show 4=3+1 by rfl,pow_succ]
    exact Nat.mul_le_mul_right _ h3'
  exact ⟨hm,q,hq,he,h3.trans he,by rwa [show 24*L=6*(4*L) by ring]⟩

end WitnessBridge
