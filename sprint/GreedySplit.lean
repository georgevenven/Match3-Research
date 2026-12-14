import AffineLoss

/-!
All selection rules depend on occupancies and sums of row-local integers.
The first rule selects a hash. The second selects a dilution of its image.
-/
noncomputable section
namespace GreedySplit
open Finset BucketBound AffineMasks AffineLoss
variable {p d k A : ℕ} [Fact p.Prime] {I J V : Type}

def first (R : Finset I) (Y : ZMod p → I → Finset (ZMod p)) (d : ℕ) (a : ZMod p) :=
  (∑ i ∈ R, rate p #(Y a i)) ≤ (2*d+1)*#R

theorem choose_first (R : Finset I) (S : I → Finset V) (h : ZMod p → V → ZMod p)
    (hs : ∀ i ∈ R, (S i).Nonempty) (hf : ∀ i ∈ R, Few d (S i) h)
    (hn : ∀ i ∈ R, NoSingle (S i) h) :
    ∃ a, first R (fun a i => (S i).image (h a)) d a := by
  have total : ∑ a, ∑ i ∈ R, rate p #((S i).image (h a)) ≤ ∑ _a : ZMod p, (2*d+1)*#R := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ R, p*(2*d+1) :=
        sum_le_sum fun i hi => aggregate (hs i hi) (hf i hi) (hn i hi)
      _ = _ := by simp only [sum_const,card_univ,ZMod.card,smul_eq_mul]; ring
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨a,ha⟩

def keep (B : Finset (ZMod p)) (f : J → ZMod p) (U : Finset J) (u : Draw p) :=
  U.filter fun j => hit B (f j) u = 1

def drop (B : Finset (ZMod p)) (Y : I → Finset (ZMod p)) (R : Finset I) (u : Draw p) :=
  R.filter fun i => count B (Y i) u = 0

def good (B : Finset (ZMod p)) (f : J → ZMod p) (U : Finset J)
    (Y : I → Finset (ZMod p)) (R : Finset I) (k A : ℕ) (u : Draw p) :=
  A*#(keep B f U u) ≤ #U ∧ k*A*#(drop B Y R u) ≤ #R

lemma kept (B : Finset (ZMod p)) (f : J → ZMod p) (U : Finset J) (hb : 2*A*#B ≤ p) :
    2*A*(∑ u, #(keep B f U u)) ≤ p^2*#U := by
  have step (u) : #(keep B f U u) = ∑ j ∈ U, hit B (f j) u := by
    unfold keep
    rw [card_filter]
    apply sum_congr rfl
    intro j _
    unfold hit
    split <;> simp
  simp_rw [step]
  rw [sum_comm]
  simp only [mass,sum_const,smul_eq_mul]
  calc
    _ = p*(2*A*#B)*#U := by ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)

lemma dropped (B : Finset (ZMod p)) (Y : I → Finset (ZMod p)) (R : Finset I)
    (hb : 0 < #B) (hm : 2*k*A*(2*d+1) ≤ #B)
    (hy : ∀ i ∈ R, (Y i).Nonempty) (hc : (∑ i ∈ R, rate p #(Y i)) ≤ (2*d+1)*#R) :
    2*k*A*(∑ u, #(drop B Y R u)) ≤ p^2*#R := by
  have total : #B*(∑ u, #(drop B Y R u)) ≤ p^2*((2*d+1)*#R) := by
    unfold drop
    simp_rw [card_filter]
    rw [sum_comm,mul_sum]
    calc
      _ ≤ ∑ i ∈ R, p^2 * rate p #(Y i) := sum_le_sum fun i hi => loss hb (hy i hi)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hc
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    _ = 2*k*A*(#B*∑ u, #(drop B Y R u)) := by ring
    _ ≤ 2*k*A*(p^2*((2*d+1)*#R)) := Nat.mul_le_mul_left _ total
    _ = (2*k*A*(2*d+1))*(p^2*#R) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hm

theorem choose_second (B : Finset (ZMod p)) (f : J → ZMod p) (U : Finset J)
    (Y : I → Finset (ZMod p)) (R : Finset I) (hu : U.Nonempty) (hr : R.Nonempty)
    (hp : 2*A*#B ≤ p) (hb : 0 < #B) (hm : 2*k*A*(2*d+1) ≤ #B)
    (hy : ∀ i ∈ R, (Y i).Nonempty) (hc : (∑ i ∈ R, rate p #(Y i)) ≤ (2*d+1)*#R) :
    ∃ u, good B f U Y R k A u := by
  let score := fun u => (A*#(keep B f U u))*#R + (k*A*#(drop B Y R u))*#U
  have total : (∑ u, score u) ≤ ∑ _u : Draw p, #U*#R := by
    simp only [score,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,size,smul_eq_mul]
    have hs := Nat.mul_le_mul_right (#R) (kept B f U hp)
    have hl := Nat.mul_le_mul_right (#U) (dropped B Y R hb hm hy hc)
    have hb' := Nat.add_le_add hs hl
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    convert hb' using 1 <;> ring
  obtain ⟨u,_,h⟩ := exists_le_of_sum_le univ_nonempty total
  unfold score at h
  refine ⟨u,Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans h) (card_pos.mpr hr),?_⟩
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hu)
  rw [Nat.mul_comm #R]
  exact (Nat.le_add_left _ _).trans h

end GreedySplit
