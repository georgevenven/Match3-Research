import MomentNetwork

/-!
The low-frequency address is a filter. The local decoder recovers
multiplicities of exact integer sums before testing the full modulus.
-/
noncomputable section
namespace MomentDecode
open Finset MomentNetwork
variable {N p S M : ℕ} [Fact p.Prime] {A : Type}

def read (M p S a : ℕ) (m : Fin (2*S) → ZMod p) :=
  ∑ z ∈ (range (2*M)).filter (fun z => (a+z)%M = 0), SparseMoments.decode p S m z

theorem recover (hm : 2*M ≤ p) (a : ℕ) (D : Finset A) (y : A → ℕ)
    (hd : #D < p) (hy : ∀ j ∈ D, y j < 2*M) (hs : #(D.image y) ≤ S) :
    read M p S a (SparseMoments.data p S D y) =
    ∑ j ∈ D, if (a+y j)%M = 0 then 1 else (0:ℕ) := by
  let E := (range (2*M)).filter (fun z => (a+z)%M = 0)
  have eq (z : ℕ) (hz : z ∈ E) := SparseMoments.recover D y hd
    (fun j h => (hy j h).trans_le hm) hs z ((mem_range.mp (mem_filter.mp hz).1).trans_le hm)
  unfold read
  rw [sum_congr (rfl : E = E) eq, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h : y j ∈ E ↔ (a+y j)%M = 0 := by simp [E,hy j hj]
  simp [h]

/-- Any divisibility test at M automatically passes the low-address test. -/
theorem keep [NeZero N] (hnm : N ∣ M) (a z : ℕ) (h : (a+z)%M = 0) :
    (a:ZMod N) + z = 0 := by
  rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  exact dvd_trans hnm (Nat.dvd_of_mod_eq_zero h)

def bucket (N : ℕ) (a : ℕ) (y : A → ℕ) (D : Finset A) :=
  D.filter (fun j => (a:ZMod N) + y j = 0)

theorem unfilter [NeZero N] (hnm : N ∣ M) (hm : 2*M ≤ p) (a : ℕ) (D : Finset A)
    (y : A → ℕ) (hd : #D < p) (hy : ∀ j ∈ D, y j < 2*M)
    (hs : #((bucket N a y D).image y) ≤ S) :
    read M p S a (SparseMoments.data p S (bucket N a y D) y) =
    ∑ j ∈ D, if (a+y j)%M = 0 then 1 else (0:ℕ) := by
  rw [recover hm a (bucket N a y D) y ((card_filter_le _ _).trans_lt hd)
    (fun j hj => hy j (mem_filter.mp hj).1) hs, bucket, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases ht : (a+y j)%M = 0
  · rw [if_pos (keep hnm a (y j) ht)]
  · simp only [ht,if_false,ite_self]

def support (x : Fin N → ℕ) (i : Fin N) :=
  (bucket N (x i) (pairValue x) univ).image (pairValue x)

def small (S : ℕ) (x : Fin N → ℕ) := ∀ i, #(support x i) ≤ S

theorem support_eq [NeZero N] (x : Fin N → ℕ) (i : Fin N) :
    support x i =
    ((univ : Finset (Fin N × Fin N)).filter (fun a =>
      (x i + (x a.1 + x a.2)) % N = 0)).image (fun a => x a.1 + x a.2) := by
  simp only [support,bucket,pairValue,← Nat.cast_add,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  rfl

theorem pairs_eq (x : Fin N → ℕ) (i : Fin N) :
    ps (x i:ZMod N) (fun j => (x j:ZMod N)) =
      bucket N (x i) (pairValue x) univ := by
  simp [ps,bucket,pairValue,add_assoc]

theorem target (x : Fin N → ℕ) (i : Fin N) (hs : small S x) :
    #((bucket N (x i + x i) x univ).image x) ≤ S := by
  let f := fun v : ℕ => x i + v
  have he : ((bucket N (x i + x i) x univ).image x).image f ⊆ support x i := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨(i,j),?_,rfl⟩
    simp only [bucket,mem_filter,mem_univ,true_and,pairValue,Nat.cast_add,add_assoc] at hj ⊢
    exact hj
  exact (card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => Nat.add_left_cancel h)).symm.le.trans ((card_le_card he).trans (hs i))

theorem other (x : Fin N → ℕ) (i : Fin N) (hs : small S x) :
    #((bucket N (x i) (fun j => x j + x j) univ).image (fun j => x j + x j)) ≤ S := by
  refine (card_le_card ?_).trans (hs i)
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨(j,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩

end MomentDecode
