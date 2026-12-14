import RationalMoments
import GlobalRecover
import Multiplicity

/-! Only the sorted distinct input keys and their counts enter the
moment computation. A second product tree supplies the denominator
moments for MomentTree.solve. -/
noncomputable section
namespace GlobalAccess
open Finset Multiplicity MomentSplit GlobalStep RationalMoments
variable {p N : ℕ} [Fact p.Prime]

def packet (p r u : ℕ) (s : Finset ℕ) (w : ℕ → ℕ) (h : ℕ) : Seq p :=
  moments r u s (fun z => (z / 2^h : ℕ)) (fun z => w z)

def all (p H B r u : ℕ) [Fact p.Prime] (s : Finset ℕ) (w : ℕ → ℕ) :=
  GlobalRecover.get H B (packet p r u s w)

theorem packed (x : Fin N → ℕ) (H T r u : ℕ) (hu : T ≤ r^u) :
    Valid x H T (packet p r u (support x) (mult x)) := by
  intro h _ t ht
  rw [packet,RationalMoments.correct _ _ _ _ _ _ (lt_of_lt_of_le (lt_min_iff.mp ht).1 hu)]
  have hi : ∀ i ∈ (univ : Finset (Fin N)), x i ∈ support x :=
    fun i h => mem_image_of_mem x h
  rw [← sum_fiberwise_of_maps_to hi]
  refine sum_congr rfl fun a _ => ?_
  unfold mult
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi' => by rw [digit,(mem_filter.mp hi').2]

theorem exact (x : Fin N → ℕ) (H B r u : ℕ) (hu : 6*B+1 ≤ r^u)
    (hn : N^2 < p) (hp : p ≤ 2^H) (hx : ∀ i j, x i + x j < p) :
    all p H B r u (support x) (mult x) = GlobalRecover.specification x B :=
  GlobalRecover.exact hn hp B (packed _ _ _ _ _ hu) hx

def baseline (p r u : ℕ) (s : Finset ℕ) :=
  moments r u s (fun z => z) (fun _ => 1 : Seq p)

theorem cancel (H r u : ℕ) (s : Finset ℕ) (f g : Seq p)
    (hs : #s ≤ 2^H) (hu : #s ≤ r^u) (hp : ∀ z ∈ s, z < p)
    (hm : Agrees (#s) g (samples s f))
    {z : ℕ} (hz : z ∈ s) :
    MomentTree.solve H s g (baseline p r u s) z = f z := by
  refine MomentTree.solve_eq H s _ _ _ (fun _ => 1) hs hp (by simp)
    (by simpa only [mul_one] using hm) ?_ z hz
  intro i hi
  rw [baseline,RationalMoments.correct _ _ _ _ _ _ (hi.trans_le hu)]
  rfl

end GlobalAccess
