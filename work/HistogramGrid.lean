import GridVisible
import HistogramMatrix

/-! The same hard family under internal grid rounding. -/
noncomputable section
namespace HistogramGrid
open Finset OrbitFrame DisjointCounts OrbitCount RealLower CountOracle GridVisible HistogramLower
variable {N M D H m p : ℕ} [NeZero N] [NeZero M]

theorem lower (hd : 1 ≤ D) (hn : D ≤ N) (hm : D ≤ M) (d : Bool)
    (A : GridVisible.Layer N H m (ZMod M))
    (hb : ∀ x, promised D x → fits p A x)
    (hc : ∀ x, promised D x → A.out (result A x) = spec (policy d) M (ZMod.val ∘ x) 0) :
    HistogramGap.size N M D ≤ 12*H*(m+1)*(p+Nat.clog 2 N+2)+6 := by
  obtain ⟨f⟩ := supply hd hn hm
  have h : OrbitFrame.bits N M D ≤ 2*H*(m+1)*(p+Nat.clog 2 N+2) := by
    apply GridVisible.lower (OrbitInput.part f) (OrbitInput.left f) (OrbitInput.right f) A
      (fun c => baseline f d < c)
    · intro a b
      rw [OrbitInput.split]
      exact hb _ ⟨OrbitInput.first f a b,OrbitInput.diversity f a b⟩
    · intro a b
      rw [OrbitInput.split,hc _ ⟨OrbitInput.first f a b,OrbitInput.diversity f a b⟩,OrbitInput.count]
      exact OrbitCount.detect f d a b
  rw [show 12*H*(m+1)*(p+Nat.clog 2 N+2) = 6*(2*H*(m+1)*(p+Nat.clog 2 N+2)) by ring]
  unfold OrbitFrame.bits at h
  omega

omit [NeZero M] in
theorem budget (D : ℕ) (A : GridVisible.Layer N H m (ZMod M))
    {L : ℕ} (hl : 2 ≤ L) (hr : A.R = (2:ℝ)^L)
    (ht : ∀ x, promised D x → ∀ h j, A.t h j (x j) ≤ 0)
    (hv : ∀ x, promised D x → ∀ h c j, |A.v h c j (x j)| ≤ 4*A.R^2) :
    ∀ x, promised D x → fits (384*L) A x := by
  intro x hx
  exact ⟨fun h j => HeadWords.mass hl hr (ht x hx h j),
    fun h c j => HeadWords.term hl hr (fun k => A.t h k (x k)) (fun k => A.v h c k (x k))
      (hv x hx h c) j⟩

end HistogramGrid
