import IsolateMass
import RepeatBound

/-!
Each random draw is one *shared* affine map. The dyadic intervals for
different levels can be correlated. Only successive draws are independent.
-/
noncomputable section
namespace AffineSample
open Finset AffineMasks AffineLoss
open scoped Classical
variable {p D N : ℕ} [Fact p.Prime]

def initial (p t : ℕ) : Finset (ZMod p) := (range t).image Nat.cast

theorem inj {S : Finset ℕ} (hs : ∀ v ∈ S, v < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) S := by
  intro v hv w hw h
  have z := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hs v hv),ZMod.val_natCast_of_lt (hs w hw)] at z
  exact z

theorem size {t : ℕ} (ht : t ≤ p) : #(initial p t) = t := by
  unfold initial
  rw [card_image_of_injOn (inj fun _ hv => (mem_range.mp hv).trans_le ht),card_range]

def mark (u : Draw p) (j v : ℕ) : Bool :=
  decide (hit (initial p (2^j)) (v : ZMod p) u = 1)

def part (S : Finset ℕ) (u : Draw p) (j : ℕ) :=
  S.filter fun v => mark u j v = true

theorem slice {S : Finset ℕ} (hs : ∀ v ∈ S, v < p) (u : Draw p) (j : ℕ) :
    #(part S u j) = count (initial p (2^j)) (S.image Nat.cast) u := by
  rw [count,sum_image (inj hs),part,card_filter]
  refine sum_congr rfl ?_
  intro v _
  simp only [mark,decide_eq_true_eq,hit]
  split <;> simp

def bad (p D : ℕ) (S : Finset ℕ) [Fact p.Prime] : Finset (Draw p) :=
  univ.filter fun u => S.Nonempty ∧ ∀ j : Fin (D+1), #(part S u j.val) ≠ 1

theorem one {S : Finset ℕ} (hs : ∀ v ∈ S, v < p)
    (hn : 3*#S ≤ p) (hd : p ≤ 2^D) :
    #(bad p D S) * 9 ≤ 7*Fintype.card (Draw p) := by
  rw [AffineMasks.size,Nat.mul_comm _ 9]
  by_cases e : S.Nonempty
  · have pos := card_pos.mpr e
    obtain ⟨j,hl,hu⟩ := IsolateMass.level pos hn hd
    have hpow : 2^j.val ≤ p := by
      have m : 2^j.val ≤ 2^j.val*#S := Nat.le_mul_of_pos_right _ pos
      omega
    let B := initial p (2^j.val)
    let T := S.image (Nat.cast : ℕ → ZMod p)
    have ht : #B*#T = 2^j.val*#S := by rw [show #B=2^j.val from size hpow,
      show #T = #S from card_image_of_injOn (inj hs)]
    have sub : bad p D S ⊆ (univ.filter fun u : Draw p => count B T u ≠ 1) := by
      intro u h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have z := (mem_filter.mp h).2.2 j
      rw [slice hs] at z
      exact z
    exact (Nat.mul_le_mul_left 9 (card_le_card sub)).trans
      (IsolateMass.bad B T (by rw [ht]; exact hl) (by rw [ht]; exact hu))
  · simp [bad,e]

theorem all_rows (S : Fin N → Finset ℕ) (hs : ∀ i, ∀ v ∈ S i, v < p)
    (hn : ∀ i, 3*#(S i) ≤ p) (hd : p ≤ 2^D) (r : ℕ) :
    #(RepeatBound.fail (fun i => bad p D (S i)) r) * 9^r ≤
      N*7^r*(Fintype.card (Draw p))^r :=
  RepeatBound.bound _ _ (fun i => one (hs i) (hn i) hd)

end AffineSample
