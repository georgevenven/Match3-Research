import DoubleMoments
import PrefixSums

/-! A certified step of a binary sumset reconstruction. The decoder
only queries moments and evaluates the entries in the candidate list. -/
noncomputable section
namespace GlobalStep
open Finset MomentSplit DoubleMoments
variable {p N : ℕ} [Fact p.Prime]

def digit (x : Fin N → ℕ) (h : ℕ) (i : Fin N) := x i / 2^h
def keys (x : Fin N → ℕ) (h : ℕ) := univ.image (pairs (digit x h))

def expand (p : ℕ) (s : Finset ℕ) :=
  ((range 3 ×ˢ s).image fun a => 2*a.2 + a.1).filter (· < p)

structure Table where
  active : Finset ℕ
  value : ℕ → ℕ

def truth (x : Fin N → ℕ) (h : ℕ) : Table :=
  ⟨keys x h,counts (pairs (digit x h))⟩

def step (H : ℕ) (c : Finset ℕ) (m : Seq p) : Table :=
  let w := DoubleMoments.read H c m
  ⟨c.filter fun a => w a ≠ 0, w⟩

theorem bound (s : Finset ℕ) (p : ℕ) : #(expand p s) ≤ 3 * #s := by
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

theorem coarse (x : Fin N → ℕ) (h : ℕ) : #(keys x h) ≤ 2 * #(keys x 0) :=
  PrefixSums.coarse (univ : Finset (Fin N × Fin N)) (fun a => x a.1) (fun a => x a.2) h

theorem base {H : ℕ} (x : Fin N → ℕ) (hx : ∀ i, x i < 2^H) : keys x H ⊆ {0} := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  simp [pairs,digit,Nat.div_eq_of_lt (hx _)]

theorem covers (x : Fin N → ℕ) (h p : ℕ) (hx : ∀ i j, x i + x j < p) :
    keys x h ⊆ expand p (keys x (h+1)) := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  refine mem_filter.mpr ⟨?_,lt_of_le_of_lt
    (Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)) (hx a.1 a.2)⟩
  refine mem_image.mpr ⟨(digit x h a.1 % 2 + digit x h a.2 % 2, pairs (digit x (h+1)) a),
    mem_product.mpr ⟨mem_range.mpr (by omega),mem_image_of_mem _ (mem_univ _)⟩,?_⟩
  dsimp [pairs,digit]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

def Valid (x : Fin N → ℕ) (H T : ℕ) (m : ℕ → Seq p) :=
  ∀ h ≤ H, ∀ j < min T p, m h j = ∑ i, (digit x h i : ZMod p)^j

theorem correct {H h T : ℕ} {x : Fin N → ℕ} {m : ℕ → Seq p} (hn : N^2 < p)
    (hp : p ≤ 2^H) (hm : Valid x H T m) (hh : h ≤ H)
    (c : Finset ℕ) (ht : #c ≤ T) (hc : c ⊆ range p) (he : keys x h ⊆ c) :
    step H c (m h) = truth x h := by
  have hcp : #c ≤ p := by simpa using card_le_card hc
  have hall (i) : pairs (digit x h) i ∈ c := he (mem_image_of_mem _ (mem_univ _))
  have hr : DoubleMoments.read H c (m h) = counts (pairs (digit x h)) :=
    funext (DoubleMoments.correct H c _ _ hn (hcp.trans hp)
      (fun _ ha => mem_range.mp (hc ha)) hall (fun j hj => hm h hh j (by omega)))
  unfold step truth
  simp only [hr,Table.mk.injEq,and_true]
  ext z
  simp only [mem_filter,counts,← Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty,
    mem_univ,true_and,keys,mem_image]
  exact ⟨fun hu => hu.2,fun hz => ⟨he (by simpa [keys] using hz),hz⟩⟩

end GlobalStep
