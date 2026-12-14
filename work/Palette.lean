import PaletteLayer
import BlockIndex

/-!
A finite lookup reconstructs the sorted set of high digits from the
rounded, simultaneous modular moment measurements. Lookup complexity
is not charged in the unrestricted local-map model.
-/
noncomputable section
namespace Palette
open Finset PaletteMoments PaletteLayer BlockIndex FourierLayer
open scoped Classical
variable {N K Q p L : ℕ}

def table (N Q p K : ℕ) (m : Fin (2*K) → ZMod p) : Finset ℕ :=
  if h : ∃ y : Fin N → ℕ, (∀ i, y i < Q) ∧ #(univ.image y) ≤ K ∧ samples p K y = m then
    univ.image (Classical.choose h)
  else ∅

theorem table_eq [Fact p.Prime] (hn : N < p) (hq : Q ≤ p)
    (x : Fin N → ℕ) (hx : ∀ i, x i < Q) (hk : #(univ.image x) ≤ K) :
    table N Q p K (samples p K x) = univ.image x := by
  have h : ∃ y : Fin N → ℕ, (∀ i, y i < Q) ∧ #(univ.image y) ≤ K ∧
      samples p K y = samples p K x := ⟨x,hx,hk,rfl⟩
  rw [table,dif_pos h]
  obtain ⟨hy,hky,he⟩ := Classical.choose_spec h
  exact recover hn hq _ _ hy hx hky hk he

def listOf (K : ℕ) (S : Finset ℕ) (a : Fin K) := atRank S a.val

def covers (D : Fin K → ℕ) (x : Fin N → ℕ) (Q : ℕ) : Prop :=
  (∀ a, D a < Q) ∧ ∀ i, ∃ a, D a = x i

theorem covers_list (hq : 0 < Q) (x : Fin N → ℕ) (hx : ∀ i, x i < Q)
    (hk : #(univ.image x) ≤ K) : covers (listOf K (univ.image x)) x Q := by
  let S := univ.image x
  constructor
  · intro a
    by_cases h : a.val < #S
    · obtain ⟨i,_,he⟩ := mem_image.mp (point h).1
      exact (show listOf K S a = x i from he.symm).trans_lt (hx i)
    · change atRank S a.val < Q
      rw [atRank,dif_neg h]
      exact hq
  · intro i
    have hi : x i ∈ S := mem_image_of_mem _ (mem_univ i)
    have hr := rank_lt hi
    exact ⟨⟨rank S (x i),hr.trans_le hk⟩,inj (point hr).1 hi (point hr).2⟩

def pick [NeZero K] (D : Fin K → ℕ) (a : ℕ) : Fin K :=
  if h : ∃ i, D i = a then Classical.choose h else 0

theorem hit [NeZero K] {D : Fin K → ℕ} {x : Fin N → ℕ} (h : covers D x Q)
    (i : Fin N) : D (pick D (x i)) = x i := by
  rw [pick,dif_pos (h.2 i)]
  exact Classical.choose_spec (h.2 i)

def recoverAt (N Q p : ℕ) (y : Reply K) : Fin K → ℕ :=
  listOf K (table N Q p K (sums N p y))

theorem discover [Fact p.Prime] (mode : Mode) (hL : 2 ≤ L) (hn : N < p)
    (hp : p ≤ 2^L) (hq : Q ≤ p) (K : ℕ) (x h : Fin N → ℕ)
    (hx : ∀ j, x j ≤ 2^L) (hh : ∀ j, h j < Q) (hk : #(univ.image h) ≤ K)
    (i : Fin N) :
    token (run mode L p K x h i) = x i ∧
    recoverAt N Q p (run mode L p K x h i) = listOf K (univ.image h) := by
  obtain ⟨h₁,h₂⟩ := correct mode hL (hn.le.trans hp) hp K x h hx i
  rw [recoverAt,h₂,table_eq hn hq h hh hk]
  exact ⟨h₁,rfl⟩

end Palette
