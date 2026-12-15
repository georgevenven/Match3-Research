import PairLift

/-!
Real mixed thresholds with arbitrary one-party summands. The hypothesis
only concerns inputs with at most one witness at the particular output.
-/

noncomputable section
namespace Simultaneous
open Finset

variable {I J K L Z : Type*}

def OneOrNone (z : I × J) (f : I × L → ℝ) (g : J × L → ℝ) :=
  ∀ i j, f (left z i) = 1 → g (right z i) = 1 →
    f (left z j) = 1 → g (right z j) = 1 → i = j

lemma choose_witness {e : K × Bool → L} (he : Function.Injective e)
    {z : I × J} {a : I × K → ℝ} {b : J × K → ℝ} {k : K}
    (hx : a (left z k) = 1) (hy : b (right z k) = 1)
    (h0 : ∀ l, l ≠ k → a (left z l) = 0 ∨ b (right z l) = 0) (s t : Bool) (i : L) :
    chooseBits e a s (left z i) = 1 ∧ chooseBits e b t (right z i) = 1 ↔
      s = t ∧ i = e (k,s) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    by_cases hr : i ∈ Set.range e
    · obtain ⟨⟨l,c⟩,rfl⟩ := hr
      change chooseBits e a s (slot e (left z l,c)) = 1 at h₁
      change chooseBits e b t (slot e (right z l,c)) = 1 at h₂
      rw [choose_on he] at h₁ h₂
      by_cases hl : l = k
      · subst l
        cases s <;> cases t <;> cases c <;> simp [hx,hy] at h₁ h₂ ⊢ <;> linarith
      · rcases h0 l hl with h|h
        · cases s <;> cases c <;> norm_num [h] at h₁
        · cases t <;> cases c <;> norm_num [h] at h₂
    · have hh : left z i ∉ Set.range (slot (I := I) e) := by
        rintro ⟨⟨⟨_,l⟩,c⟩,hp⟩
        exact hr ⟨(l,c),congrArg Prod.snd hp⟩
      rw [choose_out e a s _ hh] at h₁
      norm_num at h₁
  · rintro ⟨rfl,rfl⟩
    change chooseBits e a s (slot e (left z k,s)) = 1 ∧
      chooseBits e b s (slot e (right z k,s)) = 1
    simp [choose_on he,hx,hy]

variable [Fintype I] [Fintype J] [Fintype L] [Fintype K] [Fintype Z]

def freeScore (A : (I × L) × (J × L) → ℝ) (U : (I × L → ℝ) → ℝ)
    (V : (J × L → ℝ) → ℝ) (f : I × L → ℝ) (g : J × L → ℝ) :=
  U f + V g + mixed A f g

lemma free_difference (A : (I × L) × (J × L) → ℝ) (U : (I × L → ℝ) → ℝ)
    (V : (J × L → ℝ) → ℝ) (f f' : I × L → ℝ) (g g' : J × L → ℝ) :
    freeScore A U V f g + freeScore A U V f' g' -
    freeScore A U V f g' - freeScore A U V f' g = mixed A (f-f') (g-g') := by
  simp only [freeScore,mixed,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

def UniqueThreshold (z : I × J) (A : (I × L) × (J × L) → ℝ) :=
  ∃ U V, ∀ f g, binary f → binary g → OneOrNone z f g →
    (0 < freeScore A U V f g ↔ Hit (left z) (right z) f g)

theorem UniqueThreshold.isolated {e : K × Bool → L} (he : Function.Injective e)
    {z : I × J} {A : (I × L) × (J × L) → ℝ} (h : UniqueThreshold z A) :
    Isolated z (paired e A) := by
  intro k a b ha hb hx hy h0
  obtain ⟨U,V,h⟩ := h
  have hc (s t : Bool) : 0 < freeScore A U V (chooseBits e a s) (chooseBits e b t) ↔ s = t := by
    have hh := choose_witness he hx hy h0 s t
    have ho : OneOrNone z (chooseBits e a s) (chooseBits e b t) := by
      intro i j hi hi' hj hj'
      exact ((hh i).mp ⟨hi,hi'⟩).2.trans ((hh j).mp ⟨hj,hj'⟩).2.symm
    rw [h _ _ (binary_choose _ _ _) (binary_choose _ _ _) ho]
    simp only [Hit,hh]
    exact ⟨fun ⟨_,h₁,_⟩ => h₁,fun h₁ => ⟨_,h₁,rfl⟩⟩
  have hp := (hc true true).mpr rfl
  have hq := (hc false false).mpr rfl
  have hr := not_lt.mp (mt (hc true false).mp (by decide))
  have hs := not_lt.mp (mt (hc false true).mp (by decide))
  rw [← mixed_delta he A ha hb,deltaBits,deltaBits,← free_difference A U V]
  linarith only [hp,hq,hr,hs]

theorem unique_rank (f : Z → I × J) (hf : Function.Injective f)
    (M : Mixed I J L Z) (h : ∀ i, UniqueThreshold (f i) (M i))
    (e : K × Bool → L) (he : Function.Injective e) (hn : 1 < Fintype.card K) :
    (Fintype.card Z : ℝ) ≤ M.rank + Fintype.card Z * pairLoss (Fintype.card K) := by
  classical
  refine (isolated_rank _ hf (pairMatrix e M) (fun i => (h i).isolated he) hn).trans ?_
  gcongr
  exact pair_rank_le e M

theorem unique_full (f : Z → I × J) (hf : Function.Injective f)
    (M : Mixed I J L Z) (h : ∀ i, UniqueThreshold (f i) (M i))
    (e : K × Bool → L) (he : Function.Injective e) (hn : 1 < Fintype.card K)
    (hs : Fintype.card Z * pairLoss (Fintype.card K) < 1) :
    M.rank = Fintype.card Z := by
  refine le_antisymm (Matrix.rank_le_card_height M) ?_
  have hr := unique_rank f hf M h e he hn
  by_contra! ht
  have hcast : (M.rank : ℝ) + 1 ≤ Fintype.card Z := by exact_mod_cast ht
  linarith

#print axioms choose_witness
#print axioms free_difference
#print axioms UniqueThreshold.isolated
#print axioms unique_rank
#print axioms unique_full

end Simultaneous
