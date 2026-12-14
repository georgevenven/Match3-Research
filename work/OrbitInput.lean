import OrbitCount
import Anchored

/-! Transport the abstract places to a sequence, split between two
parties, with a fixed zero target and exactly D distinct symbols. -/
noncomputable section
namespace OrbitInput
open Finset OrbitFrame OrbitCount DisjointCounts RealLower CountOracle
open scoped Classical
variable {N M D n : ℕ} [NeZero N]

def line (f : Frame N M D n) (a b : Bits n) : Fin N → ZMod M :=
  values f a b ∘ order f

def left (f : Frame N M D n) (a : Bits n) := line f a (fun _ => false)
def right (f : Frame N M D n) (b : Bits n) := line f (fun _ => false) b

def owner (f : Frame N M D n) : Place f → Bool
  | .inr (.inl _) => true
  | _ => false

def part (f : Frame N M D n) := univ.filter (fun j => owner f (order f j) = true)

theorem split (f : Frame N M D n) (a b : Bits n) :
    assemble (part f) (left f) (right f) a b = line f a b := by
  funext j
  simp only [assemble,part,mem_filter,mem_univ,true_and,left,right,line,Function.comp_apply]
  rcases order f j with k | (k|k) <;> simp [owner] <;> rfl

theorem first (f : Frame N M D n) (a b : Bits n) : line f a b 0 = 0 := by
  rw [line,Function.comp_apply,OrbitFrame.first]
  rfl

theorem image (f : Frame N M D n) (a b : Bits n) :
    univ.image (line f a b) = f.fixed ∪ univ.image (OrbitTags.val M a b) := by
  rw [line,← image_image,image_univ_of_surjective (order f).surjective]
  ext z
  simp only [mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨(u|u)|i,rfl⟩
    · exact .inl u.2
    · exact .inl f.target
    · exact .inr ⟨i,rfl⟩
  · rintro (hz|⟨i,rfl⟩)
    · exact ⟨.inl (.inl ⟨z,hz⟩),rfl⟩
    · exact ⟨.inr i,rfl⟩

variable [NeZero M]

theorem diversity (f : Frame N M D n) (a b : Bits n) :
    #(Multiplicity.support (ZMod.val ∘ line f a b)) = D := by
  rw [Multiplicity.support,← image_image,card_image_of_injective _ (ZMod.val_injective M),OrbitInput.image]
  exact f.distinct _ _

theorem hit (x y : ZMod M) : (x.val + y.val)%M = 0 ↔ x+y=0 := by
  rw [← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff,Nat.cast_add,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem count (f : Frame N M D n) (d : Bool) (a b : Bits n) :
    spec (policy d) M (ZMod.val ∘ line f a b) 0 = OrbitCount.total f d a b := by
  have he (j k : Fin N) :
      (if policy d 0 j k ∧ add (ZMod.val ∘ line f a b) 0 j k % M = 0 then 1 else (0:ℕ)) =
        term f d a b (order f j) (order f k) := by
    simp only [policy,add,Function.comp_apply,OrbitInput.first,ZMod.val_zero,zero_add,hit,term,
      ← OrbitFrame.first,ne_eq,Equiv.apply_eq_iff_eq]
    rfl
  unfold spec qty
  dsimp only
  -- Each entry is transported before the two finite sums are reindexed.
  have hm (j) : (∑ k, if policy d 0 j k ∧ add (ZMod.val ∘ line f a b) 0 j k % M = 0 then 1 else (0:ℕ)) =
      ∑ k, term f d a b (order f j) k := by
    exact (sum_congr rfl (fun k _ => he j k)).trans ((order f).sum_comp _)
  apply Eq.trans _ ((order f).sum_comp (fun i => ∑ k, term f d a b i k))
  apply sum_congr rfl
  intro j _
  rw [← hm]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> rfl

end OrbitInput
