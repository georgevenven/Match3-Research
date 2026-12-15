import Unique
import Workers

/-!
The quartic promise with arbitrary one-party summands. Every tested
input may have many witnesses at other targets. The score identity and
the sign are only needed where this particular target has at most one.
-/

noncomputable section
namespace Simultaneous
open Arithmetic.BMM
open Finset

variable {t : ℕ}

def innerPair (p : Fin (t/2) × Bool) : Fin t :=
  ⟨2 * p.1.val + p.2.toNat,by
    have := p.1.isLt
    cases h : p.2 <;> simp <;> omega⟩

lemma innerPair_inj : Function.Injective (innerPair (t := t)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hh := congrArg Fin.val h
  cases b <;> cases c <;> simp [innerPair] at hh ⊢ <;> omega

lemma square_pair_loss (ht : 70 ≤ t) : (t:ℝ)^2 * pairLoss (t/2) < 1 := by
  have ht' : (70:ℝ) ≤ t := by exact_mod_cast ht
  have hm : (t:ℝ) ≤ 2*((t/2:ℕ):ℝ)+1 := by exact_mod_cast (show t ≤ 2*(t/2)+1 by omega)
  have hp : 0 < ((t/2:ℕ):ℝ) - 1 := by linarith
  have h₁ : 64 * (t:ℝ) < ((t:ℝ)-3)^2 := by nlinarith [sq_nonneg ((t:ℝ)-70)]
  have h₂ : (t:ℝ)*4^2 < (((t/2:ℕ):ℝ)-1)^2 := by
    have hh := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ t - 3)
      (show (t:ℝ)-3 ≤ 2*(((t/2:ℕ):ℝ)-1) by linarith) 2
    linarith only [h₁,hh]
  have h₃ := pow_lt_pow_left₀ h₂ (by positivity) (show (2:ℕ) ≠ 0 by decide)
  unfold pairLoss
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [h₃]

def solo (z : Cell t) (X Y : BoolMatrix t) :=
  OneOrNone z (bit X) (bitT Y)

def flex (A : Cell t × Cell t → ℝ) (U V : BoolMatrix t → ℝ) : Func t :=
  fun X Y => U X + V Y + mixed A (bit X) (bitT Y)

def SoloCorrect (strict : Bool) (F : Cell t → Func t) :=
  ∀ z X Y, solo z X Y → (0 < F z X Y ↔ Accept (M t) strict (label t X Y) (.target z))

def SoloMixed (F : Cell t → Func t) (A : Coeff t) :=
  ∃ U V : Cell t → BoolMatrix t → ℝ, ∀ z X Y, solo z X Y → F z X Y = flex (A z) (U z) (V z) X Y

open scoped Classical in
def asBool (f : Cell t → ℝ) : BoolMatrix t := fun p => decide (f p = 1)

open scoped Classical in
def asBoolT (g : Cell t → ℝ) : BoolMatrix t := fun p => decide (g p.swap = 1)

theorem solo_threshold (ht : 2 ≤ t) {F : Cell t → Func t} {A : Coeff t} {strict : Bool}
    (hs : SoloCorrect strict F) (hm : SoloMixed F A) (z : Cell t) :
    UniqueThreshold z (A z) := by
  classical
  obtain ⟨U,V,h⟩ := hm
  refine ⟨fun f => U z (asBool f),fun g => V z (asBoolT g),?_⟩
  intro f g hf hg hq
  have hx : bit (asBool f) = f := by
    funext p
    rcases hf p with h|h <;> simp [bit,asBool,h]
  have hy : bitT (asBoolT g) = g := by
    funext p
    rcases hg p with h|h <;> simp [bitT,bit,asBoolT,h]
  have hz : solo z (asBool f) (asBoolT g) := by rwa [solo,hx,hy]
  have hh := hs z _ _ hz
  rw [h z _ _ hz,flex,hx,hy,accept_target_iff ht] at hh
  simpa only [freeScore,Hit,left,right,asBool,asBoolT,decide_eq_true_eq,Prod.swap_prod_mk]
    using hh

/-- Full rank for both conventions on the distinct-token Match3 family,
even if correctness and the structural identity only hold with ≤1 hit. -/
theorem quartic_unique (ht : 70 ≤ t) {F : Cell t → Func t} {A : Coeff t} {strict : Bool}
    (hs : SoloCorrect strict F) (hm : SoloMixed F A) : A.rank = t^2 := by
  have h := solo_threshold (by omega) hs hm
  have hn : 1 < Fintype.card (Fin (t/2)) := by rw [Fintype.card_fin]; omega
  have hh : Fintype.card (Cell t) = t^2 := by simp [Cell,sq]
  have hc : Fintype.card (Cell t) * pairLoss (Fintype.card (Fin (t/2))) < 1 := by
    rw [hh,Fintype.card_fin,Nat.cast_pow]
    exact square_pair_loss ht
  rw [unique_full id Function.injective_id A h innerPair innerPair_inj hn hc,hh]

lemma solo_singleton (z a : Cell t) (Y : BoolMatrix t) :
    solo z (singleton a) Y := by
  intro i j hi _ hj _
  simp [bit,Arithmetic.BMM.singleton_apply] at hi hj
  exact left_inj z (hi.trans hj.symm)

lemma solo_empty (z : Cell t) (Y : BoolMatrix t) :
    solo z (fun _ => false) Y := by
  intro i j hi
  simp [bit] at hi

theorem solo_diff {F : Cell t → Func t} {A : Coeff t} (hm : SoloMixed F A)
    (z : Cell t) (p : Cell t × Cell t) : diff (F z) p = A z p := by
  obtain ⟨U,V,h⟩ := hm
  let R := fun X Y => evaluate (A z) 0 0 0 X Y
  have hg (X Y : BoolMatrix t) (hq : solo z X Y) : F z X Y = U z X + V z Y + R X Y := by
    rw [h z X Y hq]
    simp [flex,R,evaluate,score,mixed]
  have he : diff (F z) p = diff R p := by
    simp only [diff,hg _ _ (solo_singleton _ _ _),hg _ _ (solo_empty _ _)]
    ring
  exact he.trans (diff_eval _ _ _ _ p)

variable {W : Type*} [Fintype W]

/-- Only the final map from common features to comparison scores is
linear. The individual features can depend arbitrarily on both inputs. -/
theorem quartic_unique_shared (ht : 70 ≤ t) {F : Cell t → Func t} {A : Coeff t}
    {strict : Bool} (hs : SoloCorrect strict F) (hm : SoloMixed F A)
    (C : Matrix (Cell t) W ℝ) (φ : W → Func t)
    (U V : Cell t → BoolMatrix t → ℝ)
    (h : ∀ z X Y, solo z X Y →
      F z X Y = U z X + V z Y + ∑ w, C z w * φ w X Y) :
    t^2 ≤ Fintype.card W := by
  let B : Matrix W (Cell t × Cell t) ℝ := Matrix.of (fun w p => diff (φ w) p)
  have he : A = C * B := by
    ext z p
    rw [← solo_diff hm,Matrix.mul_apply]
    simp only [B,Matrix.of_apply,diff,h z _ _ (solo_singleton _ _ _),h z _ _ (solo_empty _ _),
      mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    ring
  rw [← quartic_unique ht hs hm,he]
  exact (Matrix.rank_mul_le_left C B).trans (Matrix.rank_le_card_width C)

#print axioms innerPair_inj
#print axioms square_pair_loss
#print axioms solo_threshold
#print axioms quartic_unique
#print axioms solo_diff
#print axioms quartic_unique_shared

end Simultaneous
