import Mathlib.Analysis.Fourier.ZMod

/-!
For a row still without a singleton, bound a statistic computed solely
from the occupied buckets. No exact cardinality query on the row is used.
-/
noncomputable section
namespace BucketBound
open Finset
variable {V Y : Type} [DecidableEq Y] {d p : ℕ}

def fiber (S : Finset V) (f : V → Y) (y : Y) := S.filter fun v => f v = y

def energy (S : Finset V) (f : V → Y) := ∑ v ∈ S, #(fiber S f (f v))

def rate (p c : ℕ) := (p+c-1)/c

lemma bounds {c : ℕ} (hc : 0 < c) : p ≤ rate p c * c ∧ rate p c * c ≤ p+c := by
  have h := Nat.div_add_mod (p+c-1) c
  have h' := Nat.mod_lt (p+c-1) hc
  rw [Nat.mul_comm] at h
  unfold rate
  omega

theorem square (S : Finset V) (f : V → Y) :
    #S^2 ≤ #(S.image f) * energy S f := by
  have inS : ∀ v ∈ S, f v ∈ S.image f := fun _ hv => mem_image_of_mem f hv
  let freq := fun y => #(fiber S f y)
  have mass : ∑ y ∈ S.image f, freq y = #S := by
    simpa [freq,fiber] using sum_fiberwise_of_maps_to inS (fun _ => (1:ℕ))
  have sqr : ∑ y ∈ S.image f, freq y ^ 2 = energy S f := by
    unfold energy
    rw [← sum_fiberwise_of_maps_to inS]
    apply sum_congr rfl
    intro y _
    calc
      freq y ^ 2 = ∑ _v ∈ fiber S f y, freq y := by simp [sq,freq]
      _ = _ := by
        unfold fiber
        refine sum_congr rfl ?_
        intro v hv
        rw [(mem_filter.mp hv).2]
        rfl
  have h := sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1:ℕ)) freq
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mass,sqr] using h

lemma one (p : ℕ) (S : Finset V) (f : V → Y) (hs : S.Nonempty) :
    rate p #(S.image f) * #S^2 ≤ p * energy S f + #S^2 := by
  let c := #(S.image f)
  have hc : 0 < c := card_pos.mpr (hs.image f)
  have h := square S f
  have b := (bounds (p:=p) hc).2
  by_cases t : rate p c = 0
  · rw [t,zero_mul];exact Nat.zero_le _
  have u : (rate p c - 1) * c ≤ p := by
    rw [Nat.sub_mul,one_mul]
    omega
  have e : rate p c = (rate p c - 1)+1 := by omega
  change rate p c * #S^2 ≤ _
  calc
    _ = (rate p c - 1)*#S^2 + #S^2 := by conv => lhs; rw [e,add_mul,one_mul]
    _ ≤ (rate p c - 1)*(c*energy S f) + #S^2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ u) _

variable [NeZero p] {S : Finset V} {h : ZMod p → V → Y}

def NoSingle (S : Finset V) (h : ZMod p → V → Y) : Prop :=
  ∀ (a : ZMod p) y, #(fiber S (h a) y) ≠ 1

def Few (d : ℕ) (S : Finset V) (h : ZMod p → V → Y) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → #(univ.filter fun a => h a v = h a w) ≤ d

lemma many (hf : Few d S h) (hn : NoSingle S h) {v : V} (hv : v ∈ S) :
    ∑ a, #(fiber S (h a) (h a v)) ≤ 2*d*#S := by
  have lo : p*2 ≤ ∑ a, #(fiber S (h a) (h a v)) := by
    have u : (∑ _a : ZMod p, (2:ℕ)) ≤ ∑ a, #(fiber S (h a) (h a v)) := by
      refine sum_le_sum ?_
      intro a _
      have ht : 0 < #(fiber S (h a) (h a v)) :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨hv,rfl⟩⟩
      have := hn a (h a v)
      omega
    simpa [ZMod.card] using u
  have hi : ∑ a, #(fiber S (h a) (h a v)) ≤ p+#S*d := by
    classical
    unfold fiber
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ w ∈ S, ((if w = v then p else 0) + d) := by
        refine sum_le_sum ?_
        intro w hw
        by_cases he : w = v
        · simp [he,ZMod.card]
        rw [if_neg he,zero_add,← card_filter]
        exact hf w hw v hv he
      _ = p+#S*d := by simp [sum_add_distrib,hv]
  rw [mul_assoc,mul_comm d #S]
  omega

theorem aggregate (hs : S.Nonempty) (hf : Few d S h) (hn : NoSingle S h) :
    ∑ a, rate p #(S.image (h a)) ≤ p*(2*d+1) := by
  have h0 : 0 < #S := card_pos.mpr hs
  have total : ∑ a, energy S (h a) ≤ 2*d*#S^2 := by
    unfold energy
    rw [sum_comm]
    calc
      _ ≤ ∑ _v ∈ S, 2*d*#S := sum_le_sum fun _ hv => many hf hn hv
      _ = _ := by simp only [sum_const,smul_eq_mul]; ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < #S^2 by positivity)
  calc
    _ = ∑ a, rate p #(S.image (h a)) * #S^2 := sum_mul _ _ _
    _ ≤ ∑ a, (p*energy S (h a) + #S^2) := sum_le_sum fun a _ => one p S (h a) hs
    _ ≤ p*(2*d*#S^2) + p*#S^2 := by
      rw [sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ total) _
    _ = _ := by ring

end BucketBound
