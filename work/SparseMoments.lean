import Mathlib.Analysis.Fourier.ZMod

/-!
Recovery of an unknown sparse histogram over `ZMod p` from finite-field power-sum moments
modulo a prime `p`.
-/
noncomputable section

namespace SparseMoments

open Finset

variable {p S : ℕ} [Fact p.Prime] {A : Type}

def data (p S : ℕ) (D : Finset A) (x : A → ℕ) (t : Fin (2 * S)) : ZMod p :=
  ∑ j ∈ D, (x j : ZMod p) ^ t.val

private def Valid (p S : ℕ) (m : Fin (2 * S) → ZMod p) (f : ZMod p → ℕ) : Prop :=
  ∃ s : Finset (ZMod p),
    #s ≤ S ∧
    (∀ a, f a ≠ 0 → a ∈ s) ∧
    (∀ a, f a < p) ∧
    (∀ t : Fin (2 * S), ∑ a ∈ s, (f a : ZMod p) * a ^ t.val = m t)

def decode (p S : ℕ) (m : Fin (2 * S) → ZMod p) (z : ℕ) : ℕ :=
  letI := Classical.propDecidable
  if h : ∃ f : ZMod p → ℕ, Valid p S m f then
    Classical.choose h (z : ZMod p)
  else
    0

private lemma eq_zero_of_moment_sum_eq_zero :
    ∀ (s : Finset (ZMod p)) (c : ZMod p → ZMod p),
      (∀ t < #s, ∑ a ∈ s, c a * a ^ t = 0) →
      ∀ a ∈ s, c a = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c _ a ha
    simp at ha
  | @insert b s hbs ih =>
    intro c hc
    have hc' : ∀ t < #s, ∑ a ∈ s, (c a * (a - b)) * a ^ t = 0 := by
      intro t ht
      have h1 := hc (t + 1) (by rw [card_insert_of_notMem hbs]; omega)
      have h0 := hc t (by rw [card_insert_of_notMem hbs]; omega)
      rw [sum_insert hbs] at h1 h0
      have hdiff :
          (c b * b ^ (t + 1) + ∑ a ∈ s, c a * a ^ (t + 1)) -
            b * (c b * b ^ t + ∑ a ∈ s, c a * a ^ t) = 0 := by
        rw [h1, h0, mul_zero, sub_zero]
      have hrewrite :
          (c b * b ^ (t + 1) + ∑ a ∈ s, c a * a ^ (t + 1)) -
            b * (c b * b ^ t + ∑ a ∈ s, c a * a ^ t) =
          ∑ a ∈ s, (c a * (a - b)) * a ^ t := by
        rw [mul_add, mul_sum]
        have hcancel : c b * b ^ (t + 1) - b * (c b * b ^ t) = 0 := by
          rw [pow_succ]; ring
        rw [add_sub_add_comm, hcancel, zero_add, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [pow_succ]; ring
      rw [← hrewrite, hdiff]
    have hs0 : ∀ a ∈ s, c a = 0 := by
      intro a ha
      have hmul := ih (fun a => c a * (a - b)) hc' a ha
      have hne : a - b ≠ 0 := sub_ne_zero.mpr (fun hab => hbs (hab ▸ ha))
      exact (mul_eq_zero.mp hmul).resolve_right hne
    have hb0 : c b = 0 := by
      have h0 := hc 0 (by rw [card_insert_of_notMem hbs]; omega)
      rw [sum_insert hbs] at h0
      have hsum : ∑ a ∈ s, c a * a ^ 0 = 0 :=
        sum_eq_zero fun a ha => by rw [hs0 a ha, zero_mul]
      rw [hsum, pow_zero, mul_one, add_zero] at h0
      exact h0
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hb0
    · exact hs0 a ha

private lemma valid_unique {m : Fin (2 * S) → ZMod p} {f g : ZMod p → ℕ}
    (hf : Valid p S m f) (hg : Valid p S m g) :
    ∀ a : ZMod p, f a = g a := by
  rcases hf with ⟨sf, hsf_card, hsf_supp, hsf_lt, hsf_mom⟩
  rcases hg with ⟨sg, hsg_card, hsg_supp, hsg_lt, hsg_mom⟩
  let s : Finset (ZMod p) := sf ∪ sg
  have hs_card : #s ≤ 2 * S := by
    calc
      #s ≤ #sf + #sg := card_union_le sf sg
      _ ≤ S + S := Nat.add_le_add hsf_card hsg_card
      _ = 2 * S := (two_mul S).symm
  have hmoments : ∀ t < #s, ∑ a ∈ s, ((f a : ZMod p) - (g a : ZMod p)) * a ^ t = 0 := by
    intro t ht
    let t' : Fin (2 * S) := ⟨t, lt_of_lt_of_le ht hs_card⟩
    have hsum_f : ∑ a ∈ s, (f a : ZMod p) * a ^ t = m t' := by
      rw [← hsf_mom t']
      refine (sum_subset subset_union_left ?_).symm
      intro a _ ha
      have hfa : f a = 0 := by
        by_contra hne
        exact ha (hsf_supp a hne)
      simp [hfa]
    have hsum_g : ∑ a ∈ s, (g a : ZMod p) * a ^ t = m t' := by
      rw [← hsg_mom t']
      refine (sum_subset subset_union_right ?_).symm
      intro a _ ha
      have hga : g a = 0 := by
        by_contra hne
        exact ha (hsg_supp a hne)
      simp [hga]
    calc
      ∑ a ∈ s, ((f a : ZMod p) - (g a : ZMod p)) * a ^ t
          = ∑ a ∈ s, ((f a : ZMod p) * a ^ t - (g a : ZMod p) * a ^ t) := by
            refine sum_congr rfl fun a _ => sub_mul _ _ _
      _ = (∑ a ∈ s, (f a : ZMod p) * a ^ t) - (∑ a ∈ s, (g a : ZMod p) * a ^ t) :=
            sum_sub_distrib _ _
      _ = 0 := by rw [hsum_f, hsum_g, sub_self]
  have hzero : ∀ a ∈ s, (f a : ZMod p) - (g a : ZMod p) = 0 :=
    eq_zero_of_moment_sum_eq_zero s (fun a => (f a : ZMod p) - (g a : ZMod p)) hmoments
  intro a
  by_cases ha : a ∈ s
  · have hcast : (f a : ZMod p) = (g a : ZMod p) := sub_eq_zero.mp (hzero a ha)
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (hsf_lt a), ZMod.val_natCast_of_lt (hsg_lt a)] at hval
  · have hfa : f a = 0 := by
      by_contra hne
      exact ha (mem_union_left sg (hsf_supp a hne))
    have hga : g a = 0 := by
      by_contra hne
      exact ha (mem_union_right sf (hsg_supp a hne))
    rw [hfa, hga]

private lemma sum_pow_eq_sum_fiber (D : Finset A) (s : Finset (ZMod p)) (x : A → ℕ)
    (hs : ∀ j ∈ D, (x j : ZMod p) ∈ s) (t : ℕ) :
    ∑ j ∈ D, (x j : ZMod p) ^ t =
      ∑ a ∈ s, ((D.filter (fun j => (x j : ZMod p) = a)).card : ZMod p) * a ^ t := by
  rw [← sum_fiberwise_of_maps_to hs (fun j => (x j : ZMod p) ^ t)]
  refine sum_congr rfl fun a _ => ?_
  trans ∑ _j ∈ D.filter (fun j => (x j : ZMod p) = a), a ^ t
  · refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  · rw [sum_const, nsmul_eq_mul]

theorem recover (D : Finset A) (x : A → ℕ) (hd : #D < p)
    (hx : ∀ j ∈ D, x j < p) (hs : #(D.image x) ≤ S) (z : ℕ) (hz : z < p) :
    decode p S (data p S D x) z = ∑ j ∈ D, if x j = z then 1 else (0 : ℕ) := by
  let f : ZMod p → ℕ := fun a => (D.filter (fun j => (x j : ZMod p) = a)).card
  have hf : Valid p S (data p S D x) f := by
    let s : Finset (ZMod p) := D.image (fun j => (x j : ZMod p))
    refine ⟨s, ?_, ?_, ?_, ?_⟩
    · have hs_eq : s = (D.image x).image (Nat.cast : ℕ → ZMod p) := by
        ext a
        simp [s]
      rw [hs_eq]
      exact card_image_le.trans hs
    · intro a ha
      have hpos : 0 < (D.filter (fun j => (x j : ZMod p) = a)).card := Nat.pos_of_ne_zero ha
      rcases card_pos.mp hpos with ⟨j, hj⟩
      rcases mem_filter.mp hj with ⟨hjD, hxj⟩
      exact mem_image.mpr ⟨j, hjD, hxj⟩
    · intro a
      exact lt_of_le_of_lt (card_filter_le D (fun j => (x j : ZMod p) = a)) hd
    · intro t
      have hmem : ∀ j ∈ D, (x j : ZMod p) ∈ s := fun j hj => mem_image.mpr ⟨j, hj, rfl⟩
      exact (sum_pow_eq_sum_fiber D s x hmem t.val).symm
  have hex : ∃ g : ZMod p → ℕ, Valid p S (data p S D x) g := ⟨f, hf⟩
  have hdec : decode p S (data p S D x) z = f (z : ZMod p) := by
    unfold decode
    rw [dif_pos hex]
    exact valid_unique (Classical.choose_spec hex) hf (z : ZMod p)
  rw [hdec]
  dsimp only [f]
  rw [card_filter]
  refine sum_congr rfl fun j hj => ?_
  have hiff : (x j : ZMod p) = (z : ZMod p) ↔ x j = z := by
    constructor
    · intro hcast
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (hx j hj), ZMod.val_natCast_of_lt hz] at hval
    · intro heq
      rw [heq]
  simp [hiff]

end SparseMoments
