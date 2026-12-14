import Mathlib.Analysis.Fourier.ZMod

/-!
Recovery of an unknown bounded-cardinality palette over a large alphabet from
finite-field power-sum moments modulo a prime `p`.
-/
noncomputable section

namespace PaletteMoments

open Finset

variable {N K Q p : ℕ} [Fact p.Prime]

def samples (p K : ℕ) (x : Fin N → ℕ) (t : Fin (2 * K)) : ZMod p :=
  ∑ j, (x j : ZMod p) ^ t.val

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

private lemma sum_pow_eq_sum_fiber (s : Finset (ZMod p)) (x : Fin N → ℕ)
    (hs : ∀ j : Fin N, (x j : ZMod p) ∈ s) (t : ℕ) :
    ∑ j : Fin N, (x j : ZMod p) ^ t =
      ∑ a ∈ s, ((univ.filter (fun j : Fin N => (x j : ZMod p) = a)).card : ZMod p) * a ^ t := by
  rw [← sum_fiberwise_of_maps_to (fun j _ => hs j) (fun j => (x j : ZMod p) ^ t)]
  refine sum_congr rfl fun a _ => ?_
  trans ∑ _j ∈ univ.filter (fun j : Fin N => (x j : ZMod p) = a), a ^ t
  · refine sum_congr rfl fun j hj => ?_
    rw [(mem_filter.mp hj).2]
  · rw [sum_const, nsmul_eq_mul]

theorem recover (hn : N < p) (hq : Q ≤ p) (x y : Fin N → ℕ)
    (hx : ∀ i, x i < Q) (hy : ∀ i, y i < Q)
    (kx : #(univ.image x) ≤ K) (ky : #(univ.image y) ≤ K)
    (he : samples p K x = samples p K y) :
    univ.image x = univ.image y := by
  let sx : Finset (ZMod p) := univ.image (fun j : Fin N => (x j : ZMod p))
  let sy : Finset (ZMod p) := univ.image (fun j : Fin N => (y j : ZMod p))
  let s : Finset (ZMod p) := sx ∪ sy
  have hsx_card : #sx ≤ K := by
    have : sx = (univ.image x).image (Nat.cast : ℕ → ZMod p) := by
      ext a; simp [sx]
    rw [this]
    exact card_image_le.trans kx
  have hsy_card : #sy ≤ K := by
    have : sy = (univ.image y).image (Nat.cast : ℕ → ZMod p) := by
      ext a; simp [sy]
    rw [this]
    exact card_image_le.trans ky
  have hs_card : #s ≤ 2 * K := by
    calc
      #s ≤ #sx + #sy := card_union_le sx sy
      _ ≤ K + K := Nat.add_le_add hsx_card hsy_card
      _ = 2 * K := (two_mul K).symm
  have hsx_mem : ∀ j : Fin N, (x j : ZMod p) ∈ s := fun j =>
    mem_union_left _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
  have hsy_mem : ∀ j : Fin N, (y j : ZMod p) ∈ s := fun j =>
    mem_union_right _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
  let mx : ZMod p → ℕ := fun a => (univ.filter (fun j : Fin N => (x j : ZMod p) = a)).card
  let my : ZMod p → ℕ := fun a => (univ.filter (fun j : Fin N => (y j : ZMod p) = a)).card
  have hmoments : ∀ t < #s, ∑ a ∈ s, ((mx a : ZMod p) - (my a : ZMod p)) * a ^ t = 0 := by
    intro t ht
    have hft : samples p K x ⟨t, lt_of_lt_of_le ht hs_card⟩ =
        samples p K y ⟨t, lt_of_lt_of_le ht hs_card⟩ :=
      congrFun he ⟨t, lt_of_lt_of_le ht hs_card⟩
    simp only [samples] at hft
    rw [sum_pow_eq_sum_fiber s x hsx_mem t, sum_pow_eq_sum_fiber s y hsy_mem t] at hft
    calc
      ∑ a ∈ s, ((mx a : ZMod p) - (my a : ZMod p)) * a ^ t
          = ∑ a ∈ s, ((mx a : ZMod p) * a ^ t - (my a : ZMod p) * a ^ t) := by
            refine sum_congr rfl fun a _ => sub_mul _ _ _
      _ = (∑ a ∈ s, (mx a : ZMod p) * a ^ t) - (∑ a ∈ s, (my a : ZMod p) * a ^ t) :=
            sum_sub_distrib _ _
      _ = 0 := sub_eq_zero.mpr hft
  have hzero : ∀ a ∈ s, (mx a : ZMod p) - (my a : ZMod p) = 0 :=
    eq_zero_of_moment_sum_eq_zero s (fun a => (mx a : ZMod p) - (my a : ZMod p)) hmoments
  have hcnt : ∀ a ∈ s, mx a = my a := by
    intro a ha
    have hcast : (mx a : ZMod p) = (my a : ZMod p) := sub_eq_zero.mp (hzero a ha)
    have hmx_lt : mx a < p :=
      lt_of_le_of_lt (by simpa [mx] using card_filter_le (univ : Finset (Fin N)) (fun j => (x j : ZMod p) = a)) hn
    have hmy_lt : my a < p :=
      lt_of_le_of_lt (by simpa [my] using card_filter_le (univ : Finset (Fin N)) (fun j => (y j : ZMod p) = a)) hn
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hmx_lt, ZMod.val_natCast_of_lt hmy_lt] at hval
  ext m
  constructor
  · intro hm
    rcases mem_image.mp hm with ⟨i, _, rfl⟩
    have ha : (x i : ZMod p) ∈ s := hsx_mem i
    have hpos : 0 < mx (x i : ZMod p) :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
    have hpos_y : 0 < my (x i : ZMod p) := hcnt _ ha ▸ hpos
    rcases card_pos.mp hpos_y with ⟨j, hj⟩
    have heq_mod : (y j : ZMod p) = (x i : ZMod p) := (mem_filter.mp hj).2
    have hy_lt : y j < p := lt_of_lt_of_le (hy j) hq
    have hx_lt : x i < p := lt_of_lt_of_le (hx i) hq
    have hyx : y j = x i := by
      have hval := congrArg ZMod.val heq_mod
      rwa [ZMod.val_natCast_of_lt hy_lt, ZMod.val_natCast_of_lt hx_lt] at hval
    exact mem_image.mpr ⟨j, mem_univ j, hyx⟩
  · intro hm
    rcases mem_image.mp hm with ⟨j, _, rfl⟩
    have ha : (y j : ZMod p) ∈ s := hsy_mem j
    have hpos : 0 < my (y j : ZMod p) :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, rfl⟩⟩
    have hpos_x : 0 < mx (y j : ZMod p) := (hcnt _ ha).symm ▸ hpos
    rcases card_pos.mp hpos_x with ⟨i, hi⟩
    have heq_mod : (x i : ZMod p) = (y j : ZMod p) := (mem_filter.mp hi).2
    have hx_lt : x i < p := lt_of_lt_of_le (hx i) hq
    have hy_lt : y j < p := lt_of_lt_of_le (hy j) hq
    have hxy : x i = y j := by
      have hval := congrArg ZMod.val heq_mod
      rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hval
    exact mem_image.mpr ⟨i, mem_univ i, hxy⟩

end PaletteMoments
