import Mathlib.Analysis.Fourier.ZMod

noncomputable section
namespace Elementary
open Finset

variable {N : ℕ}

def e (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) : ℂ :=
  ∑ u ∈ s.powersetCard d, ∏ j ∈ u, z j

theorem zero (s : Finset (Fin N)) (z : Fin N → ℂ) : e s z 0 = 1 := by
  simp [e]

theorem remove (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) (i : Fin N) (hi : i ∈ s) :
    e s z (d + 1) = e (s.erase i) z (d + 1) + z i * e (s.erase i) z d := by
  have hnot : i ∉ s.erase i := notMem_erase i s
  have hdisj :
      Disjoint ((s.erase i).powersetCard (d + 1))
        (((s.erase i).powersetCard d).image (insert i)) := by
    rw [disjoint_left]
    intro u hu1 hu2
    rw [mem_powersetCard] at hu1
    rw [mem_image] at hu2
    rcases hu2 with ⟨v, _, rfl⟩
    exact hnot (hu1.1 (mem_insert_self i v))
  have hinj : Set.InjOn (insert i) ((s.erase i).powersetCard d : Set (Finset (Fin N))) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_coe, mem_powersetCard] at hu₁ hu₂
    have h1 : i ∉ u₁ := fun h => hnot (hu₁.1 h)
    have h2 : i ∉ u₂ := fun h => hnot (hu₂.1 h)
    have h := congrArg (fun t => t.erase i) heq
    simpa [erase_insert h1, erase_insert h2] using h
  unfold e
  conv_lhs => rw [← insert_erase hi, powersetCard_succ_insert hnot]
  rw [sum_union hdisj, sum_image hinj, mul_sum]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [mem_powersetCard] at hu
  have hiu : i ∉ u := fun h => hnot (hu.1 h)
  rw [prod_insert hiu]

theorem double (s : Finset (Fin N)) (z : Fin N → ℂ) (d : ℕ) :
    ∑ i ∈ s, z i * e (s.erase i) z d = ((d : ℂ) + 1) * e s z (d + 1) := by
  have hterm : ∀ i ∈ s,
      z i * e (s.erase i) z d =
        ∑ u ∈ s.powersetCard (d + 1), if i ∈ u then ∏ j ∈ u, z j else 0 := by
    intro i hi
    have hrem := remove s z d i hi
    have hfilt :
        (s.erase i).powersetCard (d + 1) =
          (s.powersetCard (d + 1)).filter (fun u => i ∉ u) := by
      ext u
      simp [mem_powersetCard, subset_erase, and_assoc, and_left_comm, and_comm]
    have hsplit :
        e s z (d + 1) =
          (∑ u ∈ (s.powersetCard (d + 1)).filter (fun u => i ∈ u), ∏ j ∈ u, z j) +
            e (s.erase i) z (d + 1) := by
      unfold e
      rw [hfilt, sum_filter_add_sum_filter_not]
    have heq :
        z i * e (s.erase i) z d =
          ∑ u ∈ (s.powersetCard (d + 1)).filter (fun u => i ∈ u), ∏ j ∈ u, z j := by
      linear_combination -hrem + hsplit
    rw [heq, sum_filter]
  rw [sum_congr rfl hterm, sum_comm]
  unfold e
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_powersetCard] at hu
  rw [← sum_filter]
  have hsu : s.filter (fun i => i ∈ u) = u := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hu.1 h
  rw [hsu, sum_const, nsmul_eq_mul, hu.2]
  push_cast
  rfl

end Elementary
