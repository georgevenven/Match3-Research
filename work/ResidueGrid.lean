import Mathlib.Analysis.Fourier.ZMod

namespace ResidueGrid

private lemma base_mod_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (3 + (d - 3 % d) % d) % d = 0 := by
  have hlt : 3 % d < d := Nat.mod_lt 3 hd
  have h1 : (3 + (d - 3 % d) % d) % d = (3 % d + (d - 3 % d)) % d := by
    rw [Nat.add_mod, Nat.mod_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  rw [h1, Nat.add_sub_of_le hlt.le, Nat.mod_self]

theorem many {m d t : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hs : t * d ≤ m ^ 2) :
    ∃ f : Fin t → Fin m × Fin m,
      Function.Injective f ∧ ∀ i, (3 + (f i).1.val + m * (f i).2.val) % d = 0 := by
  let r : ℕ := (d - 3 % d) % d
  have hr : r < d := Nat.mod_lt _ hd
  have hm0 : 0 < m := hm
  have hbound : ∀ i : Fin t, r + d * i.val < m * m := by
    intro i
    calc
      r + d * i.val < d + d * i.val := Nat.add_lt_add_right hr _
      _ = (i.val + 1) * d := by ring
      _ ≤ t * d := Nat.mul_le_mul_right d i.isLt
      _ ≤ m ^ 2 := hs
      _ = m * m := sq m
  let f : Fin t → Fin m × Fin m := fun i =>
    (⟨(r + d * i.val) % m, Nat.mod_lt _ hm0⟩,
     ⟨(r + d * i.val) / m, Nat.div_lt_of_lt_mul (hbound i)⟩)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    have hmod : (r + d * i.val) % m = (r + d * j.val) % m :=
      congrArg (fun p => p.1.val) hij
    have hdiv : (r + d * i.val) / m = (r + d * j.val) / m :=
      congrArg (fun p => p.2.val) hij
    have heq : r + d * i.val = r + d * j.val := by
      rw [← Nat.mod_add_div (r + d * i.val) m, ← Nat.mod_add_div (r + d * j.val) m, hmod, hdiv]
    have hmul : d * i.val = d * j.val := Nat.add_left_cancel heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd hmul)
  · intro i
    show (3 + (r + d * i.val) % m + m * ((r + d * i.val) / m)) % d = 0
    rw [Nat.add_assoc, Nat.mod_add_div, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    exact base_mod_eq_zero hd

theorem cover {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hs : d ≤ m ^ 2) :
    ∃ u v : Fin m, (3 + u.val + m * v.val) % d = 0 := by
  obtain ⟨f, _, hf⟩ := many (t := 1) hm hd (by simpa using hs)
  exact ⟨(f ⟨0, Nat.zero_lt_one⟩).1, (f ⟨0, Nat.zero_lt_one⟩).2, hf ⟨0, Nat.zero_lt_one⟩⟩

end ResidueGrid
