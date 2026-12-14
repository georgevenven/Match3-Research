import ConstantBridge

/-!
A single non-adaptive batch of `90 * p ^ 2` oracle queries realizing
`ConstantBridge.reduce`. Each query symbol is computed pointwise from a single
input entry, and each row reads out its final sum using only its own input `x`
and its own oracle answers.
-/
noncomputable section
namespace ConstantBatch
open Finset CountOracle TaggedOracle

abbrev Jobs (p : ℕ) := Fin 3 × Fin p × Fin p × Fin 10 × Fin 3

def query (C B b p : ℕ) (q : Jobs p) (x : ℕ) : ℕ :=
  let (w, u, v, h, c) := q
  CubicTags.encode C b (w.val * B) c.val h.val x (code u.val v.val (x % p))

private def localEntry (B p x : ℕ) (ans : Jobs p → ℕ) (w : Fin 3) (z : ℕ × ℕ) : ℕ :=
  let h := code z.1 z.2 (x % p) + target z.1 z.2
  if (x + z.1 + z.2) % p = (w.val * B) % p then
    if hu : z.1 < p then
      if hv : z.2 < p then
        if hh : h < 10 then
          ∑ c : Fin 3, ans (w, ⟨z.1, hu⟩, ⟨z.2, hv⟩, ⟨h, hh⟩, c)
        else 0
      else 0
    else 0
  else 0

def read (B p x : ℕ) (ans : Jobs p → ℕ) : ℕ :=
  ∑ w : Fin 3, ∑ z ∈ pairs p, localEntry B p x ans w z

theorem realize {N : ℕ} (O : Oracle N) (C B b p : ℕ) (x : Fin N → ℕ) (i : Fin N) :
    read B p (x i) (fun q => O (query C B b p q ∘ x) i) =
      ConstantBridge.reduce O C B b p x i := by
  unfold read ConstantBridge.reduce refineCount
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro z hz
  have hu : z.1 < p := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
  have hv : z.2 < p := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
  have hh : code z.1 z.2 (x i % p) + target z.1 z.2 < 10 := by
    have := code_bound z.1 z.2 (x i % p)
    unfold target
    split <;> omega
  simp only [localEntry, hu, hv, hh, ↓reduceDIte, entry]
  rfl

theorem valid {C : ℕ} (hc : 0 < C) (B b p : ℕ) (q : Jobs p) (x : ℕ) :
    query C B b p q x < C :=
  Nat.mod_lt _ hc

theorem card (p : ℕ) : Fintype.card (Jobs p) = 90 * p ^ 2 := by
  simp only [Jobs, Fintype.card_prod, Fintype.card_fin]
  ring

end ConstantBatch
