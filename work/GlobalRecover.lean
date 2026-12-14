import GlobalStep

/-! Testing a global support budget exactly. Every tested list is a
provable superset. The first level exceeding the cap is still read
correctly, even if the actual full support would be much larger. -/
noncomputable section
namespace GlobalRecover
open Finset MomentSplit GlobalStep
variable {p N : ℕ} [Fact p.Prime]

def accept (B : ℕ) (v : Table) : Option Table := if #v.active ≤ B then some v else none

def advance (H B : ℕ) (m : Seq p) (v : Table) : Option Table :=
  accept (2*B) (step H (expand p v.active) m)

def run (H B : ℕ) (m : ℕ → Seq p) : ℕ → Option Table
  | 0 => accept (2*B) (step H {0} (m H))
  | j+1 => (run H B m j).bind (advance H B (m (H-(j+1))))

def get (H B : ℕ) (m : ℕ → Seq p) := (run H B m H).bind (accept B)

def specification (x : Fin N → ℕ) (B : ℕ) :=
  if #(keys x 0) ≤ B then some (truth x 0) else none

theorem transient (B : ℕ) (v : Table) (h : #v.active ≤ 2*B) (p : ℕ) :
    #(expand p v.active) ≤ 6*B := (bound _ _).trans (by omega)

theorem accurate {H : ℕ} {x : Fin N → ℕ} {m : ℕ → Seq p} (hn : N^2 < p)
    (hp : p ≤ 2^H) (B : ℕ) (hm : Valid x H (6*B+1) m) (hx : ∀ i j, x i + x j < p)
    (j : ℕ) (hj : j ≤ H) :
    run H B m j = if ∀ l ≤ j, #(keys x (H-l)) ≤ 2*B then some (truth x (H-j)) else none := by
  induction j with
  | zero =>
    have hb : ∀ i, x i < 2^H := fun i => lt_of_le_of_lt (Nat.le_add_right _ _) ((hx i i).trans_le hp)
    have h0 : {0} ⊆ range p := singleton_subset_iff.mpr (mem_range.mpr (Fact.out : p.Prime).pos)
    rw [run,correct hn hp hm le_rfl {0} (by simp) h0 (base x hb)]
    simp [accept,truth]
  | succ j ih =>
    rw [run,ih (by omega)]
    by_cases he : ∀ l ≤ j, #(keys x (H-l)) ≤ 2*B
    · have hiff : (∀ l ≤ j+1, #(keys x (H-l)) ≤ 2*B) ↔ #(keys x (H-(j+1))) ≤ 2*B := by
        refine ⟨fun h => h _ le_rfl,fun h l hl => ?_⟩
        rcases lt_or_eq_of_le hl with h' | rfl
        · exact he l (by omega)
        · exact h
      rw [if_pos he,Option.bind_some,advance,
          show (truth x (H-j)).active = keys x (H-(j+1)+1) by
            rw [show H-(j+1)+1 = H-j by omega]; rfl]
      have hcap := (bound (keys x (H-(j+1)+1)) p).trans (show 3*#(keys x (H-(j+1)+1)) ≤ 6*B+1 by
        rw [show H-(j+1)+1 = H-j by omega]
        have := he j le_rfl
        omega)
      rw [correct hn hp hm (Nat.sub_le H (j+1)) (expand p (keys x (H-(j+1)+1))) hcap
        (fun _ hz => mem_range.mpr (mem_filter.mp hz).2) (covers _ _ _ hx),accept]
      simp only [truth,hiff]
    · have hn' : ¬ ∀ l ≤ j+1, #(keys x (H-l)) ≤ 2*B :=
        fun h => he (fun l hl => h l (by omega))
      rw [if_neg he,if_neg hn']
      rfl

theorem exact {H : ℕ} {x : Fin N → ℕ} {m : ℕ → Seq p} (hn : N^2 < p)
    (hp : p ≤ 2^H) (B : ℕ) (hm : Valid x H (6*B+1) m) (hx : ∀ i j, x i + x j < p)
     : get H B m = specification x B := by
  rw [get,accurate hn hp B hm hx H le_rfl,Nat.sub_self,specification]
  by_cases h : #(keys x 0) ≤ B
  · rw [if_pos (fun l _ => (coarse x _).trans (Nat.mul_le_mul_left 2 h)),Option.bind_some,
      accept,if_pos h]
    simp [truth,h]
  · rw [if_neg h]
    split_ifs
    · rw [Option.bind_some,accept]
      simp [truth,h]
    · rfl

end GlobalRecover
