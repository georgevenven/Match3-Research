import HashReduction
import UniversalScalar

/-!
A union bound gives an input-independent list of linear length. This
existence result matches the order of the lower bound for lists. It
does not give a fast deterministic procedure for finding the list.
-/
noncomputable section
namespace UniversalList
open Finset HashReduction HashCollision
open scoped Classical
variable {N : ℕ} [NeZero N]

theorem exists_list (hn : ∃ b, N = 2^b) (hN : 32 ≤ N) (P : Policy N) :
    ∃ U : Fin (10*N) → ZMod (N^4), ∀ (x : Fin N → ZMod (N^4)) (i : Fin N),
      result P (N^3) N x U i ↔ oracle P x i := by
  let Ω := ZMod (N^4)
  let f := fun x : Fin N → Ω => errors P (N^3) N (10*N) x
  let d : ℝ := (((N^4:ℕ):ℝ)^(10*N))
  let p : ℝ := (N:ℝ) * ((5:ℝ)/N)^(10*N)
  have hs : Size (N^4) (N^3) N := by
    refine ⟨?_,hn,by ring⟩
    obtain ⟨b,hb⟩ := hn
    exact ⟨b*3,by rw [hb,pow_mul]⟩
  have hw (i : Fin N) : #(P i) ≤ N*N := by simpa using card_le_univ (P i)
  have hd : 0 < d := by unfold d; positivity
  have he (x : Fin N → Ω) : (#(f x):ℝ) ≤ p*d := by
    have hp := probability P hs (10*N) x hw
    have hq : (5:ℝ)*((N*N:ℕ):ℝ)/((N^3:ℕ):ℝ) = 5/(N:ℝ) := by
      push_cast
      have hz : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      field_simp
    rw [hq] at hp
    exact (div_le_iff₀ hd).mp hp
  have hv : (((#(univ.biUnion f)):ℕ):ℝ) < d := by
    calc
      _ ≤ ((∑ x, #(f x):ℕ):ℝ) := by exact_mod_cast (card_biUnion_le (s:=univ) (t:=f))
      _ ≤ ∑ _ : Fin N → Ω, p*d := by rw [Nat.cast_sum]; exact sum_le_sum (fun x _ => he x)
      _ = ((N:ℝ)^4)^N * p * d := by
        simp only [Ω,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul]
        push_cast
        ring
      _ < d := by simpa only [one_mul] using mul_lt_mul_of_pos_right (UniversalScalar.bound hN) hd
  have hcard : #(univ.biUnion f) < #(univ : Finset (Fin (10*N) → Ω)) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    change _ < Fintype.card (ZMod (N^4)) ^ (10*N)
    rw [ZMod.card]
    unfold d at hv
    exact_mod_cast hv
  obtain ⟨U,_,hu⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨U,?_⟩
  intro x i
  by_contra hfail
  exact hu (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,i,hfail⟩⟩)

end UniversalList
