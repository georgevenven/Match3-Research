import CountJob
import WeightedReturn

/-!
An exact partition of the witness count across workers. The final
message is scaled by an integer approximation to inverse multiplicity.
-/
noncomputable section
namespace JobTotal
open CountOracle Finset Multiplicity BlockShape BlockChain BlockIndex CountJob ValuePairs
variable {N M : ℕ}

theorem once (S : Finset ℕ) (a : ℕ) (k : ℕ × Lane) (hk : k.1 < #S) :
    (∑ y ∈ S, ∑ l : Lane, if k = (rank S y,l) then a else 0) = a := by
  obtain ⟨z,hz,he⟩ := filled hk
  rw [sum_eq_single_of_mem z hz]
  · rw [sum_eq_single_of_mem k.2 (mem_univ _)]
    · exact if_pos (by rw [he])
    intro l _ hl
    exact if_neg (fun h => hl (congrArg Prod.snd h.symm))
  intro y hy hne
  exact sum_eq_zero fun l _ =>
    if_neg fun h => hne (inj hy hz ((congrArg Prod.fst h.symm).trans he.symm))

theorem mass (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M)
    {a b c : ℕ} (ha : a ∈ support x) (hb : b ∈ support x) (hc : c ∈ support x) :
    let S := support x
    (∑ y ∈ S, ∑ l : Lane,
      pay d M (groups #S) (rank S y) l (blocks S a b c) a b (mult x b) c (mult x c)) =
    weight d M a b c (mult x b) (mult x c) := by
  have he (z) (hz : z ∈ support x) : z < M := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hx i
  by_cases hs : (a+b+c)%M = 0
  · exact once _ _ _ (Owner.identifies ha hb hc (he _ ha) (he _ hb) (he _ hc) hs).1
  · simp [pay,weight,hs]

theorem swap (S : Finset ℕ) (f : ℕ → Lane → ℕ → ℕ → ℕ) :
    (∑ y ∈ S, ∑ l : Lane, ∑ b ∈ S, ∑ c ∈ S, f y l b c) =
    ∑ b ∈ S, ∑ c ∈ S, ∑ y ∈ S, ∑ l : Lane, f y l b c := by
  calc
    _ = ∑ u ∈ S ×ˢ (univ : Finset Lane), ∑ v ∈ S ×ˢ S, f u.1 u.2 v.1 v.2 := by
      simp only [sum_product]
    _ = _ := by rw [sum_comm]; simp only [sum_product]

theorem total (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    (∑ y ∈ support x, ∑ l : Lane, part d M x (x i) y l) = spec (policy d) M x i := by
  dsimp only [part]
  rw [swap,← counts]
  exact sum_congr rfl fun _ hb => sum_congr rfl fun _ hc =>
    mass d x hx (BlockIndex.mem x i) hb hc

def scale (N : ℕ) := N^3 + 1

theorem decode (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N) :
    IntegerHistogram.decode (scale N) (∑ l : Lane, ∑ j, part d M x (x i) (x j) l *
      (scale N / mult x (x j))) = spec (policy d) M x i := by
  have h : N * (∑ y ∈ support x, ∑ l : Lane, part d M x (x i) y l) < scale N := by
    rw [total d x hx,scale,pow_succ']
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (CountRemainder.le _ _ _ _))
  rw [sum_comm,← total d x hx,← WeightedReturn.recover x _ h]
  simp only [sum_mul]

theorem bound (d : Bool) (x : Fin N → ℕ) (hx : ∀ i, x i < M) (i : Fin N)
    {y : ℕ} (hy : y ∈ support x) (l : Lane) :
    part d M x (x i) y l ≤ N^2 := by
  have h₁ := single_le_sum (f:=fun l => part d M x (x i) y l)
    (fun _ _ => Nat.zero_le _) (mem_univ l)
  have h₂ := single_le_sum (f:=fun y => ∑ l : Lane, part d M x (x i) y l)
    (fun _ _ => Nat.zero_le _) hy
  exact ((h₁.trans h₂).trans_eq (total d x hx i)).trans (CountRemainder.le _ _ _ _)

end JobTotal
