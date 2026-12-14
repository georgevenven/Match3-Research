import WorkerBits
noncomputable section
namespace WorkerBits

open Finset
open scoped Classical
variable {n b T N : ℕ}

private theorem sum_bound (n : ℕ) :
    2^n * n^2 ≤ 4 * ∑ X : Input n, #X^2 := by
  let flip : Input n ≃ Input n :=
    ⟨fun s => sᶜ, fun s => sᶜ, fun s => compl_compl s, fun s => compl_compl s⟩
  have both : ∑ X : Input n, n^2 ≤ ∑ X : Input n, 2 * (#X^2 + #(flip X)^2) := by
    apply sum_le_sum
    intro X _
    have size : #X + #(flip X) = n := by
      change #X + #Xᶜ = n
      rw [card_compl,Fintype.card_fin]
      have sc : #X ≤ n := by simpa using card_le_univ X
      omega
    nlinarith [sq_nonneg ((#X : ℤ) - #(flip X)), congrArg (fun z : ℕ => z^2) size]
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp flip (fun X => #X^2)] at both
  simp only [sum_const, card_univ, Input,Fintype.card_finset,
    Fintype.card_fin,smul_eq_mul] at both
  simp only [Input]
  omega

theorem reporting {W : Type} [Fintype W] (hb : 2 ≤ b) (f : W → Code n b)
    (certifies : ∀ X : Input n, ∀ i ∈ X, ∀ j ∈ X, ∃ w, ∀ Y,
      f w Y = f w X → i ∈ Y ∧ j ∈ Y) :
    n^2 ≤ 4 * Fintype.card W * b^2 := by
  have hit (X : Input n) : #X^2 ≤ ∑ w, #(forced (f w) (f w X))^2 := by
    let S := fun w => forced (f w) (f w X)
    have sub : X ×ˢ X ⊆ univ.biUnion (fun w => S w ×ˢ S w) := by
      intro z h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      obtain ⟨w,hw⟩ := certifies X _ hi _ hj
      apply mem_biUnion.mpr
      refine ⟨w,mem_univ _,mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _, fun Y eq => (hw Y eq).1⟩
      · exact mem_filter.mpr ⟨mem_univ _, fun Y eq => (hw Y eq).2⟩
    simpa only [S,card_product, sq] using (card_le_card sub).trans card_biUnion_le
  have total := sum_le_sum (s := univ) fun X _ => hit X
  rw [sum_comm (s := univ) (t := univ)] at total
  have mass : ∑ X : Input n, #X^2 ≤ Fintype.card W * (2^n*b^2) := by
    refine total.trans ?_
    simpa using sum_le_sum (s := univ) (fun w _ => capacity hb (f w))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
  exact (sum_bound n).trans <| (Nat.mul_le_mul_left 4 mass).trans (le_of_eq (by ring))

/-- A cell here can be the whole private state of a worker in one round.
It may be an arbitrary function of all N tokens. -/
def Certifies (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ x : Fin N → ℕ, (∀ i, x i < N^4) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i+x j+x k) % (N^4) = 0 →
    ∃ w, ∀ y, (∀ a, y a < N^4) → E w y = E w x →
      (y i+y j+y k) % (N^4) = 0

/-- For position-free workers, knowing the matching values suffices.
Membership is enough, and we charge no bits for the choice of witness. -/
def Names (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ x : Fin N → ℕ, (∀ i, x i < N^4) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i+x j+x k) % (N^4) = 0 →
    ∃ w, ∀ y, (∀ a, y a < N^4) → E w y = E w x →
      (∃ u, y u = x i) ∧ (∃ v, y v = x j) ∧ (∃ r, y r = x k)

private def tag (N : ℕ) (X : Input n) (r : Fin N) : ℕ :=
  if r.val < n then n+r.val+(if ∃ i ∈ X, i.val = r.val then 0 else 16*n)
  else if r.val < 2*n then 5*n+(r.val-n)+(if ∃ i ∈ X, n+i.val = r.val then 0 else 16*n)
  else if r.val < 4*n then N^4-6*n-(r.val-2*n)
  else 10*n+(r.val-4*n)

private theorem large (h : 4 ≤ N) : 32*N < N^4 := by
  have hz : 32 < N^3 := lt_of_lt_of_le (by decide : 32 < 4^3) (Nat.pow_le_pow_left h 3)
  rw [show 4 = 3+1 by rfl, pow_succ]
  exact Nat.mul_lt_mul_of_pos_right hz (by omega)

private theorem tag_valid (h : 4 ≤ N) (hn : n=N/4) (X : Input n) (r : Fin N) :
    tag N X r < N^4 := by
  have := large h
  unfold tag
  split_ifs <;> omega

private theorem members (h : 4 ≤ N) (hn : n=N/4) (Y : Input n) (i : Fin n) :
    ((∃ u, tag N Y u = n+i.val) ∨ (∃ v, tag N Y v = 5*n+i.val)) → i ∈ Y := by
  have room := large h
  rintro (⟨u,eq⟩ | ⟨u,eq⟩)
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j,hj,_⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j,hj,_⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]

theorem quartic (h : 4 ≤ N) (hb : 2 ≤ b)
    (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) (he : Certifies E ∨ Names E) :
    (N/4)^2 ≤ 4 * (N*T) * b^2 := by
  let n := N/4
  have hn : n = N/4 := rfl
  let f : Fin N × Fin T → Code n b := fun w X => E w (tag N X)
  rw [show N*T = Fintype.card (Fin N × Fin T) by simp]
  apply reporting hb f
  intro X i hi j hj
  let a : Fin N := ⟨i.val,by omega⟩
  let c : Fin N := ⟨n+j.val,by omega⟩
  let d : Fin N := ⟨2*n+i.val+j.val,by omega⟩
  have iff_tag (Y : Input n) :
      (tag N Y a + tag N Y c + tag N Y d) % (N^4) = 0 ↔ i ∈ Y ∧ j ∈ Y := by
    have ia : (∃ k ∈ Y, k.val = i.val) ↔ i ∈ Y := by simp [Fin.ext_iff.symm]
    have jc : (∃ k ∈ Y, n+k.val = n+j.val) ↔ j ∈ Y := by simp [Fin.ext_iff.symm]
    have ha : tag N Y a = n+i.val+(if i ∈ Y then 0 else 16*n) := by
      simp only [tag,a,if_pos i.isLt,ia]
    have hc : tag N Y c = 5*n+(n+j.val-n)+(if j ∈ Y then 0 else 16*n) := by
      simp only [tag,c,if_neg (show ¬ n+j.val < n by omega),
        if_pos (show n+j.val < 2*n by omega),jc]
    have hd : tag N Y d = N^4-6*n-(2*n+i.val+j.val-2*n) := by
      simp only [tag,d,if_neg (show ¬ 2*n+i.val+j.val < n by omega),
        if_neg (show ¬ 2*n+i.val+j.val < 2*n by omega),
        if_pos (show 2*n+i.val+j.val < 4*n by omega)]
    rw [ha,hc,hd]
    have room := large h
    by_cases s : i ∈ Y <;> by_cases t : j ∈ Y <;> simp only [s,t,
      ↓reduceIte, and_true, and_false, iff_true, iff_false] <;>
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega
  have ac : a ≠ c := by simp [a,c, Fin.ext_iff]; omega
  have cd : c ≠ d := by simp [c,d, Fin.ext_iff]; omega
  have ad : a ≠ d := by simp [a,d, Fin.ext_iff]; omega
  have yes := (iff_tag X).mpr ⟨hi,hj⟩
  rcases he with he|he
  · obtain ⟨w,hw⟩ := he (tag N X) (tag_valid h hn X) a c d ac cd ad yes
    exact ⟨w,fun Y eq => (iff_tag Y).mp (hw (tag N Y) (tag_valid h hn Y) eq)⟩
  · obtain ⟨w,hw⟩ := he (tag N X) (tag_valid h hn X) a c d ac cd ad yes
    have ha : tag N X a = n+i.val := by
      simp [tag,a,Fin.ext_iff.symm,hi]
    have hc : tag N X c = 5*n+j.val := by
      simp [tag,c,show ¬ n+j.val < n by omega, show n+j.val < 2*n by omega,
        Fin.ext_iff.symm,hj]
    refine ⟨w,fun Y eq => ?_⟩
    obtain ⟨hu,hv,_⟩ := hw (tag N Y) (tag_valid h hn Y) eq
    rw [ha] at hu
    rw [hc] at hv
    exact ⟨members h hn Y i (.inl hu), members h hn Y j (.inr hv)⟩

end WorkerBits
