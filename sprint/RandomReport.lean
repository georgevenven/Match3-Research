import Reporting

/-!
Randomized reporting lower bound with two-sided error.
For a finite nonempty uniform coin space `Ω`, each valid input is required to
be good on at least half the coins. On every good instance `(ω, x)`, each
genuine distinct-index triple must be certified by some worker state
`E ω w x`, with validity required only across alternative inputs `y` that are
also good for the same coin `ω` and produce the same state. Bad instances may
exhibit arbitrary two-sided error, including false claims colliding with good
states.
-/
noncomputable section
namespace RandomReport

open Finset WorkerBits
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
      rw [card_compl, Fintype.card_fin]
      have sc : #X ≤ n := by simpa using card_le_univ X
      omega
    nlinarith [sq_nonneg ((#X : ℤ) - #(flip X)), congrArg (fun z : ℕ => z^2) size]
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp flip (fun X => #X^2)] at both
  simp only [sum_const, card_univ, Input, Fintype.card_finset,
    Fintype.card_fin, smul_eq_mul] at both
  simp only [Input]
  omega

/-- Append a single success bit `good X` to a `b`-bit code, yielding a `(b + 1)`-bit code. -/
private def withSuccess (good : Input n → Prop) (f : Code n b) : Code n (b + 1) :=
  fun X => ⟨(f X).val + if good X then 2^b else 0, by
    have hlt := (f X).isLt
    rw [pow_succ']
    split_ifs <;> omega⟩

private theorem withSuccess_eq {good : Input n → Prop} {f : Code n b} {X Y : Input n}
    (hx : good X) (eq : withSuccess good f Y = withSuccess good f X) :
    good Y ∧ f Y = f X := by
  have hval : (f Y).val + (if good Y then 2^b else 0) = (f X).val + 2^b := by
    simpa [withSuccess, hx] using congrArg Fin.val eq
  have hy : good Y := by
    by_contra hny
    simp only [hny, ↓reduceIte, add_zero] at hval
    have := (f Y).isLt
    omega
  refine ⟨hy, Fin.ext ?_⟩
  simp only [hy, ↓reduceIte] at hval
  omega

/-- Abstract randomized subset-reporting lower bound with two-sided error on bad instances. -/
theorem reporting {Ω W : Type*} [Fintype Ω] [Nonempty Ω] [Fintype W]
    (hb : 1 ≤ b) (good : Ω → Input n → Prop)
    (hgood : ∀ X : Input n, Fintype.card Ω ≤ 2 * #(univ.filter fun ω => good ω X))
    (f : Ω → W → Code n b)
    (certifies : ∀ ω, ∀ X : Input n, good ω X → ∀ i ∈ X, ∀ j ∈ X,
      ∃ w, ∀ Y : Input n, good ω Y → f ω w Y = f ω w X → i ∈ Y ∧ j ∈ Y) :
    n^2 ≤ 8 * Fintype.card W * (b + 1)^2 := by
  have hb1 : 2 ≤ b + 1 := by omega
  let g : Ω → W → Code n (b + 1) := fun ω w => withSuccess (good ω) (f ω w)
  have hit (ω : Ω) (X : Input n) :
      (if good ω X then #X^2 else 0) ≤ ∑ w : W, #(forced (g ω w) (g ω w X))^2 := by
    by_cases hx : good ω X
    · simp only [hx, ↓reduceIte]
      let S := fun w => forced (g ω w) (g ω w X)
      have sub : X ×ˢ X ⊆ univ.biUnion (fun w => S w ×ˢ S w) := by
        intro z hz
        obtain ⟨hi, hj⟩ := mem_product.mp hz
        obtain ⟨w, hw⟩ := certifies ω X hx _ hi _ hj
        apply mem_biUnion.mpr
        refine ⟨w, mem_univ _, mem_product.mpr ⟨?_, ?_⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _, fun Y eq =>
            let ⟨hy, hfy⟩ := withSuccess_eq hx eq
            (hw Y hy hfy).1⟩
        · exact mem_filter.mpr ⟨mem_univ _, fun Y eq =>
            let ⟨hy, hfy⟩ := withSuccess_eq hx eq
            (hw Y hy hfy).2⟩
      simpa only [S, card_product, sq] using (card_le_card sub).trans card_biUnion_le
    · simp only [hx, ↓reduceIte]
      exact Nat.zero_le _
  have upper : ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0) ≤
      Fintype.card Ω * Fintype.card W * (2^n * (b + 1)^2) := by
    calc ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0)
      _ ≤ ∑ ω : Ω, ∑ X : Input n, ∑ w : W, #(forced (g ω w) (g ω w X))^2 :=
          sum_le_sum fun ω _ => sum_le_sum fun X _ => hit ω X
      _ = ∑ ω : Ω, ∑ w : W, ∑ X : Input n, #(forced (g ω w) (g ω w X))^2 :=
          sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _ω : Ω, ∑ _w : W, (2^n * (b + 1)^2) :=
          sum_le_sum fun ω _ => sum_le_sum fun w _ => capacity hb1 (g ω w)
      _ = Fintype.card Ω * Fintype.card W * (2^n * (b + 1)^2) := by
          simp [mul_assoc]
  have lower : Fintype.card Ω * ∑ X : Input n, #X^2 ≤
      2 * ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0) := by
    rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset (Input n))), mul_sum, mul_sum]
    refine sum_le_sum fun X _ => ?_
    have hfilt : ∑ ω : Ω, (if good ω X then #X^2 else 0) =
        #(univ.filter fun ω => good ω X) * #X^2 := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    rw [hfilt, ← mul_assoc]
    exact Nat.mul_le_mul_right (#X^2) (hgood X)
  have hpos : 0 < Fintype.card Ω * 2^n :=
    Nat.mul_pos Fintype.card_pos (by positivity)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc Fintype.card Ω * 2^n * n^2
    _ = Fintype.card Ω * (2^n * n^2) := by ring
    _ ≤ Fintype.card Ω * (4 * ∑ X : Input n, #X^2) :=
        Nat.mul_le_mul_left _ (sum_bound n)
    _ = 4 * (Fintype.card Ω * ∑ X : Input n, #X^2) := by ring
    _ ≤ 4 * (2 * ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0)) :=
        Nat.mul_le_mul_left 4 lower
    _ = 8 * ∑ ω : Ω, ∑ X : Input n, (if good ω X then #X^2 else 0) := by ring
    _ ≤ 8 * (Fintype.card Ω * Fintype.card W * (2^n * (b + 1)^2)) :=
        Nat.mul_le_mul_left 8 upper
    _ = Fintype.card Ω * 2^n * (8 * Fintype.card W * (b + 1)^2) := by ring

/-- Every valid input `x : Fin N → ℕ` (with `x a < N^4`) is good on at least half of `Ω`. -/
def GoodHalf {Ω : Type*} [Fintype Ω] (good : Ω → (Fin N → ℕ) → Prop) : Prop :=
  ∀ x : Fin N → ℕ, (∀ a, x a < N^4) →
    Fintype.card Ω ≤ 2 * #(univ.filter fun ω => good ω x)

/-- Randomized triple certification with arbitrary two-sided error on bad instances.
On every good instance `(ω, x)`, each genuine distinct-index zero-sum triple is
certified by some worker state `E ω w x`, requiring validity only on alternative
inputs `y` that are also good for the same coin `ω` and share that state. -/
def Certifies {Ω : Type*} (good : Ω → (Fin N → ℕ) → Prop)
    (E : Ω → Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ ω, ∀ x : Fin N → ℕ, (∀ a, x a < N^4) → good ω x →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i + x j + x k) % (N^4) = 0 →
    ∃ w, ∀ y : Fin N → ℕ, (∀ a, y a < N^4) → good ω y → E ω w y = E ω w x →
      (y i + y j + y k) % (N^4) = 0

/-- Position-free randomized value-naming certification with two-sided error on bad instances. -/
def Names {Ω : Type*} (good : Ω → (Fin N → ℕ) → Prop)
    (E : Ω → Fin N × Fin T → (Fin N → ℕ) → Fin (2^b)) : Prop :=
  ∀ ω, ∀ x : Fin N → ℕ, (∀ a, x a < N^4) → good ω x →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    (x i + x j + x k) % (N^4) = 0 →
    ∃ w, ∀ y : Fin N → ℕ, (∀ a, y a < N^4) → good ω y → E ω w y = E ω w x →
      (∃ u, y u = x i) ∧ (∃ v, y v = x j) ∧ (∃ r, y r = x k)

private def tag (N : ℕ) (X : Input n) (r : Fin N) : ℕ :=
  if r.val < n then n + r.val + (if ∃ i ∈ X, i.val = r.val then 0 else 16 * n)
  else if r.val < 2 * n then 5 * n + (r.val - n) + (if ∃ i ∈ X, n + i.val = r.val then 0 else 16 * n)
  else if r.val < 4 * n then N^4 - 6 * n - (r.val - 2 * n)
  else 10 * n + (r.val - 4 * n)

private theorem large (h : 4 ≤ N) : 32 * N < N^4 := by
  have hz : 32 < N^3 := lt_of_lt_of_le (by decide : 32 < 4^3) (Nat.pow_le_pow_left h 3)
  rw [show 4 = 3 + 1 by rfl, pow_succ]
  exact Nat.mul_lt_mul_of_pos_right hz (by omega)

private theorem tag_valid (h : 4 ≤ N) (hn : n = N / 4) (X : Input n) (r : Fin N) :
    tag N X r < N^4 := by
  have := large h
  unfold tag
  split_ifs <;> omega

private theorem members (h : 4 ≤ N) (hn : n = N / 4) (Y : Input n) (i : Fin n) :
    ((∃ u, tag N Y u = n + i.val) ∨ (∃ v, tag N Y v = 5 * n + i.val)) → i ∈ Y := by
  have room := large h
  rintro (⟨u, eq⟩ | ⟨u, eq⟩)
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j, hj, _⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]
  · unfold tag at eq
    split_ifs at eq <;> try omega
    rename_i e
    obtain ⟨j, hj, _⟩ := e
    have : j = i := by apply Fin.ext; omega
    rwa [← this]

/-- Quartic randomized reporting lower bound for both `Certifies` and `Names`. -/
theorem quartic {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : 4 ≤ N) (hb : 1 ≤ b)
    (good : Ω → (Fin N → ℕ) → Prop) (hgood : GoodHalf good)
    (E : Ω → Fin N × Fin T → (Fin N → ℕ) → Fin (2^b))
    (he : Certifies good E ∨ Names good E) :
    (N / 4)^2 ≤ 8 * (N * T) * (b + 1)^2 := by
  let n := N / 4
  have hn : n = N / 4 := rfl
  let goodX : Ω → Input n → Prop := fun ω X => good ω (tag N X)
  let f : Ω → Fin N × Fin T → Code n b := fun ω w X => E ω w (tag N X)
  have hgoodX : ∀ X : Input n, Fintype.card Ω ≤ 2 * #(univ.filter fun ω => goodX ω X) :=
    fun X => hgood (tag N X) (tag_valid h hn X)
  rw [show N * T = Fintype.card (Fin N × Fin T) by simp]
  apply reporting hb goodX hgoodX f
  intro ω X hx i hi j hj
  let a : Fin N := ⟨i.val, by omega⟩
  let c : Fin N := ⟨n + j.val, by omega⟩
  let d : Fin N := ⟨2 * n + i.val + j.val, by omega⟩
  have iff_tag (Y : Input n) :
      (tag N Y a + tag N Y c + tag N Y d) % (N^4) = 0 ↔ i ∈ Y ∧ j ∈ Y := by
    have ia : (∃ k ∈ Y, k.val = i.val) ↔ i ∈ Y := by simp [Fin.ext_iff.symm]
    have jc : (∃ k ∈ Y, n + k.val = n + j.val) ↔ j ∈ Y := by simp [Fin.ext_iff.symm]
    have ha : tag N Y a = n + i.val + (if i ∈ Y then 0 else 16 * n) := by
      simp only [tag, a, if_pos i.isLt, ia]
    have hc : tag N Y c = 5 * n + (n + j.val - n) + (if j ∈ Y then 0 else 16 * n) := by
      simp only [tag, c, if_neg (show ¬ n + j.val < n by omega),
        if_pos (show n + j.val < 2 * n by omega), jc]
    have hd : tag N Y d = N^4 - 6 * n - (2 * n + i.val + j.val - 2 * n) := by
      simp only [tag, d, if_neg (show ¬ 2 * n + i.val + j.val < n by omega),
        if_neg (show ¬ 2 * n + i.val + j.val < 2 * n by omega),
        if_pos (show 2 * n + i.val + j.val < 4 * n by omega)]
    rw [ha, hc, hd]
    have room := large h
    by_cases s : i ∈ Y <;> by_cases t : j ∈ Y <;> simp only [s, t,
      ↓reduceIte, and_true, and_false, iff_true, iff_false] <;>
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega
  have ac : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
  have cd : c ≠ d := by simp [c, d, Fin.ext_iff]; omega
  have ad : a ≠ d := by simp [a, d, Fin.ext_iff]; omega
  have yes := (iff_tag X).mpr ⟨hi, hj⟩
  rcases he with he | he
  · obtain ⟨w, hw⟩ := he ω (tag N X) (tag_valid h hn X) hx a c d ac cd ad yes
    exact ⟨w, fun Y hy eq => (iff_tag Y).mp (hw (tag N Y) (tag_valid h hn Y) hy eq)⟩
  · obtain ⟨w, hw⟩ := he ω (tag N X) (tag_valid h hn X) hx a c d ac cd ad yes
    have ha : tag N X a = n + i.val := by
      simp [tag, a, Fin.ext_iff.symm, hi]
    have hc : tag N X c = 5 * n + j.val := by
      simp [tag, c, show ¬ n + j.val < n by omega, show n + j.val < 2 * n by omega,
        Fin.ext_iff.symm, hj]
    refine ⟨w, fun Y hy eq => ?_⟩
    obtain ⟨hu, hv, _⟩ := hw (tag N Y) (tag_valid h hn Y) hy eq
    rw [ha] at hu
    rw [hc] at hv
    exact ⟨members h hn Y i (.inl hu), members h hn Y j (.inr hv)⟩

/-- Deterministic `WorkerBits.Certifies` / `WorkerBits.Names` embed directly into the
randomized interface over a singleton coin space. -/
theorem of_deterministic (E : Fin N × Fin T → (Fin N → ℕ) → Fin (2^b))
    (he : WorkerBits.Certifies E ∨ WorkerBits.Names E) :
    GoodHalf (fun (_ : Unit) (_ : Fin N → ℕ) => True) ∧
      (Certifies (fun (_ : Unit) (_ : Fin N → ℕ) => True) (fun _ => E) ∨
        Names (fun (_ : Unit) (_ : Fin N → ℕ) => True) (fun _ => E)) := by
  refine ⟨fun _ _ => by simp, ?_⟩
  rcases he with h | h
  · left
    intro _ x hx _ i j k hij hjk hik hsum
    obtain ⟨w, hw⟩ := h x hx i j k hij hjk hik hsum
    exact ⟨w, fun y hy _ eq => hw y hy eq⟩
  · right
    intro _ x hx _ i j k hij hjk hik hsum
    obtain ⟨w, hw⟩ := h x hx i j k hij hjk hik hsum
    exact ⟨w, fun y hy _ eq => hw y hy eq⟩

/-- Non-vacuity witness: for `N = 4, T = 1, b = 1` over `Ω = Bool`, there exists a
two-sided-error protocol satisfying `GoodHalf` and `Certifies` in which a bad instance
collides with a good certifying state on every worker while making a false triple claim. -/
theorem nonvacuous_two_sided :
    ∃ (good : Bool → (Fin 4 → ℕ) → Prop)
      (E : Bool → Fin 4 × Fin 1 → (Fin 4 → ℕ) → Fin (2^1)),
      GoodHalf good ∧ Certifies good E ∧
      ∃ ω x y, (∀ a, x a < 4^4) ∧ (∀ a, y a < 4^4) ∧
        good ω x ∧ ¬ good ω y ∧ (∀ w, E ω w y = E ω w x) ∧
        (x 0 + x 1 + x 2) % (4^4) = 0 ∧ (y 0 + y 1 + y 2) % (4^4) ≠ 0 := by
  let good : Bool → (Fin 4 → ℕ) → Prop := fun ω x => ω = decide (x 0 % 2 = 0)
  let trip (r : Fin 4) (x : Fin 4 → ℕ) : Prop :=
    (∑ a ∈ univ.erase r, x a) % (4^4) = 0
  let E : Bool → Fin 4 × Fin 1 → (Fin 4 → ℕ) → Fin (2^1) :=
    fun ω w x => ⟨if good ω x → trip w.1 x then 1 else 0, by split_ifs <;> decide⟩
  refine ⟨good, E, ?_, ?_, ?_⟩
  · intro x _
    refine le_trans (by decide : Fintype.card Bool ≤ 2 * 1) (Nat.mul_le_mul_left 2 ?_)
    refine card_pos.mpr ⟨decide (x 0 % 2 = 0), ?_⟩
    simp [good]
    omega
  · intro ω x _ hx i j k hij hjk hik hsum
    let s : Finset (Fin 4) := {i, j, k}
    have hs : #s = 3 := by
      simp [s, hij, hjk, hik]
    have hne : (univ \ s).Nonempty := by
      rw [← card_pos, card_sdiff, inter_univ, card_univ, Fintype.card_fin, hs]
      decide
    obtain ⟨r, hr⟩ := hne
    have hrs : r ∉ s := (mem_sdiff.mp hr).2
    have heq : univ.erase r = s := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro a ha
        exact mem_erase.mpr ⟨fun h => hrs (h ▸ ha), mem_univ a⟩
      · rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin, hs]
    have herase : ∀ z : Fin 4 → ℕ, ∑ a ∈ univ.erase r, z a = z i + z j + z k := by
      intro z
      rw [heq]
      simp [s, sum_insert, hij, hjk, hik, add_assoc]
    refine ⟨(r, 0), fun y _ hy eq => ?_⟩
    have hval := congrArg Fin.val eq
    have htx : trip r x := by
      dsimp only [trip]
      rw [herase x]
      exact hsum
    have hty : trip r y := by
      simp only [E, hx, hy, htx, true_implies] at hval
      by_contra hny
      simp [hny] at hval
    dsimp only [trip] at hty
    rwa [herase y] at hty
  · refine ⟨true, fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; norm_num
    · intro _; norm_num
    · simp [good]
    · simp [good]
    · intro w
      apply Fin.ext
      have htx : trip w.1 (fun _ => 0) := by simp [trip]
      simp [E, good, htx]
    · decide
    · decide

end RandomReport
