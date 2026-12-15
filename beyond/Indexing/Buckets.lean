import Orbit

/-!
# Testing distinctness with a small number of buckets

Let `f : I → O` list the occupied orbit identifiers. The alphabet has
`k` more identifiers than there are positions. An independent uniform
bucket is assigned to each identifier. We test whether the discrepancy
between one copy of the whole alphabet and the input is the sum of
`k` bucket weights, allowing repetitions.

It is enough that sums of `2*k+1` weights determine their histograms.
This covers the vector of bucket counts and short additive codes.
The error bound counts uniform tapes directly.
-/

namespace Orbit.Buckets

open Finset

variable {O I B G : Type*} [Fintype B] [DecidableEq B] [AddCommGroup G]

def hist (s : Finset O) (g : O → B) (b : B) : ℕ :=
  (s.filter (fun x => g x = b)).card

theorem mass (s : Finset O) (g : O → B) : ∑ b, hist s g b = s.card := by
  simpa [hist] using sum_fiberwise s g (fun _ => (1 : ℕ))

def encode (h : B → G) (p : B → ℕ) : G := ∑ b, p b • h b

omit [DecidableEq B] in
theorem encode_add (h : B → G) (p q : B → ℕ) :
    encode h (p + q) = encode h p + encode h q := by
  simp [encode, add_nsmul, sum_add_distrib]

theorem encode_hist (s : Finset O) (g : O → B) (h : B → G) :
    encode h (hist s g) = ∑ o ∈ s, h (g o) := by
  unfold encode hist
  rw [← sum_fiberwise s g (fun o => h (g o))]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_const]
  exact sum_congr rfl fun i hi => congrArg h (mem_filter.mp hi).2.symm

/-- An additive code separating all histograms of a given mass. -/
def Separates (h : B → G) (d : ℕ) : Prop :=
  ∀ p q : B → ℕ, (∑ b, p b) = d → (∑ b, q b) = d → encode h p = encode h q → p = q

/-- The standard basis gives the uncompressed comparison protocol. -/
def units (b a : B) : ℤ := if b = a then 1 else 0

theorem eval_units (p : B → ℕ) (a : B) : encode units p a = (p a : ℤ) := by
  have hev (s : Finset B) :
      (∑ b ∈ s, p b • units b) a = ∑ b ∈ s, if b = a then (p b : ℤ) else 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [sum_insert hb, sum_insert hb, Pi.add_apply, ih]
      by_cases he : b = a <;> simp [Pi.smul_apply, units, he]
  simpa [encode] using hev univ

theorem units_separate (d : ℕ) : Separates (units (B := B)) d := by
  intro p q _ _ e
  funext a
  exact Nat.cast_injective (R := ℤ) (by rw [← eval_units, ← eval_units, e])

variable [Fintype O] [DecidableEq O] [Fintype I]

/-- The public sum of one codeword per identifier, less the sum over positions. -/
def gap (f : I → O) (h : B → G) (g : O → B) : G :=
  (∑ o, h (g o)) - ∑ i, h (g (f i))

noncomputable def accepts (f : I → O) (h : B → G) (k : ℕ) : Finset (O → B) := by
  classical
  exact univ.filter fun g => ∃ p : B → ℕ, (∑ b, p b) = k ∧ gap f h g = encode h p

omit [DecidableEq B] in
theorem mem_accepts (f : I → O) (h : B → G) (k : ℕ) (g : O → B) :
    g ∈ accepts f h k ↔ ∃ p : B → ℕ, (∑ b, p b) = k ∧ gap f h g = encode h p := by
  classical
  simp [accepts]

theorem honest (f : I → O) (h : B → G) (k : ℕ)
    (size : Fintype.card O = Fintype.card I + k) (hf : Function.Injective f) (g : O → B) :
    g ∈ accepts f h k := by
  classical
  apply (mem_accepts ..).mpr
  refine ⟨hist (univ.image f)ᶜ g, ?_, ?_⟩
  · rw [mass, card_compl, card_image_of_injective _ hf, card_univ, size, Nat.add_sub_cancel_left]
  · rw [encode_hist, gap, sub_eq_iff_eq_add, ← sum_add_sum_compl (univ.image f) (fun o => h (g o)),
        add_comm, sum_image hf.injOn]

theorem missing (f : I → O) (k : ℕ)
    (size : Fintype.card O = Fintype.card I + k) (hf : ¬ Function.Injective f) :
    ∃ s : Finset O, s.card = k+1 ∧ ∀ i, f i ∉ s := by
  classical
  have lt : (univ.image f).card < Fintype.card I := by
    rw [← card_univ]
    refine lt_of_le_of_ne card_image_le ?_
    exact fun eq => hf (fun _ _ e => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) e)
  have le : k+1 ≤ (univ.image f)ᶜ.card := by
    rw [card_compl, size]
    omega
  obtain ⟨s, sub, hs⟩ := exists_subset_card_eq le
  exact ⟨s, hs, fun i hi => (mem_compl.mp (sub hi)) (mem_image_of_mem f (mem_univ i))⟩

def outside (s : Finset O) (g : O → B) (o : O) : Option B :=
  if o ∈ s then none else some (g o)

/-- Two successful fillings of the same missing positions agree on the
difference of the missing histogram and the claimed deficit histogram. -/
theorem collision (f : I → O) (h : B → G) (k : ℕ) (sep : Separates h (2*k+1))
    (s : Finset O) (hs : s.card = k+1) (away : ∀ i, f i ∉ s)
    {g g' : O → B} (same : outside s g = outside s g')
    {p q : B → ℕ} (hp : ∑ b, p b = k) (hq : ∑ b, q b = k)
    (e : gap f h g = encode h p) (e' : gap f h g' = encode h q) :
    hist s g + q = hist s g' + p := by
  have out : ∀ o, o ∉ s → g o = g' o := by
    intro o ho
    simpa [outside, ho] using congrFun same o
  have rest : (∑ o ∈ sᶜ, h (g o)) = ∑ o ∈ sᶜ, h (g' o) :=
    sum_congr rfl fun i hi => congrArg h (out _ (mem_compl.mp hi))
  have obs : (∑ i, h (g (f i))) = ∑ i, h (g' (f i)) :=
    sum_congr rfl fun i _ => congrArg h (out _ (away i))
  apply sep
  · simp only [Pi.add_apply, sum_add_distrib, mass, hs, hq]
    omega
  · simp only [Pi.add_apply, sum_add_distrib, mass, hs, hp]
    omega
  rw [encode_add, encode_add, encode_hist, encode_hist, ← e', ← e]
  unfold gap
  rw [← sum_add_sum_compl s (fun o => h (g o)), ← sum_add_sum_compl s (fun o => h (g' o)),
      rest, obs, ← add_sub_assoc, ← add_sub_assoc]
  ac_rfl


variable [Nonempty B]

/-- In each fiber of outside tapes one bucket is unavoidable for success.
The comparison with a single successful tape fixes this bucket once and for all. -/
theorem forced_bucket (f : I → O) (h : B → G) (k : ℕ) (sep : Separates h (2*k+1))
    (s : Finset O) (hs : s.card = k+1) (away : ∀ i, f i ∉ s) (r : O → Option B) :
    ∃ b : B, ∀ g ∈ accepts f h k, outside s g = r → ∃ o ∈ s, g o = b := by
  classical
  by_cases existsHit : ∃ g ∈ accepts f h k, outside s g = r
  · obtain ⟨g, hg, hr⟩ := existsHit
    obtain ⟨p,hp,e⟩ := (mem_accepts ..).mp hg
    have lt : (∑ b, p b) < ∑ b, hist s g b := by rw [hp, mass, hs]; omega
    obtain ⟨b, _, hb⟩ := exists_lt_of_sum_lt lt
    refine ⟨b, ?_⟩
    intro g' hg' hr'
    obtain ⟨q,hq,e'⟩ := (mem_accepts ..).mp hg'
    have eq := congrFun (collision f h k sep s hs away (hr.trans hr'.symm) hp hq e e') b
    simp only [Pi.add_apply] at eq
    have pos : 0 < hist s g' b := by omega
    obtain ⟨o, ho⟩ := card_pos.mp pos
    exact ⟨o, (mem_filter.mp ho).1, (mem_filter.mp ho).2⟩
  · obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨b, fun g hg hr => (existsHit ⟨g,hg,hr⟩).elim⟩

omit [DecidableEq B] [Nonempty B] in
/-- Store a forced position and overwrite it with one free bucket.
The outside tape recovers the bucket to restore. -/
theorem counting (s : Finset O) (a : Finset (O → B)) (bucket : (O → Option B) → B)
    (hits : ∀ g ∈ a, ∃ o ∈ s, g o = bucket (outside s g)) :
    a.card * Fintype.card B ≤ s.card * Fintype.card (O → B) := by
  classical
  have choosePos : ∀ g : ↥a, ∃ o : ↥s, g.val o.val = bucket (outside s g.val) := by
    intro g
    obtain ⟨o,ho,he⟩ := hits g g.property
    exact ⟨⟨o,ho⟩, he⟩
  choose pos hp using choosePos
  let insertCoin : ↥a × B → ↥s × (O → B) :=
    fun p => (pos p.1, Function.update p.1.val (pos p.1).val p.2)
  have inj : Function.Injective insertCoin := by
    rintro ⟨x,u⟩ ⟨y,v⟩ eq
    change (pos x, Function.update x.val (pos x).val u) =
      (pos y, Function.update y.val (pos y).val v) at eq
    have he := congrArg Prod.fst eq
    change pos x = pos y at he
    have hg := congrArg Prod.snd eq
    change Function.update x.val (pos x).val u = Function.update y.val (pos y).val v at hg
    rw [← he] at hg
    have other : ∀ o, o ≠ (pos x).val → x.val o = y.val o := by
      intro o ho
      simpa [ho] using congrFun hg o
    have rest : outside s x.val = outside s y.val := by
      funext o
      by_cases ho : o ∈ s
      · simp [outside, ho]
      · have ne : o ≠ (pos x).val := fun e => ho (e.symm ▸ (pos x).property)
        simp [outside, ho, other o ne]
    apply Prod.ext
    · apply Subtype.ext
      change x.val = y.val
      funext o
      by_cases ho : o = (pos x).val
      · rw [ho, hp, rest, he, hp]
      · exact other _ ho
    · simpa using congrFun hg (pos x).val
  simpa using Fintype.card_le_of_injective _ inj

theorem false_negative (f : I → O) (h : B → G) (k : ℕ)
    (size : Fintype.card O = Fintype.card I + k) (hf : ¬ Function.Injective f)
    (sep : Separates h (2*k+1)) :
    (accepts f h k).card * Fintype.card B ≤ (k+1) * Fintype.card (O → B) := by
  obtain ⟨s,hs,away⟩ := missing f k size hf
  choose bucket prop using forced_bucket f h k sep s hs away
  have hit : ∀ g ∈ accepts f h k, ∃ o ∈ s, g o = bucket (outside s g) :=
    fun g hg => prop (outside s g) g hg rfl
  simpa only [hs] using counting s _ _ hit

section Combined

variable {A : Type*} [Fintype A] [AddCommGroup A] [DecidableEq A]

omit [Nonempty B] in
theorem no_match (z : A) (x : I → A) (hx : Function.Injective x)
    (k : ℕ) (size : (names z).card = Fintype.card I + k)
    (no : ¬ ∃ i j, i ≠ j ∧ x i + x j = z) (h : B → G) (g : ↥(names z) → B) :
    g ∈ accepts (fun i => idOf z (x i)) h k :=
  honest _ h k (by simpa using size) ((idOf_injective_iff z x hx).mpr no) g

theorem match_error (z : A) (x : I → A) (hx : Function.Injective x)
    (k : ℕ) (size : (names z).card = Fintype.card I + k)
    (yes : ∃ i j, i ≠ j ∧ x i + x j = z)
    (h : B → G) (sep : Separates h (2*k+1)) (enough : 3*(k+1) ≤ Fintype.card B) :
    3 * (accepts (fun i => idOf z (x i)) h k).card ≤ Fintype.card (↥(names z) → B) := by
  let f := fun i => idOf z (x i)
  have bad : ¬ Function.Injective f := fun hi => (idOf_injective_iff z x hx).mp hi yes
  have hb := false_negative f h k (by simpa using size) bad sep
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  calc
    _ = (accepts f h k).card * (3*(k+1)) := by rw [Nat.mul_comm 3, Nat.mul_assoc]
    _ ≤ (accepts f h k).card * Fintype.card B := Nat.mul_le_mul_left _ enough
    _ ≤ (k+1) * Fintype.card (↥(names z) → B) := hb
    _ = _ := Nat.mul_comm ..

end Combined


omit [Nonempty B] in
/-- For the vector code the test is exactly one comparison per bucket. -/
theorem comparison_iff (f : I → O) (k : ℕ) (size : Fintype.card O = Fintype.card I + k)
    (g : O → B) :
    g ∈ accepts f units k ↔ ∀ b, hist univ (g ∘ f) b ≤ hist univ g b := by
  rw [mem_accepts]
  have e : gap f units g =
      encode units (hist univ g) - encode units (hist univ (g ∘ f)) := by
    rw [encode_hist, encode_hist]
    rfl
  constructor
  · rintro ⟨p, _, ep⟩ b
    rw [e] at ep
    have hb := congrFun ep b
    rw [Pi.sub_apply, eval_units, eval_units, eval_units] at hb
    omega
  · intro hl
    let p := fun b => hist univ g b - hist univ (g ∘ f) b
    have ea : ∀ b, hist univ g b = p b + hist univ (g ∘ f) b :=
      fun b => (Nat.sub_add_cancel (hl b)).symm
    refine ⟨p, ?_, ?_⟩
    · have eq := sum_congr (s₁ := univ) rfl fun i _ => ea i
      rw [mass, sum_add_distrib, mass, card_univ, card_univ] at eq
      omega
    · rw [e, sub_eq_iff_eq_add, ← encode_add]
      exact congrArg (encode units) (funext ea)

end Orbit.Buckets

#print axioms Orbit.Buckets.mass
#print axioms Orbit.Buckets.encode_add
#print axioms Orbit.Buckets.encode_hist
#print axioms Orbit.Buckets.eval_units
#print axioms Orbit.Buckets.units_separate
#print axioms Orbit.Buckets.honest
#print axioms Orbit.Buckets.missing
#print axioms Orbit.Buckets.collision
#print axioms Orbit.Buckets.forced_bucket
#print axioms Orbit.Buckets.counting
#print axioms Orbit.Buckets.false_negative
#print axioms Orbit.Buckets.no_match
#print axioms Orbit.Buckets.match_error
#print axioms Orbit.Buckets.comparison_iff
