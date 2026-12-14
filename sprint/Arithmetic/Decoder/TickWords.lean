import TickNet
import Words

/-!
The affine cycle network fits the existing dyadic alphabet on every input,
including repeated labels, malformed labels and missing or repeated markers.
Correctness is asserted only on the encoded promise.
-/
noncomputable section
namespace Arithmetic.TickGate
open ArithmeticCycle PosFree SparseLayer BucketNet CycleNet Finset TraceWords
open scoped Classical
variable {n l L k : ℕ} {g : ℝ} {P : Primitive}

private lemma grid_mem {z : ℤ} (h : |z| ≤ wordTicks L) :
    (z:ℝ) / ((2:ℝ)^L)^192 ∈ words L :=
  mem_image_of_mem _ (mem_Icc.mpr (abs_le.mp h))

private lemma neg_mem {u : ℝ} (h : u ∈ words L) : -u ∈ words L := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  rw [← neg_div, ← Int.cast_neg]
  apply grid_mem
  rw [abs_neg]
  exact abs_le.mpr (mem_Icc.mp hz)

private lemma quarter_mem (hL : 2 ≤ L) (hk : k ≤ 4 * 2^L) :
    (k:ℝ)/4 ∈ words L := by
  let z : ℤ := k * (2:ℤ)^(192*L-2)
  have hp : ((2:ℝ)^L)^192 = 4 * (2:ℝ)^(192*L-2) := by
    rw [←pow_mul,show L*192 = 2+(192*L-2) by omega,pow_add]
    norm_num
  have hz : |z| ≤ wordTicks L := by
    unfold z wordTicks
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((4:ℤ)*2^L)*2^(192*L-2) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hk) (by positivity)
      _ = (2:ℤ)^(2+L+(192*L-2)) := by rw [pow_add,pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show (k:ℝ)/4 = (z:ℝ) / ((2:ℝ)^L)^192 by
    unfold z
    push_cast
    rw [hp]
    field_simp]
  exact grid_mem hz

private lemma values (hL : 2 ≤ L) :
    payload ((2:ℝ)^L) ∈ words L ∧ |payload ((2:ℝ)^L)| ≤ 1 := by
  have h4 : (4:ℝ) ≤ ((2:ℝ)^L)^192 := by
    rw [←pow_mul,show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have hz : |(3:ℤ)| ≤ wordTicks L := by
      unfold wordTicks
      exact le_trans (show |(3:ℤ)| ≤ 2^2 by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    simpa [payload] using grid_mem hz
  · unfold payload
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith

private lemma six_cases {α : Type} {p : α → Prop} {a b c d e f : α}
    (ha : p a) (hb : p b) (hc : p c) (hd : p d) (he : p e) (hf : p f) :
    ∀ o : F, p (![a,b,c,d,e,f] o) := by
  intro o
  fin_cases o
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

private lemma finish_ok (hL : 2 ≤ L) (hg : -g ∈ words L)
    (hp : ∀ (t v : Fin n → ℝ), (∀ j, |v j| ≤ 1) → P.eval t v ∈ words L)
    (m t : Fin n → Prop) :
    BlockOK (words L) P (finish ((2:ℝ)^L) g) (fun i => flags (m i) (t i)) := by
  let R := (2:ℝ)^L
  let X := fun i => flags (m i) (t i)
  let A := finish R g
  have h0 := zero_mem_words L
  have h1 : (1:ℝ) ∈ words L := by
    simpa using quarter_mem (k := 4) hL (by have : 1 ≤ 2^L := Nat.one_le_two_pow; omega)
  have hv := (values hL).1
  have hz : ∀ i, project (X i) (0 : Vec) ∈ words L := fun i => by rw [pj_zero]; exact h0
  have hs {c : ℝ} (hc : c ∈ words L) (j u : F) : select j c u ∈ words L := by
    unfold select
    split <;> assumption
  have hb {c : ℝ} (hc : c ∈ words L) (r : Prop) : bit r * c ∈ words L := by
    by_cases h : r <;> simp [bit,h,hc,h0]
  have hq : MatrixOK (words L) A.Q X := by
    constructor
    · intro _ o u
      exact six_cases (p := fun r : Vec => r u ∈ words L)
        (six_cases (p := fun a => a ∈ words L) hg hg h0 h0 h0 h0 u) (hs hg 2 u) h0 h0 h0 h0 o
    · intro i _ o
      refine six_cases (p := fun r : Vec => project (X i) r ∈ words L) ?_ ?_
        (hz i) (hz i) (hz i) (hz i) o
      · dsimp only
        rw [show X i = flags (m i) (t i) by rfl,query_const]
        exact hg
      · dsimp only
        rw [project_select]
        exact hb hg _
  have hk : MatrixOK (words L) A.K X := by
    constructor
    · intro _ o u
      exact six_cases (p := fun r : Vec => r u ∈ words L)
        (hs h1 2 u) (hs h1 3 u) h0 h0 h0 h0 o
    · intro i _ o
      refine six_cases (p := fun r : Vec => project (X i) r ∈ words L) ?_ ?_
        (hz i) (hz i) (hz i) (hz i) o
      · dsimp only
        rw [project_select]
        exact hb h1 _
      · dsimp only
        rw [project_select]
        exact hb h1 _
  have hval (i : Fin n) (o : F) :
      project (X i) (A.V () o) ∈ words L ∧ |project (X i) (A.V () o)| ≤ 1 := by
    have hzero : project (X i) (0 : Vec) ∈ words L ∧ |project (X i) (0 : Vec)| ≤ 1 :=
      ⟨hz i,by rw [pj_zero]; norm_num⟩
    refine six_cases (p := fun r : Vec => project (X i) r ∈ words L ∧ |project (X i) r| ≤ 1)
      ?_ hzero hzero hzero hzero hzero o
    dsimp only
    rw [show X i = flags (m i) (t i) by rfl,probe_value]
    split
    · exact values hL
    · exact ⟨h0,by norm_num⟩
  have hV : MatrixOK (words L) A.V X := by
    refine ⟨?_,fun i _ o => (hval i o).1⟩
    intro _ o u
    exact six_cases (p := fun r : Vec => r u ∈ words L)
      (six_cases (p := fun a => a ∈ words L) hv hv (neg_mem hv) (neg_mem hv) h0 h0 u)
      h0 h0 h0 h0 h0 o
  have head (i : Fin n) (h : Unit) (o : F) : coord P A X i h o ∈ words L :=
    hp _ _ (fun j => (hval j o).2)
  refine ⟨hq,hk,hV,?_,head,?_⟩
  · intro h i j
    cases h
    rw [probe_score]
    split <;> assumption
  · intro i o
    rw [raw,Fintype.sum_unique]
    exact head i () o

theorem fits (hL : 2 ≤ L) (hn0 : 0 < n) (hn : n ≤ 2^L)
    (hP : EitherGrid P L) (hk : k ≤ 2*n)
    (labels : Labels) (hkey : ∀ u, labels.key u ≤ n) (B : ℕ) :
    Fits (words L) P (network labels n L ((k:ℝ)/4)) n B := by
  have hp : ∀ (t v : Fin n → ℝ), (∀ j, |v j| ≤ 1) → P.eval t v ∈ words L := by
    rcases hP with rfl | rfl
    · exact fixed_eval_mem_words hL hn
    · exact outputGrid_eval_mem_words hL hn0
  have hg := neg_mem (quarter_mem (k := k) hL (by omega))
  intro x hx
  have old := fits_of_eval hL hn labels hkey (cut n) hp B x hx
  rw [net,Uses,Uses] at old
  rw [network,Uses,Uses,Uses]
  let X := enc labels ∘ x
  let y := raw P (first (BucketNet.gap L) (cut n)) X
  have hlast := finish_ok hL hg hp
    (fun i => cut n ≤ y i 0 ∧ cut n ≤ y i 1) (fun i => cut n ≤ y i 2)
  exact ⟨old.1,old.2.1,old.2.2.1,hlast,hlast.sum⟩

theorem one_head_affine (hN : 10 ≤ N n l) (hl : l ≤ 2)
    (hL : 2 ≤ L) (hn : N n l ≤ 2^L) :
    ∃ k : ℕ, k ≤ 2*N n l ∧ (words L).card ≤ 2^(384*L+2) ∧
      let T := cycle n l L ((k:ℝ)/4)
      cost T (384*L+2) = 12*(384*L+2) ∧
      ∀ P, EitherGrid P L →
        Fits (words L) P T (N n l) (M n l) ∧
        ∀ (X Y Z : Fin n → Bool) (strict : Bool) (i : Fin (N n l)),
          affineAnswer ((2:ℝ)^L) (run P T.blocks (T.embed ∘ numericRowLabel X Y Z) i) =
            (if Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i then 1 else 0) ∧
          output P T (numericRowLabel X Y Z) i =
            (if Arithmetic.Reject.Accept (M n l) strict (numericRowLabel X Y Z) i then 1 else 0) := by
  obtain ⟨k,hk,hg⟩ := calibration hN
  refine ⟨k,hk,words_card L,size _ _ _ _ _,?_⟩
  intro P hP
  refine ⟨fits hL (by omega) hn hP hk _ (key_bound n l) _,?_⟩
  exact fun X Y Z strict i => ⟨affine_all_rows hN hl hL hn hP hg X Y Z strict i,
    bit_all_rows hN hl hL hn hP hg X Y Z strict i⟩

#print axioms Arithmetic.TickGate.fits
#print axioms Arithmetic.TickGate.one_head_affine
end Arithmetic.TickGate
