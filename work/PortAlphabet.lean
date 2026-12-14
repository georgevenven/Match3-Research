import PortCompiler

/-! One signed dyadic alphabet covers the entire chain. -/
noncomputable section
namespace PortAlphabet
open PortWord PortStage Finset PortMatrix FourierLayer Grid
open scoped Classical

variable {L N B : ℕ}

def ticks (L : ℕ) : ℤ := 2^(384*L)
def words (L : ℕ) :=
  (Icc (-(ticks L)) (ticks L)).image (fun z : ℤ => (z : ℝ)/(base L)^192)

theorem size (L : ℕ) : #(words L) ≤ 2^(384*L+2) := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  have hc : ticks L + 1 - -ticks L = ((2*2^(384*L)+1:ℕ):ℤ) := by
    unfold ticks
    push_cast
    ring
  rw [hc,Int.toNat_natCast,pow_add]
  have : 1 ≤ 2^(384*L) := Nat.one_le_two_pow
  omega

theorem mem {z : ℤ} (hz : |z| ≤ ticks L) :
    (z:ℝ)/(base L)^192 ∈ words L :=
  mem_image_of_mem _ (mem_Icc.mpr (abs_le.mp hz))

theorem scalar {x : ℝ} (hg : grid L x) (hx : |x| ≤ (base L)^192) :
    x ∈ words L := by
  obtain ⟨z,rfl⟩ := hg
  apply mem
  have h0 : 0 < (base L)^192 := by unfold base; positivity
  rw [abs_div,abs_of_pos h0,div_le_iff₀ h0,← pow_add] at hx
  unfold base at hx
  rw [← pow_mul, Nat.mul_comm] at hx
  unfold ticks
  exact_mod_cast hx

theorem pow (hl : 2 ≤ L) {u v : ℕ} (hu : u ≤ v) : (base L)^u ≤ (base L)^v :=
  pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 4).trans (HeadError.four_le_two_pow hl)) hu

theorem of_query (hl : 2 ≤ L) {x : ℝ} (hx : query L x) : x ∈ words L :=
  scalar hx.1 (hx.2.trans (pow hl (by decide)))

theorem of_key (hl : 2 ≤ L) {x : ℝ} (hx : key L x) : x ∈ words L :=
  of_query hl (from_key hx)

theorem of_value (hl : 2 ≤ L) {x : ℝ} (hx : value L x) : x ∈ words L := by
  refine scalar hx.1 (hx.2.trans ?_)
  calc
    4*(base L)^2 ≤ base L * (base L)^2 :=
      mul_le_mul_of_nonneg_right (HeadError.four_le_two_pow hl) (sq_nonneg _)
    _ = (base L)^3 := by ring
    _ ≤ _ := pow hl (by decide)

theorem zero (hl : 2 ≤ L) : (0:ℝ) ∈ words L := of_value hl (small_zero L).2.2
theorem one (hl : 2 ≤ L) : (1:ℝ) ∈ words L := by
  simpa using of_value hl (small_nat hl Nat.one_le_two_pow).2

theorem partial_dot (hl : 2 ≤ L) {a b : Port (J L) (O B)} (ha : Good L a) (hb : Good L b)
    (s : Finset (J L)) : (∑ t ∈ s, a.ask t * b.key t) ∈ words L := by
  apply scalar
  · have he (t : J L) : grid L (a.ask t * b.key t) := by
      obtain ⟨u,hu⟩ := (ha.1 t).1
      obtain ⟨v,hv⟩ := (hb.2.1 t).1
      refine ⟨u*v,?_⟩
      rw [hu,hv,Int.cast_mul]
      ring
    choose z hz using he
    refine ⟨∑ t ∈ s, z t,?_⟩
    rw [Int.cast_sum,Finset.sum_div]
    exact sum_congr rfl (fun t _ => hz t)
  · have hr : 4 ≤ base L := HeadError.four_le_two_pow hl
    have hL : (L:ℝ) ≤ base L := by
      unfold base
      exact_mod_cast Nat.lt_two_pow_self.le
    have hc : (#s:ℝ) ≤ (base L)^2 := by
      have h : #s ≤ L+3 := (card_le_univ _).trans_eq (Fintype.card_fin _)
      have hc' : (#s:ℝ) ≤ (L:ℝ)+3 := by exact_mod_cast h
      nlinarith
    calc
      _ ≤ ∑ t ∈ s, |a.ask t * b.key t| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ s, (base L)^10 * (base L)^10 := by
        refine sum_le_sum fun t _ => ?_
        rw [abs_mul]
        exact mul_le_mul (ha.1 t).2 (hb.2.1 t).2 (abs_nonneg _) (by positivity)
      _ = (#s:ℝ) * ((base L)^10 * (base L)^10) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (base L)^2 * ((base L)^10 * (base L)^10) := by gcongr
      _ = (base L)^22 := by ring
      _ ≤ _ := pow hl (by decide)

theorem head [NeZero N] (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (t v : Fin N → ℝ)
    (hv : ∀ j, |v j| ≤ 4*(base L)^2) : (prim L mode).eval t v ∈ words L := by
  rw [primitive]
  cases mode with
  | fixed =>
    obtain ⟨z,hz,he⟩ := HeadWords.output hl rfl hn t v hv
    change FullHead.head (base L) t v ∈ words L
    rw [he]; exact mem hz
  | boundary =>
    let y := (∑ j, Real.exp (t j) * v j) / ∑ j, Real.exp (t j)
    have hZ : 0 < ∑ j, Real.exp (t j) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
    have hy : |y| ≤ 4*(base L)^2 := by
      rw [show y = _ from rfl,abs_div,abs_of_pos hZ,div_le_iff₀ hZ]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_comm (4*(base L)^2)]
      exact mul_le_mul_of_nonneg_left (hv j) (Real.exp_pos _).le
    have hr : 4 ≤ base L := HeadError.four_le_two_pow hl
    have he := q_err hr y
    have hu : (1:ℝ)/(base L)^192 ≤ 1 :=
      one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by linarith)) |>.trans (by norm_num)
    refine scalar (q_grid L y) (le_trans ?_ (pow hl (show 4 ≤ 192 by decide)))
    have hs : (16:ℝ) ≤ (base L)^2 := by nlinarith
    have hb : 4*(base L)^2 + 1 ≤ (base L)^4 := by nlinarith [sq_nonneg ((base L)^2 - 4)]
    change |q (base L) y| ≤ (base L)^4
    exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp hy,abs_le.mp he]))

end PortAlphabet
