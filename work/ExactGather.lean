import TickCount
import Network

/-!
An ordinary grid-softmax head acts as an integer sum over selected keys.
The first L+2 value coordinates carry public dyadic constants. The first
positive response contains the number of selected rows in its grid ticks.
The remaining coordinates carry integer payloads, so their common
rounded attention weight cancels exactly. A nonempty selection is required.
-/
noncomputable section
namespace ExactGather
open Grid Finset
variable {L N : ℕ}

def score (L : ℕ) (a b : ℕ) : ℝ := -192 * (L:ℝ) * ((a:ℝ)-b)^2

/-- Ordinary Q,K coordinates. A false mask bit at the source means the
row is a zero-logit reference, whose data coordinates will be zeroed. -/
def Q (L a : ℕ) : Fin 3 → ℝ := ![-192*(L:ℝ)*a^2,384*(L:ℝ)*a,-192*(L:ℝ)]
def K (b : ℕ) (real : Bool) : Fin 3 → ℝ :=
  if real then ![1,(b:ℝ),(b:ℝ)^2] else ![0,0,0]

theorem dot (L a b : ℕ) (real : Bool) :
    ∑ i, Q L a i * K b real i = if real then score L a b else 0 := by
  cases real <;> simp [Q,K,Fin.sum_univ_three,score]; ring

def logits (L a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool) (j : Fin N) :=
  ∑ i, Q L a i * K (k j) (active j) i

def selected (a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool) :=
  univ.filter (fun j => active j = false ∨ a = k j)

def valid (a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool) :=
  (selected a k active).Nonempty

def weight (L c : ℕ) := q ((2:ℝ)^L) (1/(c:ℝ))

def read (L a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool) (v : Fin N → ℝ) :=
  FullHead.head ((2:ℝ)^L) (logits L a k active) v

theorem head (hl : 2 ≤ L) (a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool)
    (v : Fin N → ℝ) :
    read L a k active v =
    ∑ j ∈ selected a k active, q ((2:ℝ)^L) (weight L #(selected a k active) * v j) := by
  let R := (2:ℝ)^L
  let S := selected a k active
  have he (j) : q R (Real.exp (logits L a k active j)) = if j ∈ S then 1 else 0 := by
    unfold logits
    rw [dot]
    cases ha : active j
    · simp [S,selected,ha,FullHead.grid_one,R]
    · simpa [S,selected,ha,score] using q_exp_indicator hl (rfl : R = (2:ℝ)^L) a (k j)
  have hz : ∑ j, q R (Real.exp (logits L a k active j)) = (#S:ℝ) := by
    simp_rw [he]; simp
  unfold read FullHead.head
  dsimp only
  change (∑ j, q R (q R (q R (Real.exp (logits L a k active j)) /
    (∑ j, q R (Real.exp (logits L a k active j)))) * v j)) =
    ∑ j ∈ S, q R (weight L #S * v j)
  rw [hz]
  have hzero : q R 0 = 0 := by simp [q]
  rw [← sum_filter_of_ne (s:=univ) (p:=fun j => j ∈ S) (by
    intro i _ hi
    by_contra he'
    simp [he,he',hzero] at hi)]
  rw [show univ.filter (fun j => j ∈ S) = S by ext; simp]
  exact sum_congr rfl fun j hj => by rw [he,if_pos hj]; rfl

def size (L a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool) :=
  TickCount.first ((2:ℝ)^L) L (fun h => read L a k active (fun _ => (2:ℝ)^h / ((2:ℝ)^L)^192))

theorem size_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k : Fin N → ℕ)
    (active : Fin N → Bool) (ha : valid a k active) :
    size L a k active = #(selected a k active) := by
  have hcard : #(selected a k active) ≤ 2^L := (show #(selected a k active) ≤ N from
    (card_le_univ _).trans_eq (Fintype.card_fin _)).trans hn
  unfold size
  rw [← TickCount.recover hl (card_pos.mpr ha) hcard]
  congr 1
  funext h
  rw [head hl,sum_const,nsmul_eq_mul]
  rfl

theorem grid_mul {R : ℝ} (hR : 0 < R) (x : ℝ) (n : ℕ) :
    q R (q R x * n) = q R x * n := by
  unfold q
  have hr : R^192 ≠ 0 := by positivity
  have h (z : ℤ) : (z:ℝ)/R^192*n*R^192 = ((z*n:ℤ):ℝ) := by push_cast; field_simp
  rw [h,Int.floor_intCast,Int.cast_mul,Int.cast_natCast]
  ring

theorem positive (_hl : 2 ≤ L) {c : ℕ} (hc : 1 ≤ c) (hn : c ≤ 2^L) :
    0 < weight L c := by
  let R := (2:ℝ)^L
  have hr : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hi : (1:ℝ) ≤ 1/(c:ℝ)*R^192 := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
    exact (show (c:ℝ) ≤ R by unfold R; exact_mod_cast hn).trans (le_self_pow₀ hr (by norm_num))
  have hz : 0 < ⌊1/(c:ℝ)*R^192⌋ := by exact Int.floor_pos.mpr hi
  unfold weight q
  exact div_pos (Int.cast_pos.mpr hz) (by positivity)

/-- All payload coordinates use the same logit vector and tick channels. -/
def gather (L a : ℕ) (k : Fin N → ℕ) (active : Fin N → Bool) (v : Fin N → ℕ) :=
  ⌊read L a k active (fun j => if active j then (v j:ℝ) else 0) /
    weight L (size L a k active)⌋₊

private theorem term_eq (L c a b v : ℕ) (u : Bool) :
    (if u = false ∨ a = b then
      q ((2:ℝ)^L) (weight L c * (if u = true then (v:ℝ) else 0)) else 0) =
    weight L c * ((if u = true ∧ a = b then v else 0 : ℕ) : ℝ) := by
  cases u
  · simp [q]
  · by_cases h : a = b
    · simp [h,weight,grid_mul (by positivity : (0:ℝ) < 2^L)]
    · simp [h]

theorem gather_eq (hl : 2 ≤ L) (hn : N ≤ 2^L) (a : ℕ) (k : Fin N → ℕ)
    (active : Fin N → Bool) (ha : valid a k active) (v : Fin N → ℕ) :
    gather L a k active v =
    ∑ j, if active j = true ∧ a = k j then v j else 0 := by
  let S := selected a k active
  have hc : #S ≤ 2^L := (card_le_univ _).trans ((Fintype.card_fin _).le.trans hn)
  have hw := positive hl (card_pos.mpr ha) hc
  unfold gather
  rw [size_eq hl hn _ _ _ ha,head hl]
  have he : (∑ j ∈ S, q ((2:ℝ)^L) (weight L #S *
      (if active j then (v j:ℝ) else 0))) =
      weight L #S * ((∑ j, if active j = true ∧ a = k j then v j else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum,mul_sum]
    conv_lhs => unfold S selected; rw [sum_filter]
    exact sum_congr rfl fun j _ => term_eq L #S a (k j) (v j) (active j)
  rw [he,mul_div_cancel_left₀ _ hw.ne',Nat.floor_natCast]

end ExactGather
