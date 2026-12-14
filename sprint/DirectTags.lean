import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Standalone formalization of the exact hard-input arithmetic embedding from
`sprint/direct-product.md` and `sprint/check_lower.py`.

For `16 ≤ N`, positive parameters `r, t` with `P = t * r` and `2 * P + t ≤ N`,
and any bit vectors `X, Y : Fin P → Bool`, `encode N t r X Y : Fin N → ℕ`
produces `N` pairwise distinct values in `[0, N^4)` (including padding), with
input-independent public rows `q_i` and padding rows, such that every public
row `q_i` has a zero-sum triple modulo `N^4` with arbitrary partners `j, k`
(including index reuse) iff `∃ z : Fin P, z.val / r = i.val ∧ X z = true ∧ Y z = true`,
and every such match comes from `(aIdx z, bIdx z)` in forward or reverse order.
-/

namespace DirectTags

abbrev P (t r : ℕ) : ℕ := t * r

def K (N : ℕ) : ℕ := 4 * N ^ 2

def M (N : ℕ) : ℕ := N ^ 4

def aVal (N : ℕ) (x : Bool) (z : ℕ) : ℕ :=
  (if x then 1 else 7) * K N + z

def bVal (N t r : ℕ) (y : Bool) (z : ℕ) : ℕ :=
  (if y then 3 else 10) * K N + P t r * (z / r) + P t r - 1 - z

def qVal (N t r : ℕ) (i : ℕ) : ℕ :=
  M N - 4 * K N - P t r * i - P t r + 1

def padVal (N : ℕ) (j : ℕ) : ℕ :=
  16 * K N + j

def aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) : Fin N :=
  ⟨z.val, by omega⟩

def bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) : Fin N :=
  ⟨P t r + z.val, by omega⟩

def qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (i : Fin t) : Fin N :=
  ⟨2 * P t r + i.val, by omega⟩

def padIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (j : Fin (N - 2 * P t r - t)) : Fin N :=
  ⟨2 * P t r + t + j.val, by omega⟩

def encode (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) : ℕ :=
  if h1 : u.val < P t r then
    aVal N (X ⟨u.val, h1⟩) u.val
  else if h2 : u.val < 2 * P t r then
    bVal N t r (Y ⟨u.val - P t r, by omega⟩) (u.val - P t r)
  else if u.val < 2 * P t r + t then
    qVal N t r (u.val - 2 * P t r)
  else
    padVal N (u.val - (2 * P t r + t))

theorem encode_aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    encode N t r X Y (aIdx h z) = aVal N (X z) z.val := by
  simp [encode, aIdx, z.isLt]

theorem encode_bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    encode N t r X Y (bIdx h z) = bVal N t r (Y z) z.val := by
  have h1 : ¬ P t r + z.val < P t r := by omega
  have h2 : P t r + z.val < 2 * P t r := by omega
  simp [encode, bIdx, h1, h2]

theorem encode_qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (i : Fin t) :
    encode N t r X Y (qIdx h i) = qVal N t r i.val := by
  have h1 : ¬ 2 * P t r + i.val < P t r := by omega
  have h2 : ¬ 2 * P t r + i.val < 2 * P t r := by omega
  have h3 : 2 * P t r + i.val < 2 * P t r + t := by omega
  simp [encode, qIdx, h1, h2, h3]

theorem encode_padIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (j : Fin (N - 2 * P t r - t)) :
    encode N t r X Y (padIdx h j) = padVal N j.val := by
  have h1 : ¬ 2 * P t r + t + j.val < P t r := by omega
  have h2 : ¬ 2 * P t r + t + j.val < 2 * P t r := by omega
  have h3 : ¬ 2 * P t r + t + j.val < 2 * P t r + t := by omega
  simp [encode, padIdx, h1, h2, h3]

/-! ### Signed representative decomposition -/

private def tag (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) : ℤ :=
  if h1 : u.val < P t r then
    if X ⟨u.val, h1⟩ then 1 else 7
  else if h2 : u.val < 2 * P t r then
    if Y ⟨u.val - P t r, by omega⟩ then 3 else 10
  else if u.val < 2 * P t r + t then
    -4
  else
    16

private def offset (N t r : ℕ) (u : Fin N) : ℤ :=
  if u.val < P t r then
    (u.val : ℤ)
  else if u.val < 2 * P t r then
    (P t r : ℤ) * (((u.val - P t r) / r : ℕ) : ℤ) + (P t r : ℤ) - 1 - ((u.val - P t r : ℕ) : ℤ)
  else if u.val < 2 * P t r + t then
    -((P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) + (P t r : ℤ) - 1)
  else
    ((u.val - (2 * P t r + t) : ℕ) : ℤ)

private def signed (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) : ℤ :=
  tag N t r X Y u * (K N : ℤ) + offset N t r u

private lemma P_pos {t r : ℕ} (ht : 0 < t) (hr : 0 < r) : 0 < P t r :=
  Nat.mul_pos ht hr

private lemma Pt_lt_sq {N t r : ℕ} (ht : 0 < t) (hr : 0 < r) (h : 2 * P t r + t ≤ N) :
    P t r * t < N ^ 2 := by
  have hP : 0 < P t r := P_pos ht hr
  have hPN : P t r < N := by omega
  have htN : t < N := by omega
  nlinarith

private lemma N_sq_ge {N : ℕ} (hN : 16 ≤ N) : 256 ≤ N ^ 2 := by
  nlinarith

private lemma M_ge_256_sq {N : ℕ} (hN : 16 ≤ N) : 256 * N ^ 2 ≤ M N := by
  have hsq : 256 ≤ N ^ 2 := N_sq_ge hN
  have hM : M N = N ^ 2 * N ^ 2 := by unfold M; ring
  nlinarith

private lemma tag_mem (N t r : ℕ) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    tag N t r X Y u = 1 ∨ tag N t r X Y u = 7 ∨ tag N t r X Y u = 3 ∨
      tag N t r X Y u = 10 ∨ tag N t r X Y u = -4 ∨ tag N t r X Y u = 16 := by
  unfold tag
  split_ifs <;> simp

private lemma offset_bounds {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (u : Fin N) :
    -((N : ℤ) ^ 2) < offset N t r u ∧ offset N t r u < (N : ℤ) ^ 2 := by
  have hP : 0 < P t r := P_pos ht hr
  have hPt : P t r * t < N ^ 2 := Pt_lt_sq ht hr h
  unfold offset
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceIte]
    have hlt : u.val < N ^ 2 := by nlinarith
    have hltZ : (u.val : ℤ) < (N : ℤ) ^ 2 := by exact_mod_cast hlt
    omega
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceIte]
      have hz : u.val - P t r < P t r := by omega
      have hdiv : (u.val - P t r) / r < t := (Nat.div_lt_iff_lt_mul hr).mpr hz
      have hbound : P t r * ((u.val - P t r) / r) + P t r ≤ P t r * t := by
        have hstep : (u.val - P t r) / r + 1 ≤ t := hdiv
        nlinarith
      have hmul_nonneg : (0 : ℤ) ≤ (P t r : ℤ) * (((u.val - P t r) / r : ℕ) : ℤ) := by positivity
      have hboundZ : (P t r : ℤ) * (((u.val - P t r) / r : ℕ) : ℤ) + (P t r : ℤ) < (N : ℤ) ^ 2 := by
        exact_mod_cast (lt_of_le_of_lt hbound hPt)
      omega
    · by_cases h3 : u.val < 2 * P t r + t
      · simp only [h1, h2, h3, ↓reduceIte]
        have hi : u.val - 2 * P t r < t := by omega
        have hbound : P t r * (u.val - 2 * P t r) + P t r ≤ P t r * t := by
          have hstep : (u.val - 2 * P t r) + 1 ≤ t := hi
          nlinarith
        have hmul_nonneg : (0 : ℤ) ≤ (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) := by positivity
        have hboundZ : (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) + (P t r : ℤ) < (N : ℤ) ^ 2 := by
          exact_mod_cast (lt_of_le_of_lt hbound hPt)
        omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have hle : u.val - (2 * P t r + t) ≤ u.val := Nat.sub_le _ _
        have hlt : u.val - (2 * P t r + t) < N ^ 2 := by
          have := u.isLt
          nlinarith
        have hltZ : ((u.val - (2 * P t r + t) : ℕ) : ℤ) < (N : ℤ) ^ 2 := by exact_mod_cast hlt
        omega

private lemma encode_eq_signed_of_not_q {N t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (X Y : Fin (P t r) → Bool) (u : Fin N)
    (hq : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val) :
    (encode N t r X Y u : ℤ) = signed N t r X Y u := by
  have hP : 0 < P t r := P_pos ht hr
  unfold encode signed tag offset
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte, ↓reduceIte, aVal]
    cases X ⟨u.val, h1⟩ <;> simp
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, bVal]
      have hz : u.val - P t r < P t r := by omega
      cases Y ⟨u.val - P t r, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h10 : 1 ≤ 10 * K N + P t r * ((u.val - P t r) / r) + P t r := by omega
        have h10' : u.val - P t r ≤ 10 * K N + P t r * ((u.val - P t r) / r) + P t r - 1 := by omega
        rw [Nat.cast_sub h10', Nat.cast_sub h10]
        push_cast
        ring
      · simp only [↓reduceIte]
        have h3 : 1 ≤ 3 * K N + P t r * ((u.val - P t r) / r) + P t r := by omega
        have h3' : u.val - P t r ≤ 3 * K N + P t r * ((u.val - P t r) / r) + P t r - 1 := by omega
        rw [Nat.cast_sub h3', Nat.cast_sub h3]
        push_cast
        ring
    · have h3 : ¬ u.val < 2 * P t r + t := by omega
      simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, padVal]
      push_cast
      ring

private lemma encode_eq_M_add_signed_of_q {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N)
    (hq1 : ¬ u.val < 2 * P t r) (hq2 : u.val < 2 * P t r + t) :
    (encode N t r X Y u : ℤ) = (M N : ℤ) + signed N t r X Y u := by
  have hP : 0 < P t r := P_pos ht hr
  have hPt : P t r * t < N ^ 2 := Pt_lt_sq ht hr h
  have hM : 256 * N ^ 2 ≤ M N := M_ge_256_sq hN
  have h1 : ¬ u.val < P t r := by omega
  have hi : u.val - 2 * P t r < t := by omega
  have hPi : P t r * (u.val - 2 * P t r) + P t r ≤ P t r * t := by
    have : (u.val - 2 * P t r) + 1 ≤ t := hi
    nlinarith
  have hsub : 4 * K N + P t r * (u.val - 2 * P t r) + P t r ≤ M N := by
    unfold K; omega
  unfold encode signed tag offset
  simp only [h1, hq1, hq2, ↓reduceDIte, ↓reduceIte, qVal]
  have hsub1 : 4 * K N ≤ M N := by omega
  have hsub2 : P t r * (u.val - 2 * P t r) ≤ M N - 4 * K N := by omega
  have hsub3 : P t r ≤ M N - 4 * K N - P t r * (u.val - 2 * P t r) := by omega
  rw [Nat.cast_add, Nat.cast_sub hsub3, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
  push_cast
  ring

private lemma signed_bounds {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    -(65 * (N : ℤ) ^ 2) < signed N t r X Y u ∧ signed N t r X Y u < 65 * (N : ℤ) ^ 2 := by
  have ho := offset_bounds hN ht hr h u
  have htmem := tag_mem N t r X Y u
  have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  unfold signed
  rw [hK]
  rcases htmem with htag | htag | htag | htag | htag | htag <;> rw [htag] <;> constructor <;> linarith

theorem encode_lt {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    encode N t r X Y u < N ^ 4 := by
  have hM : 256 * N ^ 2 ≤ M N := M_ge_256_sq hN
  have hs := signed_bounds hN ht hr h X Y u
  by_cases hq : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val
  · have heq := encode_eq_signed_of_not_q ht hr X Y u hq
    have hMZ : 256 * (N : ℤ) ^ 2 ≤ (N : ℤ) ^ 4 := by exact_mod_cast hM
    have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
    have hltZ : (encode N t r X Y u : ℤ) < (N : ℤ) ^ 4 := by linarith
    exact_mod_cast hltZ
  · have hq1 : ¬ u.val < 2 * P t r := by omega
    have hq2 : u.val < 2 * P t r + t := by omega
    have heq := encode_eq_M_add_signed_of_q hN ht hr h X Y u hq1 hq2
    have h1 : ¬ u.val < P t r := by omega
    have htag : tag N t r X Y u = -4 := by
      unfold tag; simp only [h1, hq1, hq2, ↓reduceDIte, ↓reduceIte]
    have hoff : offset N t r u ≤ 0 := by
      unfold offset
      simp only [h1, hq1, hq2, ↓reduceIte]
      have hP : 0 < P t r := P_pos ht hr
      have hmul : (0 : ℤ) ≤ (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) := by positivity
      omega
    have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
    have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
    have hneg : signed N t r X Y u < 0 := by
      unfold signed; rw [htag, hK]; linarith
    have hltZ : (encode N t r X Y u : ℤ) < (N : ℤ) ^ 4 := by
      change (encode N t r X Y u : ℤ) < (M N : ℤ)
      linarith
    exact_mod_cast hltZ

/-! ### Injectivity across all `N` rows (including padding) -/

private lemma div_mod_unique {m a b q₁ q₂ : ℕ}
    (ha : a < m) (hb : b < m) (heq : m * q₁ + a = m * q₂ + b) :
    q₁ = q₂ ∧ a = b := by
  have hm : 0 < m := by omega
  have h1 : (m * q₁ + a) / m = (m * q₂ + b) / m := congrArg (· / m) heq
  have h2 : (m * q₁ + a) % m = (m * q₂ + b) % m := congrArg (· % m) heq
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at h1
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  omega

private lemma signed_eq_imp_tag_offset {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) {u v : Fin N}
    (heq : signed N t r X Y u = signed N t r X Y v) :
    tag N t r X Y u = tag N t r X Y v ∧ offset N t r u = offset N t r v := by
  have hou := offset_bounds hN ht hr h u
  have hov := offset_bounds hN ht hr h v
  have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  have hdiff : (tag N t r X Y u - tag N t r X Y v) * (4 * (N : ℤ) ^ 2) +
      (offset N t r u - offset N t r v) = 0 := by
    unfold signed at heq
    rw [hK] at heq
    linarith
  have htag : tag N t r X Y u = tag N t r X Y v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : tag N t r X Y u - tag N t r X Y v ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ tag N t r X Y u - tag N t r X Y v := by omega
      nlinarith
  refine ⟨htag, ?_⟩
  rw [htag] at hdiff
  linarith

theorem encode_injective {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) :
    Function.Injective (encode N t r X Y) := by
  intro u v heq
  have hP : 0 < P t r := P_pos ht hr
  have hM : 256 * N ^ 2 ≤ M N := M_ge_256_sq hN
  have hMZ : 256 * (N : ℤ) ^ 2 ≤ (M N : ℤ) := by exact_mod_cast hM
  have hsu := signed_bounds hN ht hr h X Y u
  have hsv := signed_bounds hN ht hr h X Y v
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  have heqZ : (encode N t r X Y u : ℤ) = (encode N t r X Y v : ℤ) := congrArg Nat.cast heq
  have hs_eq : signed N t r X Y u = signed N t r X Y v := by
    by_cases hqu : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val <;>
    by_cases hqv : v.val < 2 * P t r ∨ 2 * P t r + t ≤ v.val
    · rw [encode_eq_signed_of_not_q ht hr X Y u hqu,
          encode_eq_signed_of_not_q ht hr X Y v hqv] at heqZ
      exact heqZ
    · have hqv1 : ¬ v.val < 2 * P t r := by omega
      have hqv2 : v.val < 2 * P t r + t := by omega
      rw [encode_eq_signed_of_not_q ht hr X Y u hqu,
          encode_eq_M_add_signed_of_q hN ht hr h X Y v hqv1 hqv2] at heqZ
      linarith
    · have hqu1 : ¬ u.val < 2 * P t r := by omega
      have hqu2 : u.val < 2 * P t r + t := by omega
      rw [encode_eq_M_add_signed_of_q hN ht hr h X Y u hqu1 hqu2,
          encode_eq_signed_of_not_q ht hr X Y v hqv] at heqZ
      linarith
    · have hqu1 : ¬ u.val < 2 * P t r := by omega
      have hqu2 : u.val < 2 * P t r + t := by omega
      have hqv1 : ¬ v.val < 2 * P t r := by omega
      have hqv2 : v.val < 2 * P t r + t := by omega
      rw [encode_eq_M_add_signed_of_q hN ht hr h X Y u hqu1 hqu2,
          encode_eq_M_add_signed_of_q hN ht hr h X Y v hqv1 hqv2] at heqZ
      linarith
  obtain ⟨htag, hoff⟩ := signed_eq_imp_tag_offset hN ht hr h X Y hs_eq
  ext
  unfold tag at htag
  unfold offset at hoff
  by_cases hu1 : u.val < P t r <;> by_cases hv1 : v.val < P t r
  · simp only [hu1, hv1, ↓reduceIte] at hoff
    omega
  · by_cases hv2 : v.val < 2 * P t r
    · simp only [hu1, hv1, hv2, ↓reduceDIte] at htag
      split_ifs at htag <;> omega
    · by_cases hv3 : v.val < 2 * P t r + t
      · simp only [hu1, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
  · by_cases hu2 : u.val < 2 * P t r
    · simp only [hu1, hu2, hv1, ↓reduceDIte] at htag
      split_ifs at htag <;> omega
    · by_cases hu3 : u.val < 2 * P t r + t
      · simp only [hu1, hu2, hu3, hv1, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hu2, hu3, hv1, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
  · by_cases hu2 : u.val < 2 * P t r <;> by_cases hv2 : v.val < 2 * P t r
    · simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hoff
      have hzu : u.val - P t r < P t r := by omega
      have hzv : v.val - P t r < P t r := by omega
      have hnat : P t r * ((u.val - P t r) / r) + (P t r - 1 - (u.val - P t r)) =
                  P t r * ((v.val - P t r) / r) + (P t r - 1 - (v.val - P t r)) := by
        omega
      have ⟨_, hrem⟩ := div_mod_unique (by omega : P t r - 1 - (u.val - P t r) < P t r)
        (by omega : P t r - 1 - (v.val - P t r) < P t r) hnat
      omega
    · by_cases hv3 : v.val < 2 * P t r + t
      · simp only [hu1, hu2, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hu2, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
    · by_cases hu3 : u.val < 2 * P t r + t
      · simp only [hu1, hu2, hu3, hv1, hv2, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag
      · simp only [hu1, hu2, hu3, hv1, hv2, ↓reduceDIte, ↓reduceIte] at htag
        split_ifs at htag <;> omega
    · by_cases hu3 : u.val < 2 * P t r + t <;> by_cases hv3 : v.val < 2 * P t r + t
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceIte] at hoff
        have hmul : (P t r : ℤ) * ((u.val - 2 * P t r : ℕ) : ℤ) =
            (P t r : ℤ) * ((v.val - 2 * P t r : ℕ) : ℤ) := by linarith
        have hPne : (P t r : ℤ) ≠ 0 := by omega
        have heq_sub : ((u.val - 2 * P t r : ℕ) : ℤ) = ((v.val - 2 * P t r : ℕ) : ℤ) :=
          mul_left_cancel₀ hPne hmul
        omega
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [hu1, hu2, hu3, hv1, hv2, hv3, ↓reduceIte] at hoff
        omega

theorem encode_zmod_injective {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) :
    Function.Injective (fun u : Fin N => (encode N t r X Y u : ZMod (N ^ 4))) := by
  intro u v heq
  apply encode_injective hN ht hr h X Y
  have hmod : encode N t r X Y u % N ^ 4 = encode N t r X Y v % N ^ 4 := by
    have := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast] using this
  rwa [Nat.mod_eq_of_lt (encode_lt hN ht hr h X Y u),
       Nat.mod_eq_of_lt (encode_lt hN ht hr h X Y v)] at hmod

/-! ### Exact triple-sum matching modulo `N^4` -/

private lemma M_dvd_encode_sub_signed {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u : Fin N) :
    (M N : ℤ) ∣ (encode N t r X Y u : ℤ) - signed N t r X Y u := by
  by_cases hq : u.val < 2 * P t r ∨ 2 * P t r + t ≤ u.val
  · rw [encode_eq_signed_of_not_q ht hr X Y u hq, sub_self]
    exact dvd_zero _
  · have hq1 : ¬ u.val < 2 * P t r := by omega
    have hq2 : u.val < 2 * P t r + t := by omega
    rw [encode_eq_M_add_signed_of_q hN ht hr h X Y u hq1 hq2, add_sub_cancel_right]

private lemma triple_mod_eq_zero_iff_signed_zero {N t r : ℕ} (hN : 16 ≤ N)
    (ht : 0 < t) (hr : 0 < r) (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (u v w : Fin N) :
    (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0 ↔
    signed N t r X Y u + signed N t r X Y v + signed N t r X Y w = 0 := by
  have hdvd_diff :
      (M N : ℤ) ∣ (((encode N t r X Y u + encode N t r X Y v + encode N t r X Y w : ℕ) : ℤ) -
        (signed N t r X Y u + signed N t r X Y v + signed N t r X Y w)) := by
    have hu := M_dvd_encode_sub_signed hN ht hr h X Y u
    have hv := M_dvd_encode_sub_signed hN ht hr h X Y v
    have hw := M_dvd_encode_sub_signed hN ht hr h X Y w
    have hsum := dvd_add (dvd_add hu hv) hw
    convert hsum using 1
    push_cast
    ring
  have hdvd_iff :
      (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0 ↔
      (M N : ℤ) ∣ (signed N t r X Y u + signed N t r X Y v + signed N t r X Y w) := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    change M N ∣ encode N t r X Y u + encode N t r X Y v + encode N t r X Y w ↔ _
    rw [← Int.natCast_dvd_natCast]
    constructor
    · intro h1
      have := dvd_sub h1 hdvd_diff
      simpa using this
    · intro h2
      have := dvd_add h2 hdvd_diff
      simpa using this
  rw [hdvd_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hsu := signed_bounds hN ht hr h X Y u
    have hsv := signed_bounds hN ht hr h X Y v
    have hsw := signed_bounds hN ht hr h X Y w
    have hM : 256 * (N : ℤ) ^ 2 ≤ (M N : ℤ) := by exact_mod_cast M_ge_256_sq hN
    have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
    have hc0 : c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : c ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ c := by omega
        nlinarith
    rw [hc, hc0, mul_zero]
  · intro h0
    rw [h0]
    exact dvd_zero _

private lemma signed_triple_zero_iff {N t r : ℕ} (hN : 16 ≤ N)
    (ht : 0 < t) (hr : 0 < r) (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (u v w : Fin N) :
    signed N t r X Y u + signed N t r X Y v + signed N t r X Y w = 0 ↔
    tag N t r X Y u + tag N t r X Y v + tag N t r X Y w = 0 ∧
      offset N t r u + offset N t r v + offset N t r w = 0 := by
  have hou := offset_bounds hN ht hr h u
  have hov := offset_bounds hN ht hr h v
  have how := offset_bounds hN ht hr h w
  have hK : (K N : ℤ) = 4 * (N : ℤ) ^ 2 := by unfold K; push_cast; ring
  have hsq : (0 : ℤ) < (N : ℤ) ^ 2 := by nlinarith
  unfold signed
  rw [hK]
  constructor
  · intro hsum
    have htag : tag N t r X Y u + tag N t r X Y v + tag N t r X Y w = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : tag N t r X Y u + tag N t r X Y v + tag N t r X Y w ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ tag N t r X Y u + tag N t r X Y v + tag N t r X Y w := by omega
        nlinarith
    refine ⟨htag, ?_⟩
    have : (tag N t r X Y u + tag N t r X Y v + tag N t r X Y w) * (4 * (N : ℤ) ^ 2) +
        (offset N t r u + offset N t r v + offset N t r w) = 0 := by linarith
    rw [htag] at this
    linarith
  · rintro ⟨htag, hoff⟩
    calc
      tag N t r X Y u * (4 * (N : ℤ) ^ 2) + offset N t r u +
          (tag N t r X Y v * (4 * (N : ℤ) ^ 2) + offset N t r v) +
          (tag N t r X Y w * (4 * (N : ℤ) ^ 2) + offset N t r w)
        = (tag N t r X Y u + tag N t r X Y v + tag N t r X Y w) * (4 * (N : ℤ) ^ 2) +
            (offset N t r u + offset N t r v + offset N t r w) := by ring
      _ = 0 := by rw [htag, hoff]; ring

private lemma tag_pair_sum_four {x y : ℤ}
    (hx : x = 1 ∨ x = 7 ∨ x = 3 ∨ x = 10 ∨ x = -4 ∨ x = 16)
    (hy : y = 1 ∨ y = 7 ∨ y = 3 ∨ y = 10 ∨ y = -4 ∨ y = 16)
    (hsum : x + y = 4) :
    (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma tag_sum_zero {a b c : ℤ}
    (ha : a = 1 ∨ a = 7 ∨ a = 3 ∨ a = 10 ∨ a = -4 ∨ a = 16)
    (hb : b = 1 ∨ b = 7 ∨ b = 3 ∨ b = 10 ∨ b = -4 ∨ b = 16)
    (hc : c = 1 ∨ c = 7 ∨ c = 3 ∨ c = 10 ∨ c = -4 ∨ c = 16)
    (hsum : a + b + c = 0) :
    (a = -4 ∧ ((b = 1 ∧ c = 3) ∨ (b = 3 ∧ c = 1))) ∨
    (b = -4 ∧ ((a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1))) ∨
    (c = -4 ∧ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))) := by
  by_cases ha4 : a = -4
  · exact Or.inl ⟨ha4, tag_pair_sum_four hb hc (by omega)⟩
  · by_cases hb4 : b = -4
    · exact Or.inr (Or.inl ⟨hb4, tag_pair_sum_four ha hc (by omega)⟩)
    · by_cases hc4 : c = -4
      · exact Or.inr (Or.inr ⟨hc4, tag_pair_sum_four ha hb (by omega)⟩)
      · have ha1 : 1 ≤ a := by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hb1 : 1 ≤ b := by rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hc1 : 1 ≤ c := by rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        omega

private lemma tag_eq_one_imp {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) {u : Fin N} (htag : tag N t r X Y u = 1) :
    ∃ z : Fin (P t r), u = aIdx h z ∧ X z = true := by
  unfold tag at htag
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte] at htag
    refine ⟨⟨u.val, h1⟩, ?_, ?_⟩
    · ext; rfl
    · cases hx : X ⟨u.val, h1⟩
      · simp [hx] at htag
      · rfl
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte] at htag
      split_ifs at htag <;> omega
    · by_cases h3 : u.val < 2 * P t r + t
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega

private lemma tag_eq_three_imp {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) {u : Fin N} (htag : tag N t r X Y u = 3) :
    ∃ z : Fin (P t r), u = bIdx h z ∧ Y z = true := by
  unfold tag at htag
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte] at htag
    split_ifs at htag <;> omega
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte] at htag
      refine ⟨⟨u.val - P t r, by omega⟩, ?_, ?_⟩
      · ext; simp [bIdx]; omega
      · cases hy : Y ⟨u.val - P t r, by omega⟩
        · simp [hy] at htag
        · rfl
    · by_cases h3 : u.val < 2 * P t r + t
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega

private lemma tag_eq_neg_four_imp {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) {u : Fin N} (htag : tag N t r X Y u = -4) :
    ∃ i : Fin t, u = qIdx h i := by
  unfold tag at htag
  by_cases h1 : u.val < P t r
  · simp only [h1, ↓reduceDIte] at htag
    split_ifs at htag
  · by_cases h2 : u.val < 2 * P t r
    · simp only [h1, h2, ↓reduceDIte] at htag
      split_ifs at htag
    · by_cases h3 : u.val < 2 * P t r + t
      · refine ⟨⟨u.val - 2 * P t r, by omega⟩, ?_⟩
        ext; simp [qIdx]; omega
      · simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte] at htag
        omega

private lemma offset_aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) :
    offset N t r (aIdx h z) = (z.val : ℤ) := by
  simp [offset, aIdx, z.isLt]

private lemma offset_bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (z : Fin (P t r)) :
    offset N t r (bIdx h z) =
      (P t r : ℤ) * ((z.val / r : ℕ) : ℤ) + (P t r : ℤ) - 1 - (z.val : ℤ) := by
  have h1 : ¬ P t r + z.val < P t r := by omega
  have h2 : P t r + z.val < 2 * P t r := by omega
  simp [offset, bIdx, h1, h2]

private lemma offset_qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N) (i : Fin t) :
    offset N t r (qIdx h i) = -((P t r : ℤ) * (i.val : ℤ) + (P t r : ℤ) - 1) := by
  have h1 : ¬ 2 * P t r + i.val < P t r := by omega
  have h2 : ¬ 2 * P t r + i.val < 2 * P t r := by omega
  have h3 : 2 * P t r + i.val < 2 * P t r + t := by omega
  simp [offset, qIdx, h1, h2, h3]

private lemma tag_aIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    tag N t r X Y (aIdx h z) = if X z then 1 else 7 := by
  simp [tag, aIdx, z.isLt]

private lemma tag_bIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (z : Fin (P t r)) :
    tag N t r X Y (bIdx h z) = if Y z then 3 else 10 := by
  have h1 : ¬ P t r + z.val < P t r := by omega
  have h2 : P t r + z.val < 2 * P t r := by omega
  simp [tag, bIdx, h1, h2]

private lemma tag_qIdx {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (X Y : Fin (P t r) → Bool) (i : Fin t) :
    tag N t r X Y (qIdx h i) = -4 := by
  have h1 : ¬ 2 * P t r + i.val < P t r := by omega
  have h2 : ¬ 2 * P t r + i.val < 2 * P t r := by omega
  have h3 : 2 * P t r + i.val < 2 * P t r + t := by omega
  simp [tag, qIdx, h1, h2, h3]

private lemma offset_match_abq {N t r : ℕ} (h : 2 * P t r + t ≤ N)
    (i : Fin t) (z z' : Fin (P t r))
    (hoff : offset N t r (qIdx h i) + offset N t r (aIdx h z) + offset N t r (bIdx h z') = 0) :
    z = z' ∧ z.val / r = i.val := by
  rw [offset_qIdx, offset_aIdx, offset_bIdx] at hoff
  have hnat : P t r * (z'.val / r) + z.val = P t r * i.val + z'.val := by omega
  have ⟨hq, hr⟩ := div_mod_unique z.isLt z'.isLt hnat
  have hzz : z = z' := Fin.ext hr
  exact ⟨hzz, hzz ▸ hq⟩

theorem qIdx_match_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) (j k : Fin N) :
    (encode N t r X Y (qIdx h i) + encode N t r X Y j + encode N t r X Y k) % N ^ 4 = 0 ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true ∧
      ((j = aIdx h z ∧ k = bIdx h z) ∨ (j = bIdx h z ∧ k = aIdx h z)) := by
  rw [triple_mod_eq_zero_iff_signed_zero hN ht hr h, signed_triple_zero_iff hN ht hr h]
  constructor
  · rintro ⟨htag, hoff⟩
    rw [tag_qIdx] at htag
    have hcases : (tag N t r X Y j = 1 ∧ tag N t r X Y k = 3) ∨
        (tag N t r X Y j = 3 ∧ tag N t r X Y k = 1) :=
      tag_pair_sum_four (tag_mem N t r X Y j) (tag_mem N t r X Y k) (by omega)
    rcases hcases with ⟨hj1, hk3⟩ | ⟨hj3, hk1⟩
    · obtain ⟨z, rfl, hX⟩ := tag_eq_one_imp h X Y hj1
      obtain ⟨z', rfl, hY⟩ := tag_eq_three_imp h X Y hk3
      obtain ⟨rfl, hdiv⟩ := offset_match_abq h i z z' hoff
      exact ⟨z, hdiv, hX, hY, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨z', rfl, hY⟩ := tag_eq_three_imp h X Y hj3
      obtain ⟨z, rfl, hX⟩ := tag_eq_one_imp h X Y hk1
      have hoff' : offset N t r (qIdx h i) + offset N t r (aIdx h z) + offset N t r (bIdx h z') = 0 := by
        linarith
      obtain ⟨rfl, hdiv⟩ := offset_match_abq h i z z' hoff'
      exact ⟨z, hdiv, hX, hY, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨z, hdiv, hX, hY, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · refine ⟨?_, ?_⟩
      · rw [tag_qIdx, tag_aIdx, tag_bIdx, hX, hY]; simp
      · rw [offset_qIdx, offset_aIdx, offset_bIdx, hdiv]; ring
    · refine ⟨?_, ?_⟩
      · rw [tag_qIdx, tag_aIdx, tag_bIdx, hX, hY]; simp
      · rw [offset_qIdx, offset_aIdx, offset_bIdx, hdiv]; ring

theorem qIdx_has_match_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) :
    (∃ j k : Fin N,
      (encode N t r X Y (qIdx h i) + encode N t r X Y j + encode N t r X Y k) % N ^ 4 = 0) ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true := by
  constructor
  · rintro ⟨j, k, hm⟩
    obtain ⟨z, hdiv, hX, hY, _⟩ := (qIdx_match_iff hN ht hr h X Y i j k).mp hm
    exact ⟨z, hdiv, hX, hY⟩
  · rintro ⟨z, hdiv, hX, hY⟩
    refine ⟨aIdx h z, bIdx h z, ?_⟩
    exact (qIdx_match_iff hN ht hr h X Y i (aIdx h z) (bIdx h z)).mpr
      ⟨z, hdiv, hX, hY, Or.inl ⟨rfl, rfl⟩⟩

theorem zmod_triple_eq_zero_iff (M a b c : ℕ) :
    ((a : ZMod M) + (b : ZMod M) + (c : ZMod M) = 0) ↔ (a + b + c) % M = 0 := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem qIdx_match_zmod_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) (j k : Fin N) :
    ((encode N t r X Y (qIdx h i) : ZMod (N ^ 4)) +
      (encode N t r X Y j : ZMod (N ^ 4)) +
      (encode N t r X Y k : ZMod (N ^ 4)) = 0) ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true ∧
      ((j = aIdx h z ∧ k = bIdx h z) ∨ (j = bIdx h z ∧ k = aIdx h z)) := by
  rw [zmod_triple_eq_zero_iff]
  exact qIdx_match_iff hN ht hr h X Y i j k

theorem qIdx_has_match_zmod_iff {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (i : Fin t) :
    (∃ j k : Fin N,
      (encode N t r X Y (qIdx h i) : ZMod (N ^ 4)) +
      (encode N t r X Y j : ZMod (N ^ 4)) +
      (encode N t r X Y k : ZMod (N ^ 4)) = 0) ↔
    ∃ z : Fin (P t r), z.val / r = i.val ∧ X z = true ∧ Y z = true := by
  simp_rw [zmod_triple_eq_zero_iff]
  exact qIdx_has_match_iff hN ht hr h X Y i

theorem triple_zero_characterization {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) (u v w : Fin N) :
    (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0 ↔
    ∃ z : Fin (P t r), X z = true ∧ Y z = true ∧
      let q := qIdx h ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩
      ((u = q ∧ ((v = aIdx h z ∧ w = bIdx h z) ∨ (v = bIdx h z ∧ w = aIdx h z))) ∨
       (v = q ∧ ((u = aIdx h z ∧ w = bIdx h z) ∨ (u = bIdx h z ∧ w = aIdx h z))) ∨
       (w = q ∧ ((u = aIdx h z ∧ v = bIdx h z) ∨ (u = bIdx h z ∧ v = aIdx h z)))) := by
  constructor
  · intro hm
    have hs := (triple_mod_eq_zero_iff_signed_zero hN ht hr h X Y u v w).mp hm
    obtain ⟨htag, _⟩ := (signed_triple_zero_iff hN ht hr h X Y u v w).mp hs
    have hcases := tag_sum_zero (tag_mem N t r X Y u) (tag_mem N t r X Y v)
      (tag_mem N t r X Y w) htag
    rcases hcases with ⟨hu, _⟩ | ⟨hv, _⟩ | ⟨hw, _⟩
    · obtain ⟨i, rfl⟩ := tag_eq_neg_four_imp h X Y hu
      obtain ⟨z, hdiv, hX, hY, hpair⟩ := (qIdx_match_iff hN ht hr h X Y i v w).mp hm
      have hi : i = ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := Fin.ext hdiv.symm
      exact ⟨z, hX, hY, Or.inl ⟨by rw [hi], hpair⟩⟩
    · obtain ⟨i, rfl⟩ := tag_eq_neg_four_imp h X Y hv
      have hm' : (encode N t r X Y (qIdx h i) + encode N t r X Y u + encode N t r X Y w) % N ^ 4 = 0 := by
        simpa [add_comm, add_left_comm, add_assoc] using hm
      obtain ⟨z, hdiv, hX, hY, hpair⟩ := (qIdx_match_iff hN ht hr h X Y i u w).mp hm'
      have hi : i = ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := Fin.ext hdiv.symm
      exact ⟨z, hX, hY, Or.inr (Or.inl ⟨by rw [hi], hpair⟩)⟩
    · obtain ⟨i, rfl⟩ := tag_eq_neg_four_imp h X Y hw
      have hm' : (encode N t r X Y (qIdx h i) + encode N t r X Y u + encode N t r X Y v) % N ^ 4 = 0 := by
        simpa [add_comm, add_left_comm, add_assoc] using hm
      obtain ⟨z, hdiv, hX, hY, hpair⟩ := (qIdx_match_iff hN ht hr h X Y i u v).mp hm'
      have hi : i = ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := Fin.ext hdiv.symm
      exact ⟨z, hX, hY, Or.inr (Or.inr ⟨by rw [hi], hpair⟩)⟩
  · rintro ⟨z, hX, hY, hperm⟩
    set i : Fin t := ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩
    rcases hperm with ⟨rfl, hpair⟩ | ⟨rfl, hpair⟩ | ⟨rfl, hpair⟩
    · exact (qIdx_match_iff hN ht hr h X Y i v w).mpr ⟨z, rfl, hX, hY, hpair⟩
    · have hm := (qIdx_match_iff hN ht hr h X Y i u w).mpr ⟨z, rfl, hX, hY, hpair⟩
      simpa [add_comm, add_left_comm, add_assoc] using hm
    · have hm := (qIdx_match_iff hN ht hr h X Y i u v).mpr ⟨z, rfl, hX, hY, hpair⟩
      simpa [add_comm, add_left_comm, add_assoc] using hm

theorem triple_zero_distinct {N t r : ℕ} (hN : 16 ≤ N) (ht : 0 < t) (hr : 0 < r)
    (h : 2 * P t r + t ≤ N) (X Y : Fin (P t r) → Bool) {u v w : Fin N}
    (hm : (encode N t r X Y u + encode N t r X Y v + encode N t r X Y w) % N ^ 4 = 0) :
    u ≠ v ∧ v ≠ w ∧ u ≠ w := by
  obtain ⟨z, _, _, hperm⟩ := (triple_zero_characterization hN ht hr h X Y u v w).mp hm
  have hab : aIdx h z ≠ bIdx h z := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [aIdx, bIdx] at hv
    linarith [P_pos ht hr]
  have haq : aIdx h z ≠ qIdx h ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [aIdx, qIdx] at hv
    linarith [z.isLt, Nat.zero_le (z.val / r)]
  have hbq : bIdx h z ≠ qIdx h ⟨z.val / r, (Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [bIdx, qIdx] at hv
    linarith [z.isLt, Nat.zero_le (z.val / r)]
  rcases hperm with ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
    ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact ⟨haq.symm, hab, hbq.symm⟩
  · exact ⟨hbq.symm, hab.symm, haq.symm⟩
  · exact ⟨haq, hbq.symm, hab⟩
  · exact ⟨hbq, haq.symm, hab.symm⟩
  · exact ⟨hab, hbq, haq⟩
  · exact ⟨hab.symm, haq, hbq⟩

end DirectTags
