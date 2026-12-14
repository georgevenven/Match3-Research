import SumsetBudget

/-! The seed distribution is uniform on tuples of public prime choices.
All answers are certified even when the support budget is exceeded. -/
noncomputable section
namespace SumsetTheorem
open SumsetPool SumsetTrial SumsetWires SelectedSums Balanced FourierLayer CountOracle Finset
variable {N M d A B L n : ℕ} [NeZero N]

theorem certified (mode : Mode) (hn : 2 ≤ N) (e : Bool)
    (hl : 2 ≤ L) (hN : N+1 ≤ 2^L) (hm : 3*M < 2^L) (hB : B ≤ 2^L)
    (hd : 0 < d) (hb : 0 < B) (ha : 0 < A) (hA : A ≤ 2^L) (hc : d*A ≤ N*B)
    (npos : 0 < n) (x : Fin N → ℕ) (hx : ∀ i, x i < M) :
    let F := failed (policy e) M d A L x n
    let Y := network mode (halves hn) e B M d (A:=A) (n:=n) (L:=L)
    (max (51*L+51) (SumsetBudget.count n L * DigitBudget.width (colors B L)
      (DigitTheorem.bits N (colors B L) (colors B L))) ≤ SumsetBudget.width B L n ∧
     max (L+1) (SumsetBudget.count n L * DigitBudget.heads
      (DigitTheorem.bits N (colors B L) (colors B L))) ≤ SumsetBudget.heads L n) ∧
    SumsetBudget.cost B L n ≤ SumsetBudget.C * B * n^2 * L^11 ∧
    2 ≤ DigitTheorem.bits N (colors B L) (colors B L) ∧
    DigitTheorem.bits N (colors B L) (colors B L) ≤ 84*L ∧
    0 < #(primary A L) ∧
    (sparse x d M A →
      (#F : ℝ) / (#(primary A L) : ℝ)^n ≤ (3*N : ℝ)/2^n) ∧
    ∀ U : Fin n → Seed A L,
      (∀ i, Y U id x i = some (spec (policy e) M x i) ∨ Y U id x i = none) ∧
      (Function.Injective x → ranked mode (halves hn) e B M d U x = Y U id x) ∧
      (U ∉ F ↔ ∀ i, Y U id x i = some (spec (policy e) M x i)) := by
  have hs := SumsetBudget.bits hl hN hB
  have h := pool_lower (N:=1) (by decide) ha hl Nat.one_le_two_pow hA
  exact ⟨SumsetBudget.dimensions hl hN hB npos,SumsetBudget.bound hl hb n,hs.1,hs.2,lt_of_lt_of_le (by positivity) h,
    fun hxs => (probability hl hm ha hA (policy e) x hx hxs n).2,
    fun U => SumsetWires.sound mode hn e hl hN hm hd hb hc U x hx⟩

theorem cube (mode : Mode) (hn : 2 ≤ N) (e : Bool) (hl : 2 ≤ L)
    (hN : N+1 ≤ 2^L) (hm : 3*M < 2^L) (hb : 0 < B) (hc : B^3 ≤ N)
    (hA : N*B ≤ 2^L) (c : ℕ) (hcpos : 0 < c) (x : Fin N → ℕ) (hx : ∀ i, x i < M)
    (hs : #(sums x) ≤ N*B) :
    let F := failed (policy e) M 1 (N*B) L x (c*L)
    0 < c*L ∧
    SumsetBudget.cost B L (c*L)^3 ≤ (SumsetBudget.C*c^2)^3 * N * L^39 ∧
    0 < #(primary (N*B) L) ∧
    (#F : ℝ) / (#(primary (N*B) L) : ℝ)^(c*L) ≤ (3*N : ℝ)/2^(c*L) ∧
    ∀ U : Fin (c*L) → Seed (N*B) L,
      let y := network mode (halves hn) e B M 1 U id x
      (∀ i, y i = some (spec (policy e) M x i) ∨ y i = none) ∧
      (Function.Injective x → ranked mode (halves hn) e B M 1 U x = y) ∧
      (U ∉ F ↔ ∀ i, y i = some (spec (policy e) M x i)) := by
  have h := probability hl hm (by positivity) hA (policy e) x hx
    (small_sumset x 1 M hs) (c*L)
  exact ⟨by positivity,SumsetBudget.cube hl hb hc c,h.1,h.2,fun U =>
    SumsetWires.sound mode hn e hl hN hm (by decide : 0 < 1) hb (by simp) U x hx⟩

end SumsetTheorem
