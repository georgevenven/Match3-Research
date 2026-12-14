import OneSide

/-!
Retain all output addresses when extracting the interaction tensor. The two
extra index values are never used as columns of the extracted tensor.
-/
noncomputable section
namespace MultiTarget.Signed
open BatchTags Anchors
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation
open OAI.LinearAlgebra.MatrixExponent.Rectangle
variable {n L d : ℕ} {strict : Bool}
variable {P Q : Response (n+2) L} {θ : Edge (n+2) → ℝ} {K : Coef (n+2) L}

def extract (K : Coef (n+2) L) : Signals n :=
  fun x y z => change K (on L x) (off n L) (lift y) (lift z)

theorem Solves.clear (h : Solves P d strict θ) (hm : Acts P K) (hq : Acts Q K)
    {steps : ℝ} (grid : Grid Q steps) (hn : 1 ≤ n) (hL : n+2 ≤ L)
    (budget : 4*steps ≤ ((L:ℝ)+1)*L) : Quiet (extract K) := by
  intro x y z hz
  exact h.equal hm hq grid (by omega) budget
    (show opposite (on L x) (off n L) (p z) (q z) (lift z) from anchor hL x z)
    (mt (hit hL x y z).mp hz) (miss hL y z)

theorem Solves.remain (h : Solves P d strict θ) (hm : Acts P K)
    (hn : 1 ≤ n) (hL : n+2 ≤ L) (hc : Quiet (extract K)) : Almost (extract K) := by
  intro i j k l hk hl
  by_contra he
  let z : Edge n := (j,i)
  let a := (i,k)
  let b := (i,l)
  let y := (k,j)
  let u := (l,j)
  have good₁ : good a y z := ⟨rfl,rfl,rfl⟩
  have good₂ : good b u z := ⟨rfl,rfl,rfl⟩
  have bad₁ : ¬good a u z := fun h => he h.1
  have bad₂ : ¬good b y z := fun h => he h.1.symm
  have ho : opposite (on L a) (on L b) (lift y) (lift u) (lift z) :=
    ⟨(hit hL a y z).mpr good₁,(hit hL b u z).mpr good₂,
     mt (hit hL a u z).mp bad₁,mt (hit hL b y z).mp bad₂⟩
  have hg := h.swing_pos hm (by omega) ho
  have h₁ := hc a u z bad₁
  have h₂ := hc b y z bad₂
  change extract K a y z = 0 at hk
  change extract K b u z = 0 at hl
  unfold extract change at h₁ h₂ hk hl
  unfold swing change at hg
  linarith only [hg,h₁,h₂,hk,hl]

structure Directed (n L : ℕ) (W : Type) where
  left : W → ListOf n L → ℝ
  right : W → Edge n → ℝ
  address : W → Edge n → ℝ

namespace Directed
variable {W : Type} [Fintype W]

def kernel (S : Directed n L W) : Coef n L :=
  fun X y z => ∑ w, S.left w X * S.right w y * S.address w z

def value (S : Directed n L W) : Response n L :=
  fun X Y z => ∑ w, S.left w X * readSum (S.right w) Y * S.address w z

theorem evaluate (S : Directed n L W) (X Y : ListOf n L) (z : Edge n) :
    S.value X Y z = addRight S.kernel X Y z := by
  simp only [value,addRight,kernel,readSum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases Y i <;> simp

def plus (S : Directed n L W) (f g : ListOf n L → Edge n → ℝ) : Response n L :=
  fun X Y z => S.value X Y z + f X z + g Y z

theorem with_sides (S : Directed n L W) (f g : ListOf n L → Edge n → ℝ) :
    Acts (S.plus f g) S.kernel := by
  intro X X' Y Y' z
  simp only [cycle,plus,evaluate]
  ring

variable (S : Directed (n+2) L W)

theorem rank : tensorRank (extract S.kernel) ≤ Fintype.card W := by
  let A (w : W) (x : Edge n) := S.left w (on L x) - S.left w (off n L)
  let B (w : W) (y : Edge n) := S.right w (lift y)
  let C (w : W) (z : Edge n) := S.address w (lift z)
  have e : extract S.kernel = fun x y z => ∑ w, Tensor.rankOne (A w) (B w) (C w) x y z := by
    funext x y z
    simp only [extract,change,kernel,Tensor.rankOne,A,B,C,sub_mul,Finset.sum_sub_distrib]
  rw [e]
  exact tensorRank_le_of_rankAtMost (Tensor.rankAtMost_sum_rankOne A B C)

theorem cert {f g : ListOf (n+2) L → Edge (n+2) → ℝ}
    (h : Solves (S.plus f g) d strict θ) {steps : ℝ} (grid : Grid S.value steps)
    (hn : 1 ≤ n) (hL : n+2 ≤ L) (budget : 4*steps ≤ ((L:ℝ)+1)*L) :
    Quiet (extract S.kernel) ∧ n^2*(n-1) ≤ supportSize (gains (extract S.kernel)) := by
  have ha : Acts S.value S.kernel := by
    intro x x' y y' z
    simp only [cycle,evaluate]
  have he := h.clear (S.with_sides f g) ha grid hn hL budget
  exact ⟨he,(h.remain (S.with_sides f g) hn hL he).density⟩
end Directed
end MultiTarget.Signed
#print axioms MultiTarget.Signed.Directed.rank
#print axioms MultiTarget.Signed.Directed.cert
