import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Ring

/-!
The only external matrix input in the finite reduction is DL m r s below.
It is the row part of the regular nonrigidity conclusion for binary circulants.
-/
noncomputable section
namespace Shift
open Finset
variable {I K : Type} [Fintype I] [Field K]

/-- A fixed row neighborhood and a global linear message of r field elements. -/
structure Split (A : I → I → K) (r s : ℕ) where
  nbr : I → Finset I
  size : ∀ i, #(nbr i) ≤ s
  U : I → Fin r → K
  V : I → Fin r → K
  eq : ∀ i j, j ∉ nbr i → A i j = ∑ k, U i k * V j k

def applyMat (A : I → I → K) (x : I → K) (i : I) := ∑ j, A i j * x j

variable {A : I → I → K} {r s : ℕ}
def Split.msg (D : Split A r s) (x : I → K) (k : Fin r) := ∑ j, D.V j k * x j

theorem Split.recover (D : Split A r s) (x : I → K) (i : I) :
    applyMat A x i = (∑ k, D.U i k * D.msg x k) +
        ∑ j ∈ D.nbr i, (A i j - ∑ k, D.U i k * D.V j k) * x j := by
  classical
  rw [sum_subset (subset_univ (D.nbr i)) (fun j _ hj => by rw [D.eq i j hj, sub_self, zero_mul])]
  simp only [msg, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [← mul_assoc, ← sum_mul]
  ring

theorem Split.fixed (D : Split A r s) {x y : I → K} (i : I) (hm : D.msg x = D.msg y)
    (hx : ∀ j ∈ D.nbr i, x j = y j) : applyMat A x i = applyMat A y i := by
  rw [D.recover, D.recover, hm]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [hx j hj])

theorem rank_factors (A : Matrix I I K) (hr : A.rank ≤ r) :
    ∃ U V : I → Fin r → K, ∀ i j, A i j = ∑ k, U i k * V j k := by
  classical
  let W := Submodule.span K (Set.range A.col)
  let c : I → W := fun j => ⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩
  let B := Module.finBasis K W
  have hw : Module.finrank K W ≤ r := (A.rank_eq_finrank_span_cols ▸ hr)
  let U : I → Fin r → K := fun i k => if h : k.val < Module.finrank K W then
    (B ⟨k.val, h⟩).val i else 0
  let V : I → Fin r → K := fun j k => if h : k.val < Module.finrank K W then
    (B.repr (c j)) ⟨k.val,h⟩ else 0
  refine ⟨U,V,fun i j => ?_⟩
  let e := Fin.castLEEmb hw
  have he : A i j = ∑ k, (B ⟨k.val, k.isLt⟩).val i * B.repr (c j) (k : Fin (Module.finrank K W)) := by
    have h := congrArg (fun v : W => v.val i) (B.sum_repr (c j))
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm
  refine he.trans (Fintype.sum_of_injective e e.injective _ _ ?_ ?_)
  · intro k hk
    have h : ¬ k.val < Module.finrank K W := fun h => hk ⟨⟨k.val,h⟩,rfl⟩
    simp [U,h]
  · intro k
    have h : (e k).val < Module.finrank K W := k.isLt
    simp only [U,V,dif_pos h]
    rfl

/-- Only this numerical premise will be imported from Dvir–Liu.
The quantifiers allow a different sparse mask for each binary circulant. -/
def DL (m r s : ℕ) [NeZero m] : Prop :=
  ∀ f : ZMod m → ZMod 2, ∃ (L : Matrix (ZMod m) (ZMod m) (ZMod 2))
    (J : ZMod m → Finset (ZMod m)), L.rank ≤ r ∧
    (∀ i, #(J i) ≤ s) ∧ (∀ i j, j ∉ J i → f (i-j) = L i j)

variable {m b : ℕ} [NeZero m]

theorem DL.split_binary (h : DL m r s) (f : ZMod m → ZMod 2) :
    Nonempty (Split (fun i j => f (i-j)) r s) := by
  obtain ⟨L,J,hr,hs,he⟩ := h f
  obtain ⟨U,V,hf⟩ := rank_factors L hr
  exact ⟨⟨J,hs,U,V,fun i j hij => (he i j hij).trans (hf i j)⟩⟩

/-- Pass to a growing extension only after invoking the fixed-field theorem. -/
theorem DL.split_extension [Algebra (ZMod 2) K] (h : DL m r s)
    (B : Module.Basis (Fin b) (ZMod 2) K) (f : ZMod m → K) :
    Nonempty (Split (fun i j => f (i-j)) (b*r) (b*s)) := by
  classical
  let c := fun t : Fin b => fun i => B.repr (f i) t
  let D := fun t => Classical.choice (h.split_binary (c t))
  let J := fun i => univ.biUnion (fun t => (D t).nbr i)
  let e : (Fin b × Fin r) ≃ Fin (b*r) := finProdFinEquiv
  let U : ZMod m → Fin b × Fin r → K := fun i z =>
    algebraMap (ZMod 2) K ((D z.1).U i z.2) * B z.1
  let V : ZMod m → Fin b × Fin r → K := fun j z =>
    algebraMap (ZMod 2) K ((D z.1).V j z.2)
  refine ⟨⟨J, ?_, fun i => U i ∘ e.symm, fun j => V j ∘ e.symm, ?_⟩⟩
  · intro i
    simpa using card_biUnion_le_card_mul univ (fun t => (D t).nbr i) s (fun t _ => (D t).size i)
  · intro i j hij
    have hn (t : Fin b) : j ∉ (D t).nbr i := fun hj => hij (mem_biUnion.mpr ⟨t,mem_univ _,hj⟩)
    simp only [Function.comp_apply]
    rw [← Equiv.sum_comp e (fun a => U i (e.symm a) * V j (e.symm a))]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    exact (B.sum_repr (f (i-j))).symm.trans (sum_congr rfl fun t _ => by
      change c t (i-j) • B t = _
      rw [(D t).eq i j (hn t), Algebra.smul_def, map_sum, sum_mul]
      apply sum_congr rfl
      intro l _
      simp only [U,V,map_mul]
      ring)

def fourier (ψ : AddChar (ZMod m) K) (i j : ZMod m) : K := ψ (i*j)

/-- Chirp conjugation of a circulant, with 2 inverted in the index ring. -/
theorem DL.split_fourier [Algebra (ZMod 2) K] (h : DL m r s)
    (B : Module.Basis (Fin b) (ZMod 2) K) (ψ : AddChar (ZMod m) K)
    (u : ZMod m) (hu : 2 * u = 1) :
    Nonempty (Split (fourier ψ) (b*r) (b*s)) := by
  obtain ⟨D⟩ := h.split_extension B (fun t => ψ (-u*t^2))
  refine ⟨⟨D.nbr,D.size,fun i l => ψ (u*i^2) * D.U i l,fun j l => ψ (u*j^2) * D.V j l,?_⟩⟩
  intro i j hij
  have he : i*j = u*i^2 + u*j^2 + -u*(i-j)^2 := by
    calc
      i*j = (2*u) * i*j := by rw [hu,one_mul]
      _ = _ := by ring
  unfold fourier
  rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, D.eq i j hij, mul_sum]
  exact sum_congr rfl fun l _ => by ring
end Shift
