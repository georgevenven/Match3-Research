import HistogramGrid
import StrictLine

/-! The two fixed-grid lower bounds specialize to a common matrix
interface at the query row, for both kinds of output. -/
noncomputable section
namespace GridMatrix
open PosFree SparseLayer Finset CountOracle GridVisible
variable {N M D L p : ℕ} [NeZero N] [NeZero M] {F H : Type} [Fintype F] [Fintype H]

def layer (N : ℕ) (z : ZMod M) (R : ℝ) (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ) :
    GridVisible.Layer N (Fintype.card H) (Fintype.card F) (ZMod M) where
  R := R
  t h _ u := score a ((Fintype.equivFin H).symm h) (e z.val) (e u.val)
  v h c _ u := project (e u.val)
    (a.V ((Fintype.equivFin H).symm h) ((Fintype.equivFin F).symm c))
  out y := read (a.act fun c => ∑ h : H, y (Fintype.equivFin H h) (Fintype.equivFin F c))

omit [NeZero M] in
theorem output_eq (R : ℝ) (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ)
    (x : Fin N → ZMod M) (z : ZMod M) (hx : x 0 = z) :
    let T := layer N z R e a read
    T.out (result T x) =
      output (fixed R) ⟨e,[a],read⟩ (ZMod.val ∘ x) 0 := by
  subst z
  simp only [layer,result,Equiv.symm_apply_apply]
  rfl

def safe (N M D p : ℕ) [NeZero N] (R : ℝ) (e : ℕ → Row F) (a : Block F H)
    (read : Row F → ℕ) :=
  ∀ x : Fin N → ZMod M, #(univ.image x) = D → fits p (layer N (x 0) R e a read) x

omit [NeZero M] in
theorem natural (hl : 2 ≤ L) (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ)
    (ht : ∀ z u : ZMod M, ∀ h, score a h (e z.val) (e u.val) ≤ 0)
    (hv : ∀ u : ZMod M, ∀ h c, |project (e u.val) (a.V h c)| ≤ 4*(PortWord.base L)^2) :
    safe N M D (384*L) (PortWord.base L) e a read := by
  intro x _
  let A := layer N (x 0) (PortWord.base L) e a read
  exact ⟨fun h j => HeadWords.mass hl rfl (ht _ _ _),
    fun h c j => HeadWords.term hl rfl (fun k => A.t h k (x k)) (fun k => A.v h c k (x k))
      (fun k => hv (x k) _ _) j⟩

omit [NeZero N] in
theorem support (x : Fin N → ZMod M) :
    #(Multiplicity.support (ZMod.val ∘ x)) = #(univ.image x) := by
  rw [Multiplicity.support,← image_image,card_image_of_injective _ (ZMod.val_injective M)]

theorem hit (d : Bool) (x : Fin N → ZMod M) :
    SparseCheck.matchAt d M (ZMod.val ∘ x) 0 ↔ DecisionLine.check d x := by
  simp only [SparseCheck.matchAt,DecisionLine.check,Function.comp_apply,
    ← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_zmod_val]

def correct (N M D : ℕ) (R : ℝ) (d : Bool) (T : Model F H) :=
  ∀ x : Fin N → ℕ, (∀ j, x j < M) → #(Multiplicity.support x) = D →
    ∀ i, (0 < output (fixed R) T x i ↔ SparseCheck.matchAt d M x i)

def allowance (d : Bool) := if d then 4 else 0

theorem decision (hn : D ≤ N) (d : Bool) (hm : 2*D ≤ M + allowance d)
    (R : ℝ) (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ)
    (hb : safe N M D p R e a read) (hs : correct N M D R d ⟨e,[a],read⟩) :
    D ≤ 4 * Fintype.card H * (Fintype.card F + 1) * (p + Nat.clog 2 N + 2) + 7 := by
  have hr (z) (x : Fin N → ZMod M) (hx : DecisionLower.promised D z x) :
      fits p (layer N z R e a read) x := hx.1 ▸ hb x hx.2
  have hy (z) (x : Fin N → ZMod M) (hx : DecisionLower.promised D z x) :
      0 < (layer N z R e a read).out (result (layer N z R e a read) x) ↔ DecisionLine.check d x := by
    rw [output_eq _ _ _ _ _ _ hx.1,hs (ZMod.val ∘ x) (fun _ => ZMod.val_lt _) ((support x).trans hx.2),hit]
  cases d
  · have h := HalfLine.lower hn (show 2*D ≤ M from hm) false _ (hr 1) (hy 1)
    omega
  · exact StrictLine.lower hn hm _ (hr (-2)) (hy (-2))

theorem count (hd : 1 ≤ D) (hn : D ≤ N) (hm : D ≤ M) (d : Bool)
    (R : ℝ) (e : ℕ → Row F) (a : Block F H) (read : Row F → ℕ)
    (hb : safe N M D p R e a read)
    (hs : ∀ x : Fin N → ℕ, (∀ j, x j < M) → #(Multiplicity.support x) = D →
      output (fixed R) ⟨e,[a],read⟩ x = spec (policy d) M x) :
    HistogramGap.size N M D ≤
      12 * Fintype.card H * (Fintype.card F + 1) * (p + Nat.clog 2 N + 2) + 6 := by
  apply HistogramGrid.lower hd hn hm d (layer N 0 R e a read)
  · intro x hx
    have hh := hb x ((support x).symm.trans hx.2)
    rwa [hx.1] at hh
  · intro x hx
    rw [output_eq _ _ _ _ _ _ hx.1,hs (ZMod.val ∘ x) (fun _ => ZMod.val_lt _) hx.2]

omit [NeZero N] in
theorem forced (d : Bool) (x : Fin N → ZMod M) (i : Fin N)
    (hd : M + allowance d < 2 * #(univ.image x)) : DecisionDense.hit d x i := by
  cases d
  · exact DecisionDense.reuse x i hd
  · exact DecisionDense.strict x i hd

end GridMatrix
