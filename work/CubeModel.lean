import CubeChain
import PortTrace

/-! Main five-layer theorem, including the common scalar alphabet,
matrix dimensions, exact counts and the cube-root schedule. -/
noncomputable section
namespace CubeModel
open PortCompiler PortMatrix FourierLayer CountStage Finset CountOracle CubeChain
variable {N M L B : ℕ}

theorem exists_root (M : ℕ) : ∃ b : ℕ, M ≤ b^3 := by
  by_cases h : M = 0
  · exact ⟨0,by simp [h]⟩
  exact ⟨M,le_self_pow₀ (by omega) (by decide)⟩

def root (M : ℕ) := Nat.find (exists_root M)

theorem root_bounds (M : ℕ) :
    root M ≤ M ∧ M ≤ (root M)^3 ∧ (root M)^3 ≤ 8*M := by
  have h := Nat.find_spec (exists_root M)
  have hM : M ≤ M^3 := by
    rcases Nat.eq_zero_or_pos M with e|e
    · simp [e]
    · exact le_self_pow₀ e (by decide)
  refine ⟨Nat.find_min' (exists_root M) hM,h,?_⟩
  by_cases e : root M ≤ 1
  · have he : root M ≤ M := Nat.find_min' (exists_root M) hM
    interval_cases hr : root M <;> norm_num; omega
  have lt : root M - 1 < root M := by omega
  have hf : (root M-1)^3 < M := lt_of_not_ge (Nat.find_min (exists_root M) lt)
  calc
    _ ≤ (2*(root M-1))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*(root M-1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hf.le

def bound (L B : ℕ) := 10000000000 * (B+L) * L^3
def precision (L : ℕ) := 768*L

theorem budget (hl : 2 ≤ L) (B : ℕ) :
    width L B * precision L * numHeads L * 5 ≤ bound L B := by
  have hh : numHeads L ≤ 289*L := by unfold numHeads; omega
  have hw : 2*(L+3)+3*B+48 ≤ 29*(B+L) := by omega
  unfold width precision bound
  calc
    _ ≤ 289*L*(29*(B+L))*(768*L)*(289*L)*5 := by gcongr
    _ = 9300898560 * (B+L) * L^3 := by ring
    _ ≤ _ := by gcongr; norm_num

structure Certificate (N M B L : ℕ) (mode : Mode) (d : Bool) (T : Model L B) : Prop where
  dimensions : Fintype.card (F L B) = width L B ∧ Fintype.card (PortStage.All L) = numHeads L
  layers : T.blocks.length = 5
  cost : PosFree.cost T (precision L) ≤ bound L B
  alphabet : #(PortAlphabet.words L) ≤ 2^(precision L)
  trace : TraceWords.Fits (PortAlphabet.words L) (prim L mode) T N M
  exact : ∀ (x : Fin N → ℕ), (∀ i, x i < M) → Fits M B x →
    PosFree.output (prim L mode) T x = spec (policy d) M x

variable [NeZero N] [NeZero M]

def network (d : Bool) (N M B : ℕ) [NeZero M] :=
  compile (net d N M (bitsFor N M) B)

theorem certified (mode : Mode) (d : Bool) (hb : B ≤ M) :
    Certificate N M B (bitsFor N M) mode d (network d N M B) := by
  obtain ⟨hl,hn,hm,hc⟩ := parameters N M
  refine ⟨dimensions _ _,(length _).trans (depth_net _),?_,?_,
    PortTrace.fits mode hl (by omega) _ (safe_net hl _) M,?_⟩
  · rw [network,PortCompiler.cost,depth_net]
    exact budget hl _
  · exact (PortAlphabet.size _).trans (Nat.pow_le_pow_right (by decide)
      (by unfold precision; omega))
  · intro x hx hs
    rw [network,PortCompiler.output]
    exact CubeChain.counting mode d hb x hx hs

theorem unconditional (d : Bool) :
    let L := bitsFor N M
    let B := root M
    let T := network d N M B
    B^3 ≤ 8*M ∧ ∀ mode : Mode, Certificate N M B L mode d T ∧
      ∀ (x : Fin N → ℕ), (∀ i, x i < M) →
        PosFree.output (prim L mode) T x = spec (policy d) M x := by
  obtain ⟨hb,hm,hb'⟩ := root_bounds M
  exact ⟨hb',fun mode => ⟨certified mode d hb,
    fun x hx => (certified mode d hb).exact x hx (covered hm x)⟩⟩

theorem small_support (mode : Mode) (d : Bool) (hb : B ≤ M)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (hs : #(Multiplicity.support x) ≤ B^2) :
    PosFree.output (prim (bitsFor N M) mode) (network d N M B) x = spec (policy d) M x :=
  (certified mode d hb).exact x hx (.inl hs)

end CubeModel
