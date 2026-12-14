import LengthBridge

/-!
For a position-free family, polynomial changes of the length let us
transfer the small-alphabet hypothesis to any polynomial alphabet.
The admissible set of output quantizers can be restricted arbitrarily.
There is no pointwise claim about an isolated length.
-/
noncomputable section
namespace AlphabetTransfer
open PosFree LengthBridge TraceWords ReplicateLayers ResizeCost Filter Finset
variable {n r M B w k : ℕ} {task : Task}

abbrev Allowed := (ℝ → ℝ) → Prop

def feasible (A : Allowed) (task : Task) (n M w : ℕ) : Prop :=
  ∃ (F H : Type) (f : Fintype F) (h : Fintype H),
    let _ := f
    let _ := h
    ∃ (T : Model F H) (p : ℕ) (S : Finset ℝ) (q : ℝ → ℝ) (hq : q 0 = 0),
      A q ∧ 0 < p ∧ (0:ℝ) ∈ S ∧ #S ≤ 2^p ∧
      cost T p ≤ w ∧ Fits S (exactMean q hq) T n M ∧ solve (exactMean q hq) T task n M

def easy (A : Allowed) (task : Task) (U : ℕ → ℕ) : Prop :=
  ∃ w : ℕ → ℕ, Subpower w ∧ ∀ᶠ n : ℕ in atTop, feasible A task n (U n) (w n)

def allPoly (A : Allowed) (task : Task) : Prop :=
  ∀ k : ℕ, ∃ w : ℕ → ℕ, Subpower w ∧
    ∀ᶠ n : ℕ in atTop, ∀ M ≤ n^k, feasible A task n M (w n)

variable {A : Allowed} {U : ℕ → ℕ}

theorem resize (hr : adequate task n r) (hB : 0 < B) (hb : 9*M ≤ B)
    (h : feasible A task (n*r) B w) :
    feasible A task n M (9*w) := by
  obtain ⟨F,H,f,g,T,p,S,q,hq,ha,hp,hz,hs,hc,hf,ht⟩ := h
  letI := f
  letI := g
  have hsim := boundary (n:=n) q hq (positive hr)
  refine ⟨TileBlocks.Wide F,TileBlocks.Wide H,inferInstance,inferInstance,
    compile T task r B M,p,S,q,hq,ha,hp,hz,hs,?_,
    stored task (positive hr) hB hsim hz hf, correct hr hB hb hsim ht⟩
  rw [(resources T task r B M p).2]
  exact Nat.mul_le_mul_left _ hc

def mult (k n : ℕ) := 9 * n^(max k 3 - 1)
def large (k n : ℕ) := n * mult k n

theorem shape (k : ℕ) (hn : 9 ≤ n) :
    n ≤ large k n ∧ large k n ≤ n^(max k 3 + 1) ∧
    n^2 < mult k n - 1 ∧ 9*n^k ≤ large k n := by
  have hk : 1 ≤ n := by omega
  have h₁ : n^2 ≤ n^(max k 3 - 1) := Nat.pow_le_pow_right hk (by omega)
  have h₂ : 1 ≤ n^2 := Nat.one_le_pow _ n hk
  have h₃ : n^k ≤ n^max k 3 := Nat.pow_le_pow_right hk (by omega)
  have he : large k n = 9 * n^max k 3 := by
    unfold large mult
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ max k 3)]
  refine ⟨?_,?_,?_,by omega⟩
  · exact Nat.le_mul_of_pos_right _ (by unfold mult; omega)
  · rw [he,pow_succ']
    exact Nat.mul_le_mul_right _ hn
  · unfold mult; omega

theorem upward (hu : ∀ᶠ n : ℕ in atTop, n ≤ U n) (he : easy A task U) :
    allPoly A task := by
  obtain ⟨w,hw,hh⟩ := he
  intro k
  have hg : ∀ᶠ n : ℕ in atTop, n ≤ large k n ∧ large k n ≤ n^(max k 3 + 1) := by
    filter_upwards [eventually_ge_atTop 9] with n hn
    exact ⟨(shape k hn).1,(shape k hn).2.1⟩
  refine ⟨fun n => 9*w (large k n),ResizeCost.resize hw (by omega) hg,?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hu.and hh)
  filter_upwards [eventually_ge_atTop 9,eventually_ge_atTop b] with n hn hn'
  intro M hm
  obtain ⟨h₁,_,h₃,h₄⟩ := shape k hn
  obtain ⟨hl,hf⟩ := hb _ (hn'.trans h₁)
  exact resize (r:=mult k n) (by cases task <;> unfold adequate <;> omega)
    (by omega : 0 < U (large k n)) ((Nat.mul_le_mul_left _ hm).trans (h₄.trans hl)) hf

theorem specialize (h : allPoly A task) (hk : ∀ᶠ n : ℕ in atTop, U n ≤ n^k) :
    easy A task U := by
  obtain ⟨w,hw,hh⟩ := h k
  exact ⟨w,hw,(hh.and hk).mono (fun _ h' => h'.1 _ h'.2)⟩

theorem iff_all (hu : ∀ᶠ n : ℕ in atTop, n ≤ U n) (hk : ∀ᶠ n : ℕ in atTop, U n ≤ n^k) :
    easy A task U ↔ allPoly A task := ⟨upward hu,fun h => specialize h hk⟩

theorem linear (A : Allowed) (task : Task) :
    easy A task (fun n => n+1) ↔ allPoly A task := by
  apply iff_all (k:=2)
  · exact Eventually.of_forall (by intro; omega)
  filter_upwards [eventually_ge_atTop 2] with n hn
  nlinarith

theorem power (A : Allowed) (task : Task) (hk : 1 ≤ k) :
    easy A task (fun n => n^k) ↔ allPoly A task := by
  exact iff_all (k:=k) (Eventually.of_forall (fun n => Nat.le_self_pow (by omega) _))
    (Eventually.of_forall (fun _ => le_rfl))

theorem equivalence (A : Allowed) (task : Task) :
    (easy A task (fun n => n+1) ↔ easy A task (fun n => n^3)) ∧
    (easy A task (fun n => n^3) ↔ easy A task (fun n => n^4)) := by
  rw [linear,power A task (show 1 ≤ 3 by decide),power A task (show 1 ≤ 4 by decide)]
  exact ⟨Iff.rfl,Iff.rfl⟩

end AlphabetTransfer
