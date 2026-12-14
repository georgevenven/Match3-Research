import Partners
import AffineSample
import OracleCarry

/-!
One nonadaptive batch of *ordinary Boolean* Match3 calls, with
a decoder reading just the input token and its own row's replies.
0 is a certified negative, 1 is a detectable failure, ≥2 packs a pair.
-/
noncomputable section
namespace WitnessBatch
open Finset SameMask AffineMasks AffineSample Partners
open scoped Classical
variable {N M D p r : ℕ} [Fact p.Prime]

abbrev Jobs (r D : ℕ) :=
  Option (Fin r × Fin (D+1) × Fin D × Bool × SameMask.Job)

def ask (M D : ℕ) (U : Fin r → Draw p) : Jobs r D → ℕ → ℕ
  | none => id
  | some (a,j,t,b,q) => fun v =>
    SameMask.query M q v (test (mark (U a) j.val) t b v)

def bits (M x : ℕ) (U : Fin r → Draw p) (y : Jobs r D → Prop)
    (a : Fin r) (j : Fin (D+1)) : ReadBits.Bits D :=
  fun t b => SameMask.read M x (test (mark (U a) j.val) t b x)
    (fun q => y (some (a,j,t,b,q)))

def Cert (M x : ℕ) (U : Fin r → Draw p) (y : Jobs r D → Prop) (v : ℕ) :=
  ∃ a j, ReadBits.read (bits M x U y a j) = some v

def report (M : ℕ) (U : Fin r → Draw p) (x : ℕ) (y : Jobs r D → Prop) :=
  if y none then
    if h : ∃ v, Cert M x U y v then
      pack M h.choose (mate M x h.choose)
    else 1
  else 0

def results (O : Boolean N) (M D : ℕ) (U : Fin r → Draw p) (x : Fin N → ℕ) (i : Fin N) :=
  fun q => O (ask M D U q ∘ x) i

def run (O : Boolean N) (M D : ℕ) (U : Fin r → Draw p) (x : Fin N → ℕ) (i : Fin N) :=
  report M U (x i) (results O M D U x i)

theorem valid (U : Fin r → Draw p) (q : Jobs r D) (v : ℕ) (hv : v < M) : ask M D U q v < M := by
  rcases q with _|⟨a,j,t,b,q⟩
  · exact hv
  · exact SameMask.valid (by omega) _ _ _

private theorem batch_length (K : Type) [Fintype K] (r D : ℕ) :
    Fintype.card (Option (Fin r × Fin (D+1) × Fin D × Bool × K)) =
      1+Fintype.card K*r*(D+1)*D*2 := by
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem card (r D : ℕ) :
    Fintype.card (Jobs r D) = 1+3499200*r*(D+1)*D*2 := by
  have h := batch_length SameMask.Job r D
  rw [SameMask.jobs] at h
  exact h

variable {O : Boolean N} {x : Fin N → ℕ}

theorem bits_eq (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (U : Fin r → Draw p) (i : Fin N) (a : Fin r) (j : Fin (D+1)) :
    bits M (x i) U (results O M D U x i) a j =
      ReadBits.answers (part (options M x i) (U a) j.val) D := by
  funext t b
  apply propext
  exact (exact_mask hm O ho x hx (test (mark (U a) j.val) t b ∘ x) i).trans
    (mask_iff _ _ _ _ _)

theorem cert_iff (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hd : M ≤ 2^D) (U : Fin r → Draw p) (i : Fin N) (v : ℕ) :
    Cert M (x i) U (results O M D U x i) v ↔
    ∃ a : Fin r, ∃ j : Fin (D+1), part (options M x i) (U a) j.val = {v} := by
  have hd0 : 0 < D := by
    by_contra! h
    have hd1 : D = 0 := by omega
    rw [hd1,pow_zero] at hd
    omega
  unfold Cert
  refine exists_congr fun a => exists_congr fun j => ?_
  rw [bits_eq hm ho hx]
  exact ReadBits.read_iff hd0 (fun w hw => (bound hx i w (mem_filter.mp hw).1).trans_le hd)

theorem sound (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hd : M ≤ 2^D) (U : Fin r → Draw p) (i : Fin N) :
    run O M D U x i = 1 ∨ Right M x i (run O M D U x i) := by
  have base : results O M D U x i none ↔ ∃ j k, Hit M x i j k := ho x hx i
  unfold run report
  split
  · split
    · rename_i h
      obtain ⟨a,j,e⟩ := (cert_iff hm ho hx hd U i h.choose).mp h.choose_spec
      have hv : h.choose ∈ part (options M x i) (U a) j.val := e.symm ▸ mem_singleton_self _
      exact .inr (.inr (Partners.report hx (mem_filter.mp hv).1))
    · exact .inl rfl
  · rename_i h
    exact .inr (.inl ⟨rfl, fun he => h (base.mpr he)⟩)
theorem failure (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hd : M ≤ 2^D) (U : Fin r → Draw p) (i : Fin N) (hf : run O M D U x i = 1) :
    ∀ a : Fin r, U a ∈ bad p D (options M x i) := by
  unfold run report at hf
  split at hf
  · rename_i hn
    split at hf
    · unfold pack at hf
      omega
    · rename_i h
      intro a
      refine mem_filter.mpr ⟨mem_univ _,(exists_iff O ho x hx i).mp hn,?_⟩
      intro j hj
      obtain ⟨v,hv⟩ := card_eq_one.mp hj
      exact h ⟨v,(cert_iff hm ho hx hd U i v).mpr ⟨a,j,hv⟩⟩
  · contradiction

private theorem mem_fail {Ω : Type} [Fintype Ω] (f : Fin N → Finset Ω)
    (U : Fin r → Ω) (i : Fin N) (h : ∀ a, U a ∈ f i) : U ∈ RepeatBound.fail f r :=
  mem_filter.mpr ⟨mem_univ _,i,h⟩

theorem all_targets (hm : 90 ≤ M) (ho : Correct M O) (hx : ∀ j, x j < M)
    (hm' : M ≤ p) (hn : 3*N ≤ p) (hd : p ≤ 2^D) (r : ℕ) :
    #(univ.filter fun U : Fin r → Draw p => ∃ i, ¬ Right M x i (run O M D U x i)) * 9^r ≤
      N*7^r*(Fintype.card (Draw p))^r := by
  apply le_trans _ (all_rows (options M x) (fun i v hv => (bound hx i v hv).trans_le hm')
    (fun i => (Nat.mul_le_mul_left _ (Partners.size M x i)).trans hn) hd r)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro U hu
  obtain ⟨i,hi⟩ := (mem_filter.mp hu).2
  have hf := (sound hm ho hx (hm'.trans hd) U i).resolve_right hi
  apply mem_fail _ _ i
  exact failure hm ho hx (hm'.trans hd) U i hf

end WitnessBatch
