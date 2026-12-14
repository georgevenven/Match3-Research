import SumsetTrial
import TaggedOracle

/-! All trial multipliers are public. A batch query uses only one symbol,
and its decoder reads only the replies returned to that row. -/
noncomputable section
namespace SumsetBatch
open Finset SumsetPool SumsetTrial CountOracle SelectedSums
open scoped Classical
variable {N M C d A B L n : ℕ}

abbrev Jobs (n L : ℕ) := Fin n × Fin 3 × Fin (check L + 1) × Fin 3

def query (C M d : ℕ) (U : Fin n → Seed A L) (a : Jobs n L) (x : ℕ) :=
  CubicTags.encode C (d*(U a.1).val*a.2.2.1.val) (a.2.1.val*M) a.2.2.2.val 0 x 0

def unit (L q : ℕ) : Fin (check L + 1) :=
  ⟨q%(check L + 1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def read (ans : Jobs n L → ℕ) :=
  let F : CertifiedTrials.Reports (Fin n) 1 :=
    fun w j _ => verify (secondary L) fun q => ∑ c : Fin 3, ans (j,w,unit L q,c)
  CertifiedTrials.run F id 0

theorem card (n L : ℕ) :
    Fintype.card (Jobs n L) = 9*n*(check L + 1) := by
  simp only [Jobs,Fintype.card_prod,Fintype.card_fin]
  ring

theorem valid (hc : 0 < C) (M d : ℕ) (U : Fin n → Seed A L) (a : Jobs n L) (x : ℕ) :
    query C M d U a x < C := Nat.mod_lt _ hc

theorem room (hd : d*A ≤ N*B) (p : Seed A L) {q : ℕ} (hq : q ≤ check L) :
    90*(d*p.val*q) ≤ N*colors B L := by
  have hp : p.val ≤ top 1 A L := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp p.property).1)
  rw [← SumsetPool.room]
  have ht : d*p.val ≤ top N B L := calc
    _ ≤ d * top 1 A L := Nat.mul_le_mul_left _ hp
    _ = 32*(d*A)*L^2 := by unfold top; ring
    _ ≤ 32*(N*B)*L^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = top N B L := by unfold top; ring
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ht hq)

theorem entry (r : Rule N) (O : Oracle N) (ho : implements r (N*colors B L) O)
    (hd : 0 < d) (hc : d*A ≤ N*B) (U : Fin n → Seed A L) (x : Fin N → ℕ)
    (i : Fin N) (M : ℕ) (w : Fin 3) (j : Fin n) (q : ℕ) (hq : 0 < q) (hle : q ≤ check L) :
    (∑ c : Fin 3, O (query (N*colors B L) M d U (j,w,unit L q,c) ∘ x) i) =
      hits r x (w.val*M) (d*(U j).val*q) i := by
  have hp := ((mem_filter.mp (U j).property).2).pos
  have hu : (unit L q).val = q := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)
  have h := congrFun (TaggedOracle.probe_eq ho
    (show 0 < d*(U j).val*q by positivity) (room hc (U j) hle) (w.val*M) x) i
  simp only [Function.comp_def,query,hu]
  exact h

theorem realize (r : Rule N) (O : Oracle N) (ho : implements r (N*colors B L) O)
    (hl : 2 ≤ L) (hd : 0 < d) (hc : d*A ≤ N*B) (U : Fin n → Seed A L)
    (x : Fin N → ℕ) (i : Fin N) (M : ℕ) :
    read (fun q => O (query (N*colors B L) M d U q ∘ x) i) =
      SumsetTrial.run r M d x U i := by
  have he (w : Fin 3) (j : Fin n) :
      verify (secondary L) (fun q =>
        ∑ c : Fin 3, O (query (N*colors B L) M d U (j,w,unit L q,c) ∘ x) i) =
      test r M d A L x w (U j) i := by
    have h1 : 1 ≤ check L := by unfold check; exact Nat.succ_le_iff.mpr (by positivity)
    have heq := entry r O ho hd hc U x i M w j
    have hf (q : ℕ) (hq : q ∈ secondary L) := heq q (mem_filter.mp hq).2.pos
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1))
    simp only [test,trials,report,verify,heq 1 (by decide) h1]
    have he' := forall_congr' (fun q => forall_congr' fun hq : q ∈ secondary L =>
      iff_of_eq (congrArg (· = hits r x (w.val*M) (d*(U j).val*1) i) (hf q hq)))
    exact if_congr he' rfl rfl
  simp only [read,SumsetTrial.run,CertifiedTrials.run,id_eq,he]

end SumsetBatch
