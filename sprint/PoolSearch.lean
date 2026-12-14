import PoolStep

/-!
Exactly r+1 batches of common Boolean masks on d ranks. The input to
the algorithm consists of public tables and an oracle. In particular
the unknown relation is only used in the specification and its proof.
-/
noncomputable section
namespace PoolSearch
open Finset ListCover PoolMasks PoolStep
open scoped Classical
variable {d K D a t r : ℕ} {F P : Family d K} {S : Relation d}
  {x : Fin d → ℕ} {U : Finset (Fin d)} {O : Oracle d}

def useFirst (u v : Option ℕ) := match u with
  | none => v
  | some z => some z

def go (O : Oracle d) (F P : Family d K) (x : Fin d → ℕ) (D a t : ℕ) :
    ℕ → Finset (Fin d) → Fin d → Option ℕ
  | 0, U => now (batch O F x D U)
  | j+1, U =>
    let w := batch O F x D U
    let later := go O F P x D a t j (nextPool F P a t U w)
    fun i => useFirst (now w i) (later i)

def proper (T : Finset ℕ) (y : Option ℕ) :=
  match y with
  | some z => z ∈ T
  | none => T = ∅

theorem next_bound (hp : Good F P a t) (ht : 0 < t) (ha : 0 < a)
    (hu : #U ≤ a^(r+1)) (w : Replies d K D) :
    #(nextPool F P a t U w) ≤ a^r := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [pow_succ'] at hu
  exact (shrink (ListCover.length hp.1.1) ht).trans hu

theorem correct (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    (hp : Good F P a t) (ht : 0 < t) (ha : 0 < a)
    (hu : #U ≤ a^(r+1)) (i : Fin d) :
    proper ((S i ∩ U).image x) (go O F P x D a t r U i) := by
  induction r generalizing U with
  | zero =>
    rw [go]
    cases e : now (batch O F x D U) i with
    | some z => exact sound ho hD hx e
    | none =>
      change (S i ∩ U).image x = ∅
      have h : S i ∩ U = ∅ := by
        by_contra hn
        have hbad := hp.2.2 _ ⟨nonempty_iff_ne_empty.mpr hn,unresolved ho hD hx e⟩
        have hle : #(S i ∩ U) ≤ #U := card_le_card inter_subset_right
        simp only [zero_add,pow_one] at hu
        omega
      simp [h]
  | succ r ih =>
    let V := nextPool F P a t U (batch O F x D U)
    have hV : #V ≤ a^(r+1) := next_bound hp ht ha hu _
    have hv : V ⊆ U := PoolMasks.subset
    have hrec := ih hV
    change proper ((S i ∩ U).image x) (useFirst (now (batch O F x D U) i) (go O F P x D a t r V i))
    cases e : now (batch O F x D U) i with
    | some z => exact sound ho hD hx e
    | none =>
      change proper ((S i ∩ U).image x) (go O F P x D a t r V i)
      cases eg : go O F P x D a t r V i with
      | some z =>
        rw [eg] at hrec
        change z ∈ (S i ∩ V).image x at hrec
        obtain ⟨v,hv',hz⟩ := mem_image.mp hrec
        exact mem_image.mpr ⟨v,inter_subset_inter (Subset.refl _) hv hv',hz⟩
      | none =>
        rw [eg] at hrec
        change (S i ∩ V).image x = ∅ at hrec
        change (S i ∩ U).image x = ∅
        by_contra hn
        have hsi : (S i ∩ U).Nonempty := by
          simpa only [image_nonempty] using nonempty_iff_ne_empty.mpr hn
        exact (survive ho hD hx hp hsi e).image x |>.ne_empty <| hrec

theorem run (ho : Correct S O) (hD : 0 < D) (hx : Words x D)
    (hp : Good F P a t) (ht : 0 < t) (ha : 0 < a)
    (hs : d ≤ a^(r+1)) (i : Fin d) :
    proper ((S i).image x) (go O F P x D a t r univ i) := by
  simpa only [inter_univ] using correct ho hD hx hp ht ha
    (U:=univ) (r:=r) (by simpa using hs) i

end PoolSearch
