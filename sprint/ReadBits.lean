import SameMask

/-!
The single-row decoder accepts precisely a singleton set. It sees
only the two Boolean replies for each bit of the candidate.
-/
noncomputable section
namespace ReadBits
open Finset
open scoped Classical
variable {D : ℕ}

theorem eq_word {v w : ℕ} (hv : v < 2^D) (hw : w < 2^D)
    (he : ∀ j : Fin D, v.testBit j.val = w.testBit j.val) : v=w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases b : j < D
  · exact he ⟨j,b⟩
  · have ht : 2^D ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt (hv.trans_le ht),
      Nat.div_eq_of_lt (hw.trans_le ht)]

def unpack (s : Fin D → Bool) : ℕ :=
  if h : ∃ x : ℕ, x < 2^D ∧ ∀ j : Fin D, x.testBit j.val = s j then h.choose else 0

theorem unpack_word {x : ℕ} (hx : x < 2^D) :
    unpack (fun j : Fin D => x.testBit j.val) = x := by
  have h : ∃ v : ℕ, v < 2^D ∧ ∀ j : Fin D, v.testBit j.val = x.testBit j.val :=
    ⟨x,hx,fun _ => rfl⟩
  rw [unpack,dif_pos h]
  exact eq_word h.choose_spec.1 hx h.choose_spec.2

abbrev Bits (D : ℕ) := Fin D → Bool → Prop
def answers (S : Finset ℕ) (D : ℕ) : Bits D :=
  fun j b => ∃ v ∈ S, v.testBit j.val = b

def pattern (y : Bits D) (j : Fin D) := decide (y j true)

def read (y : Bits D) : Option ℕ :=
  if ∀ j b, y j b ↔ pattern y j = b then some (unpack (pattern y)) else none

theorem read_iff {S : Finset ℕ} {x : ℕ} (hD : 0 < D) (hs : ∀ v ∈ S, v < 2^D) :
    read (answers S D) = some x ↔ S = {x} := by
  constructor
  · unfold read
    split
    · rename_i h
      have h0 : ∀ v ∈ S, pattern (answers S D) = fun j => v.testBit j.val :=
        fun v hv => funext fun j => (h j _).mp ⟨v,hv,rfl⟩
      intro eq
      have hx : ∀ v ∈ S, v = x := by
        intro v hv
        rw [h0 v hv,unpack_word (hs v hv)] at eq
        exact Option.some.inj eq
      let j : Fin D := ⟨0,hD⟩
      obtain ⟨v,hv,_⟩ := (h j (pattern (answers S D) j)).mpr rfl
      ext z
      rw [mem_singleton]
      exact ⟨fun hz => hx z hz,fun hz => by rwa [hz,← hx v hv]⟩
    · simp
  · rintro rfl
    have pat : pattern (answers {x} D) = fun j => x.testBit j.val := by
      funext j
      simp [pattern,answers]
    rw [read,pat]
    simp [answers,unpack_word (hs x (mem_singleton_self _))]

theorem nonempty {S : Finset ℕ} (hD : 0 < D) :
    S.Nonempty ↔ ∃ b, answers S D ⟨0,hD⟩ b := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,x,hx,rfl⟩
  · rintro ⟨b,x,hx,_⟩
    exact ⟨x,hx⟩

/-- One same-length Boolean query transmits a bit. Reuse is essential. -/
def send (b : Bool) : ℕ := if b then 0 else 1

theorem receiver {N M : ℕ} (hm : 3 < M) (O : SameMask.Boolean N) (ho : SameMask.Correct M O)
    (f : Fin N → Bool) (i : Fin N) : O (send ∘ f) i ↔ f i = true := by
  have val (j) : send (f j) ≤ 1 := by unfold send; split <;> decide
  rw [ho (send ∘ f) (fun j => (val j).trans_lt (by omega))]
  constructor
  · rintro ⟨j,k,h⟩
    simp only [SameMask.Hit,Function.comp_apply] at h
    have hi := val i
    have hj := val j
    have hk := val k
    rw [Nat.mod_eq_of_lt (by omega)] at h
    have z : send (f i) = 0 := by omega
    simpa [send] using z
  · intro h
    exact ⟨i,i,by simp [SameMask.Hit,h,send]⟩

end ReadBits
