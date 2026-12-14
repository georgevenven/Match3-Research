import ReadBits

/-!
Sets of *values*. Two or more copies of the same partner give one
element of the set. A positive answer is packed as 2 + M*v + w.
-/
noncomputable section
namespace Partners
open SameMask Finset
open scoped Classical
variable {N M D : ℕ}

def options (M : ℕ) (x : Fin N → ℕ) (i : Fin N) :=
  (univ.filter fun j => ∃ k, Hit M x i j k).image x

theorem mem {x : Fin N → ℕ} {i : Fin N} {v : ℕ} :
    v ∈ options M x i ↔ ∃ j k, x j=v ∧ Hit M x i j k := by
  simp only [options,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,⟨k,h⟩,e⟩
    exact ⟨j,k,e,h⟩
  · rintro ⟨j,k,e,h⟩
    exact ⟨j,⟨k,h⟩,e⟩

theorem bound {x : Fin N → ℕ} (hx : ∀ j, x j < M) (i : Fin N) :
    ∀ v ∈ options M x i, v < M := by
  intro v hv
  obtain ⟨j,_,rfl,_⟩ := mem.mp hv
  exact hx j

theorem size (M : ℕ) (x : Fin N → ℕ) (i : Fin N) : #(options M x i) ≤ N :=
  card_image_le.trans ((card_filter_le _ _).trans (by simp))

theorem exists_iff (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) :
    O x i ↔ (options M x i).Nonempty := by
  rw [ho x hx i]
  constructor
  · rintro ⟨j,k,h⟩
    exact ⟨_,mem.mpr ⟨j,k,rfl,h⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨j,k,_,h⟩ := mem.mp hv
    exact ⟨j,k,h⟩

def test (G : ℕ → Bool) (t : Fin D) (b : Bool) (v : ℕ) :=
  G v && (v.testBit t.val == b)

theorem mask_iff (G : ℕ → Bool) (t : Fin D) (b : Bool) (x : Fin N → ℕ) (i : Fin N) :
    Mask M x (test G t b ∘ x) i ↔
    ReadBits.answers ((options M x i).filter fun v => G v = true) D t b := by
  simp only [Mask,test,Function.comp_apply,Bool.and_eq_true,beq_iff_eq,ReadBits.answers,
    mem_filter,mem]
  constructor
  · rintro ⟨j,k,⟨hg,hb⟩,h⟩
    exact ⟨x j,⟨⟨j,k,rfl,h⟩,hg⟩,hb⟩
  · rintro ⟨v,⟨⟨j,k,rfl,h⟩,hg⟩,hb⟩
    exact ⟨j,k,⟨hg,hb⟩,h⟩

def mate (M a v : ℕ) := (2*M-(a+v)) % M
def pack (M v w : ℕ) := 2 + M*v + w

theorem mate_eq {x : Fin N → ℕ} (hx : ∀ j, x j < M) {i j k : Fin N} (h : Hit M x i j k) :
    mate M (x i) (x j) = x k := by
  have ha : x i + x j ≤ 2*M := by have := hx i; have := hx j; omega
  have z : x i+x j+(2*M-(x i+x j)) ≡ x i+x j+x k [MOD M] := by
    rw [Nat.add_sub_of_le ha,Nat.ModEq,Nat.mul_mod_left]
    exact h.symm
  unfold mate
  rw [Nat.ModEq] at *
  have eg := (Nat.ModEq.add_left_cancel' (x i+x j) z)
  rw [Nat.ModEq,Nat.mod_eq_of_lt (hx k)] at eg
  exact eg

theorem pack_eq {v w : ℕ} (hw : w < M) :
    (pack M v w - 2) / M = v ∧ (pack M v w - 2) % M = w := by
  rw [pack,add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt hw]
  rw [add_comm,Nat.add_mul_div_left _ _ (by omega : 0 < M),Nat.div_eq_of_lt hw,zero_add]
  exact ⟨rfl,rfl⟩

def Witness (M : ℕ) (x : Fin N → ℕ) (i : Fin N) (y : ℕ) :=
  ∃ j k, Hit M x i j k ∧ y = pack M (x j) (x k)

def Right (M : ℕ) (x : Fin N → ℕ) (i : Fin N) (y : ℕ) :=
  (y=0 ∧ ¬∃ j k, Hit M x i j k) ∨ Witness M x i y

theorem report {x : Fin N → ℕ} (hx : ∀ j, x j < M) {i : Fin N} {v : ℕ}
    (h : v ∈ options M x i) : Witness M x i (pack M v (mate M (x i) v)) := by
  obtain ⟨j,k,rfl,hjk⟩ := mem.mp h
  exact ⟨j,k,hjk,by rw [mate_eq hx hjk]⟩

end Partners
