import SparseMoments

/-! A support can grow by at most three when the next binary digit
is revealed. In the opposite direction a full integer sum has at
most two different truncations at any level. -/
namespace PrefixSums
open Finset

variable {A : Type} (D : Finset A) (f g : A → ℕ)

def atBit (f g : A → ℕ) (h : ℕ) (a : A) := f a / 2^h + g a / 2^h

def support (D : Finset A) (f g : A → ℕ) (h : ℕ) := D.image (atBit f g h)

theorem base {H : ℕ} (hf : ∀ a ∈ D, f a < 2^H) (hg : ∀ a ∈ D, g a < 2^H) :
    #(support D f g H) ≤ 1 := by
  suffices support D f g H ⊆ {0} by simpa using card_le_card this
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  simp [atBit,Nat.div_eq_of_lt (hf a ha),Nat.div_eq_of_lt (hg a ha)]

theorem refine (h : ℕ) :
    #(support D f g h) ≤ 3 * #(support D f g (h+1)) := by
  let w := fun u : ℕ × ℕ => 2 * u.2 + u.1
  suffices support D f g h ⊆ (range 3 ×ˢ support D f g (h+1)).image w by
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨(f a / 2^h % 2 + g a / 2^h % 2, atBit f g (h+1) a),
    mem_product.mpr ⟨mem_range.mpr (by omega),mem_image_of_mem _ ha⟩,?_⟩
  dsimp [w,atBit]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

private lemma split (x y d : ℕ) (hd : 0 < d) :
    ∃ b < 2, x/d + y/d = (x+y)/d - b := by
  have hf := Nat.mod_add_div x d
  have hg := Nat.mod_add_div y d
  have hi := Nat.mod_lt x hd
  have hj := Nat.mod_lt y hd
  have he : (x+y)/d = (x%d+y%d)/d + (x/d+y/d) := by
    conv_lhs => rw [show x+y = x%d+y%d + d*(x/d+y/d) by rw [mul_add]; omega]
    rw [Nat.add_mul_div_left _ _ hd]
  exact ⟨(x%d+y%d)/d,(Nat.div_lt_iff_lt_mul hd).mpr (by omega), by rw [he,Nat.add_sub_cancel_left]⟩

theorem coarse (h : ℕ) :
    #(support D f g h) ≤ 2 * #(support D f g 0) := by
  let w := fun u : ℕ × ℕ => u.2 / 2^h - u.1
  suffices support D f g h ⊆ (range 2 ×ˢ support D f g 0).image w by
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,he⟩ := split (f a) (g a) (2^h) (by positivity)
  refine mem_image.mpr ⟨(b, atBit f g 0 a),
    mem_product.mpr ⟨mem_range.mpr hb,mem_image_of_mem _ ha⟩,?_⟩
  simpa [w,atBit] using he.symm

end PrefixSums
