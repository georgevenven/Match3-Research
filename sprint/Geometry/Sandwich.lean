import Star

/-! Sparse factorizations of two matrices give a bound on the spectral
value of their product with an arbitrary diagonal in between. -/
noncomputable section
namespace MatchPrice
open Finset
open scoped Classical
variable {F X Y I J Z : Type} [Field F] [Fintype X] [Fintype Y]
  [Fintype I] [Fintype J] [Fintype Z]

def gram (u : Z → I → F) (v : Z → J → F) (w : Z → F) : I → J → F :=
  fun i j => ∑ z, w z * (u z i * v z j)

theorem nz_gram (u : Z → I → F) (v : Z → J → F) (w : Z → F)
    {b d : ℕ} (hu : ∀ z, nz (u z) ≤ b) (hv : ∀ z, nz (v z) ≤ d) :
    ∑ i, nz (gram u v w i) ≤ Fintype.card Z * (b*d) := by
  have h1 : ∑ i, nz (gram u v w i) = nz (fun t : I × J => gram u v w t.1 t.2) := by
    simp only [nz_eq, Fintype.sum_prod_type]
  rw [h1]
  refine (nz_sum univ (fun z (t : I × J) => w z * (u z t.1 * v z t.2))).trans ?_
  have hh (z : Z) : nz (fun t : I × J => w z * (u z t.1 * v z t.2)) ≤ b*d :=
    (nz_scale _ _).trans (by rw [nz_prod]; exact Nat.mul_le_mul (hu z) (hv z))
  simpa using sum_le_sum (s := univ) (fun z _ => hh z)

lemma expand_gram (u : Z → I → F) (v : Z → J → F) (w : Z → F) (f : I → F) (g : J → F) :
    (∑ z, w z * ((∑ i, f i * u z i) * (∑ j, g j * v z j))) =
      ∑ i, ∑ j, gram u v w i j * f i * g j := by
  simp only [sum_mul_sum]
  simp only [mul_sum, gram, sum_mul]
  rw [sum_comm (s := (univ : Finset Z))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset Z))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Both outer sides have cardinality at most n. The middle sum has
one term per z. The estimate charges individual degrees at both layers. -/
theorem Price.sandwich (P : Price F X Y) {A : X → Z → F} {B : Y → Z → F}
    {a b n : ℕ} (hA : Factors A a b) (hB : Factors B a b)
    (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n)
    (ha : 0 < a) (hn : 0 < n) (w : Z → F) :
    P.val (fun x y => ∑ z, w z * (A x z * B y z)) ^ 3 ≤
      4 * (n : ℝ)^2 * Fintype.card Z * ((a : ℝ)*b)^2 := by
  obtain ⟨I, fI, l, u, hl, hu, e⟩ := hA
  obtain ⟨J, fJ, r, v, hr, hv, e'⟩ := hB
  have h := P.stars (fun i x => l x i) (fun j y => r y j) (gram u v w)
    (Nat.mul_pos hn ha) ((nz_total hl).trans (Nat.mul_le_mul_right _ hx))
    ((nz_total hr).trans (Nat.mul_le_mul_right _ hy))
  have he : (fun x y => ∑ z, w z * (A x z * B y z)) =
      fun x y => ∑ i, ∑ j, gram u v w i j * l x i * r y j := by
    funext x y
    simp only [e, e']
    exact expand_gram u v w (l x) (r y)
  rw [he]
  refine h.trans ?_
  calc
    _ ≤ 4 * (↑(n*a) : ℝ)^2 * ↑(Fintype.card Z * (b*b)) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nz_gram u v w hu hv)) (by positivity)
    _ = _ := by push_cast; ring

end MatchPrice
