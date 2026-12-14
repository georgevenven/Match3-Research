import HashSupport

/-!
Each query gives the entire answer vector, both with and without
repeated indices. The requested high-digit sum can be arbitrary.
Two instances share the first token and all replies, but have opposite
answers at all positions for the original modulus.
-/
noncomputable section
namespace HashAdversary
open Finset HashSupport HashReduction HashCollision Carry
variable {N B M K r : ℕ} [NeZero N] [NeZero B] [NeZero M]

abbrev Response (N : ℕ) := (Fin N → Prop) × (Fin N → Prop)
def full (N : ℕ) : Response N := (fun _ => True, fun _ => True)

def reply (K : ℕ) (x : Fin N → ZMod M) (q : Query M B) : Response N :=
  let ok := fun i j k => (high K q.1 (x i) : ZMod B) +
    high K q.1 (x j) + high K q.1 (x k) = q.2
  (fun i => ∃ j k, ok i j k,fun i => ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ok i j k)

def rich (S : Finset (ZMod M)) (x : Fin N → ZMod M) :=
  ∀ i b c, b ∈ S → c ∈ S →
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x j = b ∧ x k = c

omit [NeZero N] in
theorem replies (s : Size M B K) (hk : 2 ≤ K) (Q : Fin r → Query M B)
    (S : Finset (ZMod M)) (hS : support K Q ⊆ S) (hneg : ∀ y ∈ S, -y ∈ S)
    (x : Fin N → ZMod M) (hx : ∀ i, x i ∈ S) (hr : rich S x) (j : Fin r) :
    reply K x (Q j) = full N := by
  have hp (i : Fin N) : (reply K x (Q j)).2 i := by
    obtain ⟨z,hz,he⟩ := witness s hk Q j (x i)
    obtain ⟨a,b,hia,hib,hab,ha,hb⟩ := hr i (-(x i)) z (hneg _ (hx i)) (hS hz)
    exact ⟨a,b,hia,hib,hab,by dsimp only; rw [ha,hb]; exact he⟩
  apply Prod.ext
  · funext i
    obtain ⟨a,b,_,_,_,h⟩ := hp i
    exact propext (iff_true_intro (show (reply K x (Q j)).1 i from ⟨a,b,h⟩))
  · funext i
    exact propext (iff_true_intro (hp i))

theorem indistinguishable (s : Size M B K) (hk : 2 ≤ K) (hn : 12*r+10 ≤ N)
    (Q : Fin r → Query M B) :
    ∃ x y : Fin N → ZMod M, x 0 = 1 ∧ y 0 = 1 ∧
    (∀ j, reply K x (Q j) = full N ∧ reply K y (Q j) = full N) ∧
    ∀ i, (¬ oracle (reuse N) x i ∧ ¬ oracle (strict N) x i) ∧
      oracle (reuse N) y i ∧ oracle (strict N) y i := by
  let S := support K Q
  let T := insert (0:ZMod M) S
  have hs : S ⊆ T := subset_insert _ _
  have ha : #S ≤ 4*r+2 := bound K Q
  have hb : #T ≤ #S+1 := card_insert_le _ _
  have hns (z) (hz : z ∈ S) : -z ∈ S := HashSupport.neg K Q z hz
  have hnt (z) (hz : z ∈ T) : -z ∈ T := by
    rcases mem_insert.mp hz with rfl|h
    · simp [T]
    · exact hs (hns _ h)
  obtain ⟨x,hx₀,hx,hx'⟩ := SupportFill.fill (N:=N) S 1 (one K Q) (by omega)
  obtain ⟨y,hy₀,hy,hy'⟩ := SupportFill.fill (N:=N) T 1 (hs (one K Q)) (by omega)
  refine ⟨x,y,hx₀,hy₀,fun j => ⟨replies s hk Q S (Subset.refl _) hns x hx hx' j,
    replies s hk Q T hs hnt y hy hy' j⟩,?_⟩
  intro i
  have hf (P : Policy N) : ¬ oracle P x i := by
    rintro ⟨p,_,hp⟩
    let h2 := (parity s hk).2
    have he := congrArg (ZMod.castHom h2 (ZMod 2)) hp
    rw [map_add,map_add,map_zero,odd s hk h2 Q _ (hx _),odd s hk h2 Q _ (hx _),
      odd s hk h2 Q _ (hx _)] at he
    exact (by decide : (1:ZMod 2)+1+1 ≠ 0) he
  obtain ⟨a,b,hia,hib,hab,h₁,h₂⟩ := hy' i (-y i) 0 (hnt _ (hy i)) (mem_insert_self _ _)
  have he : y i+y a+y b = 0 := by rw [h₁,h₂,add_neg_cancel,add_zero]
  exact ⟨⟨hf _,hf _⟩,(usual y i).mpr ⟨a,b,he⟩,(distinct y i).mpr ⟨a,b,hia,hib,hab,he⟩⟩

end HashAdversary
