import HashAdversary

/-!
A deterministic decision tree can use every previous vector of replies
to choose the next odd multiplier and the requested sum. It also sees
the original symbol at the target row. There is no other input access.
-/
noncomputable section
namespace HashAdaptive
open HashSupport HashAdversary HashCollision HashReduction Carry
variable {N B M K r : ℕ}

inductive Tree (N M B : ℕ) : ℕ → Type
  | leaf (p : Prop) : Tree N M B 0
  | ask {d : ℕ} (q : Query M B) (f : Response N → Tree N M B d) : Tree N M B (d+1)

def play (K : ℕ) (x : Fin N → ZMod M) : {d : ℕ} → Tree N M B d → Prop
  | _, .leaf p => p
  | _, .ask q f => play K x (f (reply K x q))

def path : {d : ℕ} → Tree N M B d → Fin d → Query M B
  | _, .leaf _ => Fin.elim0
  | _, .ask q f => Fin.cons q (path (f (full N)))

theorem same (T : Tree N M B r) (x y : Fin N → ZMod M)
    (h : ∀ j, reply K x (path T j) = full N ∧ reply K y (path T j) = full N) :
    play K x T ↔ play K y T := by
  induction T with
  | leaf => rfl
  | ask q f ih =>
    have hh : reply K x q = full N ∧ reply K y q = full N := h 0
    rw [play,play,hh.1,hh.2]
    exact ih _ fun j => by simpa only [path, Fin.cons_succ] using h j.succ

theorem lower [NeZero N] [NeZero M] [NeZero B] (s : Size M B K)
    (hk : 2 ≤ K) (A : ZMod M → Tree N M B r) (P : Policy N)
    (hp : P = reuse N ∨ P = strict N)
    (correct : ∀ x : Fin N → ZMod M, play K x (A (x 0)) ↔ oracle P x 0) :
    N < 12*r+10 := by
  by_contra! hN
  obtain ⟨x,y,hx,hy,hr,h⟩ := indistinguishable s hk hN (path (A 1))
  have hx' := correct x
  have hy' := correct y
  rw [hx] at hx'
  rw [hy] at hy'
  have hxy := hx'.symm.trans ((same (A 1) x y hr).trans hy')
  rcases hp with rfl|rfl
  · exact (h 0).1.1 (hxy.mpr (h 0).2.1)
  · exact (h 0).1.2 (hxy.mpr (h 0).2.2)

theorem translated [NeZero B] (hb : ∃ b, B = 2^b) (u : ZMod M)
    (x : Fin N → ZMod M) (c : Fin 3) (i : Fin N) :
    (reply K x (u,-(c.val : ZMod B))).1 i ↔
      oracle (reuse N) (fun j => hashed B K u c (x j)) i := by
  rw [usual]
  have h3 := ZMod.mul_inv_of_unit 3 (DyadicShift.unitThree hb)
  apply exists_congr
  intro j
  apply exists_congr
  intro k
  change (high K u (x i) : ZMod B) + high K u (x j) + high K u (x k) = -(c.val:ZMod B) ↔ _
  rw [← add_eq_zero_iff_eq_neg]
  unfold hashed
  apply iff_of_eq
  congr 1
  linear_combination -(c.val:ZMod B) * h3

end HashAdaptive
