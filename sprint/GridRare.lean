import FirstState
import GridVisible

/-!
The grid analogue of the one-sided comparison bound.  A disjoint accepted
pair is identified by its message transcript and its bitwise union.
-/
noncomputable section
namespace GridRare
open Finset DisjointCounts RealLower OneLayer GridVisible
open scoped Classical
variable {N H m n p : ℕ} {T : Type}

def accepts (F : Bits n → Bits n → Prop) :=
  univ.filter (fun z : Bits n × Bits n => F z.1 z.2)

private theorem encode {D V : Type} [Fintype D] [Fintype V]
    (l r : Bits n → D) (a b : Bits n → D → D → V)
    (ans : D → D → V → V → Prop) (F : Bits n → Bits n → Prop)
    (hs : ∀ i j, F i j → ¬meets i j)
    (he : ∀ i j, ans (l i) (r j) (a i (l i) (r j)) (b j (l i) (r j)) ↔ F i j) :
    #(accepts F) ≤ (Fintype.card D)^2 * (Fintype.card V)^2 * 2^n := by
  let f := fun i j => (l i, r j, a i (l i) (r j), b j (l i) (r j))
  have cross (i j k z) (h : f i j = f k z) (ht : F i j) : ¬meets i z := by
    apply hs
    have hr : r j = r z := congrArg (fun y => y.2.1) h
    have hl : l i = l k := congrArg Prod.fst h
    have hb : b j (l i) (r j) = b z (l k) (r z) := congrArg (fun y => y.2.2.2) h
    have hh : b z (l i) (r z) = b j (l i) (r j) := by rw [hb,hl]
    rw [← he,hh,← hr,he]
    exact ht
  let enc := fun t : ↥(accepts F) =>
    (f t.val.1 t.val.2, (fun k => t.val.1 k || t.val.2 k))
  have inj : Function.Injective enc := by
    rintro ⟨⟨i,j⟩,hi⟩ ⟨⟨k,z⟩,hk⟩ e
    have ci : F i j := (mem_filter.mp hi).2
    have ck : F k z := (mem_filter.mp hk).2
    have heq : f i j = f k z := congrArg Prod.fst e
    have p1 := cross _ _ _ _ heq ci
    have p2 := cross _ _ _ _ heq.symm ck
    have p3 := hs _ _ ci
    have p4 := hs _ _ ck
    have pairs (w : Fin n) : i w = k w ∧ j w = z w := by
      have ew : (i w || j w) = (k w || z w) :=
        congrArg (fun x => x.2 w) e
      have a1 : ¬(i w = true ∧ z w = true) := fun h => p1 ⟨w,h⟩
      have a2 : ¬(k w = true ∧ j w = true) := fun h => p2 ⟨w,h⟩
      have a3 : ¬(i w = true ∧ j w = true) := fun h => p3 ⟨w,h⟩
      have a4 : ¬(k w = true ∧ z w = true) := fun h => p4 ⟨w,h⟩
      revert ew a1 a2 a3 a4
      cases i w <;> cases j w <;> cases k w <;> cases z w <;> decide
    exact Subtype.ext (Prod.ext (funext fun w => (pairs w).1) (funext fun w => (pairs w).2))
  have sz := Fintype.card_le_of_injective enc inj
  simpa [Fintype.card_prod, Fintype.card_fun, pow_two, mul_comm,mul_assoc,mul_left_comm]
    using sz

theorem bound (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (A : Layer N H m T)
    (hb : ∀ a b, fits p A (assemble S l r a b))
    (decision : (Fin H → Fin m → ℝ) → Prop)
    (F : Bits n → Bits n → Prop)
    (hs : ∀ i j, F i j → ¬meets i j)
    (heq : ∀ a b, decision (result A (assemble S l r a b)) ↔ F a b) :
    #(accepts F) ≤ 2^(2*H*(m+1)*(p + Nat.clog 2 N + 2)) * 2^n := by
  let dl := fun a h => send p S (l a) (E A h)
  let dr := fun b h => send p Sᶜ (r b) (E A h)
  let sl := fun a (u v : Fin H → Word N p) h k =>
    send p S (l a) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let sr := fun b (u v : Fin H → Word N p) h k =>
    send p Sᶜ (r b) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let read := fun (u v : Fin H → Fin m → Word N p) h k =>
    ((join (N:=N) (p:=p) (u h k) (v h k) : ℤ) : ℝ) / A.R^192
  let ans := fun (_ _ : Fin H → Word N p) u v => decision (read u v)
  have sim (a b : Bits n) :
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
        F a b := by
    have d (h : Fin H) : join (N:=N) (p:=p) (dl a h) (dr b h) = sumE A (assemble S l r a b) h :=
      GridVisible.split S l r a b (E A h) ((hb a b).1 h)
    have he : read (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) =
        result A (assemble S l r a b) := by
      funext h k
      simp only [read,sl,sr,d]
      rw [GridVisible.split S l r a b _ ((hb a b).2 h k)]
      exact (head_eq _ _ _).symm
    change decision (read _ _) ↔ _
    rw [he]
    exact heq _ _
  have hc := encode dl dr sl sr ans F hs sim
  simp only [Fintype.card_fun,Word,Fintype.card_fin] at hc
  refine hc.trans_eq ?_
  congr 1
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  congr 1
  ring

end GridRare
