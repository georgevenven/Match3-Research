import RealLower
import OneLayer

/-! Split-input lower bound for fixed-grid attention. As in OneLayer,
the scale is public and the word bounds refer to the integer ticks of
the exponential masses and the weighted summands. -/
noncomputable section
namespace GridVisible
open Finset RealLower DisjointCounts OneLayer Message
variable {N H m n p : ℕ} {T : Type}

abbrev Term (N : ℕ) (T : Type) := Fin N → T → ℤ

def send (p : ℕ) (S : Finset (Fin N)) (y : Fin N → T) (f : Term N T) : Word N p :=
  pack N p (∑ j ∈ S, f j (y j))

theorem split (S : Finset (Fin N)) (l r : Bits n → Fin N → T) (a b : Bits n)
    (f : Term N T) (hb : ∀ j, |f j (assemble S l r a b j)| ≤ (2:ℤ)^p) :
    join (N:=N) (p:=p) (send p S (l a) f) (send p Sᶜ (r b) f) =
      ∑ j, f j (assemble S l r a b j) := by
  unfold join send
  rw [unpack_sum,unpack_sum]
  · rw [← Finset.sum_add_sum_compl S]
    congr 1
    · exact sum_congr rfl fun j hj => by simp [assemble,hj]
    · exact sum_congr rfl fun j hj => by simp [assemble,mem_compl.mp hj]
  · intro j hj
    simpa [assemble,mem_compl.mp hj] using hb j
  · intro j hj
    simpa [assemble,hj] using hb j

structure Layer (N H m : ℕ) (T : Type) where
  R : ℝ
  t : Fin H → Fin N → T → ℝ
  v : Fin H → Fin m → Fin N → T → ℝ
  out : (Fin H → Fin m → ℝ) → ℕ

def E (A : Layer N H m T) (h : Fin H) : Term N T :=
  fun j a => mass A.R (A.t h j a)

def U (A : Layer N H m T) (h : Fin H) (k : Fin m) (d : ℤ) : Term N T :=
  fun j a => term A.R (A.t h j a) (A.v h k j a) d

def sumE (A : Layer N H m T) (x : Fin N → T) (h : Fin H) : ℤ :=
  ∑ j, E A h j (x j)

def fits (p : ℕ) (A : Layer N H m T) (x : Fin N → T) :=
  (∀ h j, |E A h j (x j)| ≤ (2:ℤ)^p) ∧
    ∀ h k j, |U A h k (sumE A x h) j (x j)| ≤ (2:ℤ)^p

def result (A : Layer N H m T) (x : Fin N → T) (h : Fin H) (k : Fin m) :=
  FullHead.head A.R (fun j => A.t h j (x j)) (fun j => A.v h k j (x j))

private theorem fool {D V : Type} [Fintype D] [Fintype V]
    (l r : Bits n → D) (a b : Bits n → D → D → V)
    (ans : D → D → V → V → Prop) (F : Bits n → Bits n → Prop)
    (hdiag : ∀ i, ¬ F i i) (hcross : ∀ i j, ¬ F i j → ¬ F j i → i = j)
    (he : ∀ i j, ans (l i) (r j) (a i (l i) (r j)) (b j (l i) (r j)) ↔ F i j) :
    2^n ≤ (Fintype.card D)^2 * (Fintype.card V)^2 := by
  let f := fun i => (l i, r i, a i (l i) (r i), b i (l i) (r i))
  have cross (i j) (h : f i = f j) : ¬ F i j := by
    have hl : l i = l j := congrArg Prod.fst h
    have hr : r i = r j := congrArg (fun y => y.2.1) h
    have hb : b i (l i) (r i) = b j (l j) (r j) := congrArg (fun y => y.2.2.2) h
    have hh : b j (l i) (r j) = b i (l i) (r i) := by rw [← hb.symm,hl]
    rw [← he,hh,← hr,he]
    exact hdiag i
  have hi : Function.Injective f := fun i j h => hcross i j (cross i j h) (cross j i h.symm)
  simpa [DisjointCounts.card_bits, Fintype.card_prod,pow_two,mul_comm,mul_assoc,mul_left_comm]
    using Fintype.card_le_of_injective f hi

theorem diagonal (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (A : Layer N H m T) (readout : ℕ → Prop)
    (hb : ∀ a b, fits p A (assemble S l r a b))
    (F : Bits n → Bits n → Prop)
    (hdiag : ∀ i, ¬ F i i) (hcross : ∀ i j, ¬ F i j → ¬ F j i → i = j)
    (hs : ∀ a b, readout (A.out (result A (assemble S l r a b))) ↔ F a b) :
    n ≤ 2*H*(m+1)*(p + Nat.clog 2 N + 2) := by
  let dl := fun a h => send p S (l a) (E A h)
  let dr := fun b h => send p Sᶜ (r b) (E A h)
  let sl := fun a (u v : Fin H → Word N p) h k =>
    send p S (l a) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let sr := fun b (u v : Fin H → Word N p) h k =>
    send p Sᶜ (r b) (U A h k (join (N:=N) (p:=p) (u h) (v h)))
  let read := fun (u v : Fin H → Fin m → Word N p) h k =>
    ((join (N:=N) (p:=p) (u h k) (v h k) : ℤ) : ℝ) / A.R^192
  let ans := fun (_ _ : Fin H → Word N p) u v => readout (A.out (read u v))
  have sim (a b : Bits n) :
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
        F a b := by
    have d (h : Fin H) : join (N:=N) (p:=p) (dl a h) (dr b h) = sumE A (assemble S l r a b) h :=
      split S l r a b (E A h) ((hb a b).1 h)
    have he : read (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) =
        result A (assemble S l r a b) := by
      funext h k
      simp only [read,sl,sr,d]
      rw [split S l r a b _ ((hb a b).2 h k)]
      exact (head_eq _ _ _).symm
    change readout (A.out (read _ _)) ↔ _
    rw [he]
    exact hs _ _
  have hcard := fool dl dr sl sr ans F hdiag hcross sim
  simp only [Fintype.card_fun,Word,Fintype.card_fin] at hcard
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  refine hcard.trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  congr 1
  ring

theorem lower (S : Finset (Fin N)) (l r : Bits n → Fin N → T)
    (A : Layer N H m T) (readout : ℕ → Prop)
    (hb : ∀ a b, fits p A (assemble S l r a b))
    (hs : ∀ a b, readout (A.out (result A (assemble S l r a b))) ↔ meets a b) :
    n ≤ 2*H*(m+1)*(p + Nat.clog 2 N + 2) := by
  let neg := fun b : Bits n => fun i => !(b i)
  refine diagonal S l (r ∘ neg) A readout (fun a b => hb a (neg b))
    (fun a b => meets a (neg b)) ?_ ?_ (fun a b => hs a (neg b))
  · rintro i ⟨j,hj,hj'⟩
    simp [neg,hj] at hj'
  · intro a b h k
    funext i
    cases ha : a i <;> cases hb : b i
    · rfl
    · exact False.elim (k ⟨i,hb,by simp [neg,ha]⟩)
    · exact False.elim (h ⟨i,ha,by simp [neg,hb]⟩)
    · rfl

end GridVisible
