import Encoding
import Transcript
import Message

/-!
Separation for the exact same grid-rounded heads used by the construction.
The target address and token are fixed, so its score and each value can be
arbitrary functions of a source address and token. Even allowing the decoder
to see every head separately, an exact single-layer solver needs a long
transcript. The bounded words are the scaled, individual exponential
masses and weighted summands. Accumulation itself need not be rounded.
-/
noncomputable section
namespace OneLayer
open Finset Encoding Message Grid

abbrev Word (N p : ℕ) := Fin (2^(p + Nat.clog 2 N + 2))
abbrev Arg (N : ℕ) := Fin (half N) → Bool
abbrev Token (N : ℕ) := ZMod (2*N)
abbrev Local (N : ℕ) := Fin N → Token N → ℤ

variable {N p H m : ℕ}

def xs (N : ℕ) (a b : Arg N) (j : Fin N) : Token N := encode N a b j

def sendL (p : ℕ) (a : Arg N) (f : Local N) : Word N p :=
  pack N p (∑ j : Fin N with j.val ≤ half N, f j (left N a j))

def sendR (p : ℕ) (b : Arg N) (f : Local N) : Word N p :=
  pack N p (∑ j : Fin N with ¬ j.val ≤ half N, f j (right N b j))

def join (l r : Word N p) : ℤ := unpack N p l + unpack N p r

theorem split (a b : Arg N) (f : Local N) (hb : ∀ j, |f j (xs N a b j)| ≤ (2:ℤ)^p) :
    join (N:=N) (p:=p) (sendL p a f) (sendR p b f) = ∑ j, f j (xs N a b j) := by
  unfold join sendL sendR
  rw [unpack_sum, unpack_sum]
  · rw [← sum_filter_add_sum_filter_not univ (fun j : Fin N => j.val ≤ half N)
        (fun j => f j (xs N a b j))]
    congr 1
    · exact sum_congr rfl (fun j hj => by simp [xs, encode, (mem_filter.mp hj).2])
    · exact sum_congr rfl (fun j hj => by simp [xs, encode, (mem_filter.mp hj).2])
  · intro j hj
    simpa [xs, encode, (mem_filter.mp hj).2] using hb j
  · intro j hj
    simpa [xs, encode, (mem_filter.mp hj).2] using hb j

/-- An integer exponential weight measured in grid units. -/
def mass (R t : ℝ) : ℤ := ⌊Real.exp t * R^192⌋

/-- One contribution to the output, given the total mass in grid units. -/
def term (R t v : ℝ) (d : ℤ) : ℤ :=
  ⌊q R (q R (Real.exp t) / ((d:ℝ) / R^192)) * v * R^192⌋

theorem head_eq (R : ℝ) (t v : Fin N → ℝ) :
    FullHead.head R t v =
      ((∑ j, term R (t j) (v j) (∑ k, mass R (t k)) : ℤ) : ℝ) / R^192 := by
  unfold FullHead.head term mass
  simp only [Int.cast_sum, sum_div, q]

abbrev Scores (N H : ℕ) := Fin H → Fin N → Token N → ℝ
abbrev Values (N H m : ℕ) := Fin H → Fin m → Fin N → Token N → ℝ

def E (R : ℝ) (t : Scores N H) (h : Fin H) : Local N :=
  fun j a => mass R (t h j a)

def U (R : ℝ) (t : Scores N H) (v : Values N H m) (h : Fin H) (k : Fin m)
    (d : ℤ) : Local N := fun j a => term R (t h j a) (v h k j a) d

def denom (R : ℝ) (t : Scores N H) (x : Fin N → Token N) (h : Fin H) : ℤ :=
  ∑ j, E R t h j (x j)

def result (R : ℝ) (t : Scores N H) (v : Values N H m) (x : Fin N → Token N)
    (h : Fin H) (k : Fin m) : ℝ :=
  FullHead.head R (fun j => t h j (x j)) (fun j => v h k j (x j))

/-- A word bound must hold only on true inputs with the given target.
The value functions and score functions may depend on position. -/
theorem lower [NeZero N] (hN : 3 ≤ N) (R : ℝ) (t : Scores N H) (v : Values N H m)
    (out : (Fin H → Fin m → ℝ) → Prop)
    (massBound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h j,
      |E R t h j (x j)| ≤ (2:ℤ)^p)
    (termBound : ∀ x : Fin N → Token N, x 0 = 1 → ∀ h k j,
      |U R t v h k (denom R t x h) j (x j)| ≤ (2:ℤ)^p)
    (solves : ∀ x : Fin N → Token N, x 0 = 1 →
      (out (result R t v x) ↔ ∃ j k, x 0 + x j + x k = 0)) :
    half N ≤ 2 * H * (m+1) * (p + Nat.clog 2 N + 2) := by
  let dl := fun (a : Arg N) h => sendL p a (E R t h)
  let dr := fun (b : Arg N) h => sendR p b (E R t h)
  let sl := fun (a : Arg N) (l r : Fin H → Word N p) (h : Fin H) (k : Fin m) =>
    sendL p a (U R t v h k (join (N:=N) (p:=p) (l h) (r h)))
  let sr := fun (b : Arg N) (l r : Fin H → Word N p) (h : Fin H) (k : Fin m) =>
    sendR p b (U R t v h k (join (N:=N) (p:=p) (l h) (r h)))
  let read := fun (l r : Fin H → Fin m → Word N p) h k =>
    ((join (N:=N) (p:=p) (l h k) (r h k) : ℤ) : ℝ) / R^192
  let ans := fun (_ _ : Fin H → Word N p) l r => out (read l r)
  have sim (a b : Arg N) :
      ans (dl a) (dr b) (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) ↔
      Transcript.intersects a b := by
    have ht : xs N a b 0 = 1 := by simp [xs, target]
    have d (h : Fin H) : join (N:=N) (p:=p) (dl a h) (dr b h) = denom R t (xs N a b) h :=
      split a b (E R t h) (massBound _ ht h)
    have recovers : read (sl a (dl a) (dr b)) (sr b (dl a) (dr b)) =
        result R t v (xs N a b) := by
      funext h k
      simp only [read, sl, sr, d]
      rw [split a b _ (termBound _ ht h k)]
      exact (head_eq R _ _).symm
    change out (read _ _) ↔ _
    rw [recovers, solves _ ht]
    exact Encoding.correct hN a b
  have hcard := Transcript.bound dl dr sl sr ans sim
  simp only [Fintype.card_fun, Word, Fintype.card_fin] at hcard
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  refine hcard.trans_eq ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

end OneLayer
