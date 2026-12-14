import PosFree

/-!
B8 referee lemma: a position-free network cannot separate two rows that
hold equal inputs.  This holds for every primitive `P`, every list of
blocks and every row map `act`; nothing about softmax is used.
Consequences: no index roots, index parity, designated anchor rows,
hypercube partners or "first physical copy" deduplication.
-/
noncomputable section
namespace CloneRows
open PosFree

variable {F H : Type} [Fintype F] [Fintype H] {n : ℕ}

theorem raw_congr (P : Primitive) (A : Block F H) (X : Fin n → Row F) {a b : Fin n}
    (h : X a = X b) : raw P A X a = raw P A X b := by
  funext o
  simp only [raw, coord, h]

theorem step_congr (P : Primitive) (A : Block F H) (X : Fin n → Row F) {a b : Fin n}
    (h : X a = X b) : step P A X a = step P A X b := by
  simp only [step, raw_congr P A X h]

theorem run_congr (P : Primitive) (As : List (Block F H)) :
    ∀ (X : Fin n → Row F) {a b : Fin n}, X a = X b → run P As X a = run P As X b := by
  induction As with
  | nil => intro X a b h; simpa [run] using h
  | cons A rest ih =>
    intro X a b h
    simp only [run]
    exact ih _ (step_congr P A X h)

/-- Equal input symbols give equal outputs at every depth. -/
theorem output_congr (P : Primitive) (T : Model F H) (x : Fin n → ℕ) {a b : Fin n}
    (h : x a = x b) : output P T x a = output P T x b := by
  unfold output
  rw [run_congr P T.blocks (T.embed ∘ x) (a := a) (b := b) (by simp [Function.comp, h])]

end CloneRows
