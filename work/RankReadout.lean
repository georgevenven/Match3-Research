import RankFourier

/-! Inverse transform and the row-local offset factors. -/
noncomputable section
namespace RankReadout
open Finset Grid FourierLayer RankCenter RankPacking RankFourier Multiplicity
variable {N B M L : ℕ} [NeZero M] [NeZero N] {R : ℝ}

def back (mode : Mode) (R : ℝ) (L : ℕ) (x : Fin N → ℕ) (sq : Bool)
    (z : Fin N → ZMod M) (u : ZMod M) (c : Fin B) :=
  AnchorBank.run mode R L u (fun j => ((row x j).info.address : ZMod M))
    (ref ∘ row x) (pending mode R L x sq z c)

def ideal (x : Fin N → ℕ) (sq : Bool) (z : Fin N → ZMod M) (u : ZMod M) (c : Fin B) :=
  Transforms.exact u (fun j => ((row x j).info.address : ZMod M))
    (fun j => alloc (poly sq z) c (row x j))

theorem backward (mode : Mode) (h : Fits N M L B R) (x : Fin N → ℕ) (sq : Bool)
    (z : Fin N → ZMod M) (hz : ∀ i, x i = center x → z i = 0) (u : ZMod M) (c : Fin B) :
    ‖back mode R L x sq z u c - ideal x sq z u c‖ ≤ 2/R^4 := by
  have he (i) (hi : x i = center x) : ((row x i).info.address : ZMod M) = 0 := by
    change ((BlockIndex.rank (support x) (x i) : ℕ) : ZMod M) = 0
    rw [hi,(member x).2,Nat.cast_zero]
  exact (bank mode h u (reference x _ he) _ _ _ _
    (fun j => (payload mode h x sq z hz c j).2) le_rfl
    (fun j => (payload mode h x sq z hz c j).1)).trans (RankMargins.backward (four h) (rows h))

omit [NeZero N] in
theorem size (h : Fits N M L B R) (x : Fin N → ℕ) (sq : Bool) (z : Fin N → ZMod M)
    (u : ZMod M) (c : Fin B) : ‖ideal x sq z u c‖ ≤ R^3 := by
  unfold ideal Transforms.exact
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => R^2) (fun j _ => ?_)).trans ?_)
  · rw [norm_mul,Match3.character_norm,one_mul]
    exact allocated h x sq z c j
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (rows h) (sq_nonneg _)).trans_eq (by ring)

def finish (R : ℝ) (D : ℕ) (u : ZMod M) (y : Fin B → ℂ) : ℂ :=
  qc R ((∑ c, qc R (wave u (c.val * D)) * y c) / (M:ℂ))

def run (mode : Mode) (R : ℝ) (L B : ℕ) (x : Fin N → ℕ) (sq : Bool)
    (z : Fin N → ZMod M) (u : ZMod M) :=
  finish (B:=B) R #(support x) u (back mode R L x sq z u)

theorem close (mode : Mode) (h : Fits N M L B R) (x : Fin N → ℕ)
    (hm : M ≤ B * #(support x)) (sq : Bool)
    (z : Fin N → ZMod M) (hz : ∀ i, x i = center x → z i = 0) (u : ZMod M) :
    ‖run mode R L B x sq z u - Match3.readout (poly sq z) u‖ < 1/2 := by
  have hr := four h
  have hb : (B:ℝ) ≤ R := by rw [h.rate]; exact_mod_cast h.slots
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  rw [run,finish,← RankPacking.read x hm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (lt_of_le_of_lt (add_le_add (RankMargins.tick hr _) ?_)
      (RankMargins.final hr hm' hb (Nat.cast_nonneg _)))
  rw [← sub_div,norm_div,Complex.norm_natCast,← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 5/R^4) (fun c _ => ?_)).trans (by simp))
  exact RankMargins.modulate hr (size h x sq z u c) (backward mode h x sq z hz u c)
    (RankPacking.unit u (c.val * #(support x)))

theorem recover (mode : Mode) (h : Fits N M L B R) (x : Fin N → ℕ)
    (hm : M ≤ B * #(support x)) (sq : Bool)
    (z : Fin N → ZMod M) (hz : ∀ i, x i = center x → z i = 0) (u : ZMod M)
    (k : ℕ) (hk : Match3.readout (poly sq z) u = (k:ℂ)) :
    MeanOps.nearest (run mode R L B x sq z u).re = k := by
  have he := close mode h x hm sq z hz u
  rw [hk] at he
  apply MeanOps.recover
  simpa using (Complex.abs_re_le_norm _).trans_lt he

end RankReadout
