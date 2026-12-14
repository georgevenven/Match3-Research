import MomentTheorem

/-! Several transforms with the same low addresses, but arbitrarily
different measurements of the symbols. The number of score heads
is independent of the number of measurement families. -/
noncomputable section
namespace PowerBatch
open FourierLayer Balanced ChannelNetwork ChannelIdentity WeightedEngine

variable {N M L T p : ℕ} {A : Type} [Fintype A] [DecidableEq A]

def blend (L : ℕ) (w : Coeff T) (_ : Meta (A × Ch T)) (r : ZMod M)
    (f : A × Ch T → ℂ) (a : A × Ch T) :=
  combine L w (fun _ => 0) r (fun u => f (a.1,u)) a.2

def run [NeZero N] (mode : Mode) (g : Groups N) (L p : ℕ) (a₀ : A) (q : ℕ → ZMod M)
    (w : Coeff T) (pos : Fin N → Fin N) (x : Fin N → ℕ)
    (b : Fin N → ZMod M) (y : A → Fin N → ℕ) :=
  network mode g L 1 (a₀,none) (fun t => q (t (a₀,none))) (blend L w) pos
    (fun j _ => x j) b (fun j t => payload p T (y t.1 j) t.2)

theorem same [NeZero N] {B : Type} [Fintype B] [DecidableEq B]
    (mode : Mode) (g : Groups N) (L : ℕ) (a₀ a : A) (b₀ b : B) (i : Fin N)
    (Q : Meta A → ZMod M) (Q' : Meta B → ZMod M)
    (X : Fin N → Meta A) (Y : Fin N → Meta B)
    (P : ZMod M → A → ℂ) (P' : ZMod M → B → ℂ)
    (he : ∀ j, X j a = Y j b) (hq : ∀ j, Q (X j) = Q' (Y j))
    (hp : ∀ j, P j a = P' j b) :
    pass mode g L a₀ (ports 1 Q X P) i a =
      pass mode g L b₀ (ports 1 Q' Y P') i b := by
  have hu : (fun j => ports 1 Q X P j a) = fun j => ports 1 Q' Y P' j b := by
    funext j
    simp only [ports,he,hq,hp]
  have hx := ChannelLayer.realize mode g L a₀ (fun t j => ports 1 Q X P j t)
    (fun _ _ => ⟨rfl,rfl,rfl⟩) i a
  have hy := ChannelLayer.realize mode g L b₀ (fun t j => ports 1 Q' Y P' j t)
    (fun _ _ => ⟨rfl,rfl,rfl⟩) i b
  rw [hu] at hx
  exact hx.trans hy.symm


theorem slice_id [NeZero N] [NeZero M] [NeZero p] (mode : Mode) (g : Groups N)
    (s : Size N M T p L) (a₀ : A) (q : ℕ → ZMod M) (w : Coeff T)
    (x : Fin N → ℕ) (hx : ∀ j, x j ≤ 2^L)
    (b : Fin N → ZMod M) (y : A → Fin N → ℕ) (i : Fin N) (a : A) (u : Ch T) :
    run mode g L p a₀ q w id x b y i (a,u) =
      WeightedEngine.run mode g L p q w id x b (y a) i u := by
  have hr := HeadError.four_le_two_pow s.large
  have hp : (p:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast s.prime_le
  have hv (j : Fin N) (t : A × Ch T) :
      ‖payload p T (y t.1 j) t.2‖ ≤ 4*((2:ℝ)^L)^2 :=
    (payload_le _ _).trans (by nlinarith)
  let v := fun j (t : A × Ch T) => payload p T (y t.1 j) t.2
  let z := fun j => payload p T (y a j)
  let Q := fun t : Meta (A × Ch T) => q (t (a₀,none))
  let q' := fun t : Meta (Ch T) => q (t none)
  let W := blend (M:=M) (A:=A) L w (fun _ => 0)
  let W' := combine (M:=M) L w (fun _ => 0)
  have hl := middle mode g s.large s.rows 1 (a₀,none) Q (blend L w) (fun j _ => x j)
    b v (fun j _ => hx j) hv W (fun _ => rfl)
  have hs := middle mode g s.large s.rows 1 none q' (combine L w) (fun j _ => x j)
    b z (fun j _ => hx j) (fun j t => hv j (a,t)) W' (fun _ => rfl)
  unfold run WeightedEngine.run network
  dsimp only [Q,q',v,z,id_eq] at hl hs ⊢
  rw [hl,hs]
  refine same _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun j => rfl) (fun j => rfl) ?_
  intro r
  rfl

theorem slice [NeZero N] [NeZero M] [NeZero p] (mode : Mode) (g : Groups N)
    (s : Size N M T p L) (a₀ : A) (q : ℕ → ZMod M) (w : Coeff T)
    (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j ≤ 2^L)
    (b : Fin N → ZMod M) (y : A → Fin N → ℕ) (i : Fin N) (a : A) (u : Ch T) :
    run mode g L p a₀ q w pos x b y i (a,u) =
      WeightedEngine.run mode g L p q w pos x b (y a) i u := by
  let e := Equiv.ofBijective pos hp
  have hi : pos ∘ e.symm = id := funext fun j => e.apply_symm_apply j
  have h := slice_id mode g s a₀ q w (x ∘ e.symm) (fun j => hx _)
    (b ∘ e.symm) (fun t => y t ∘ e.symm) (e i) a u
  have h1 := reindex mode g L 1 (a₀,none) (fun t => q (t (a₀,none))) (blend L w) pos
    (fun j _ => x j) b (fun j t => payload p T (y t.1 j) t.2) e.symm (e i)
  have h2 := reindex mode g L 1 none (fun t => q (t none)) (combine L w) pos
    (fun j _ => x j) b (fun j => payload p T (y a j)) e.symm (e i)
  rw [hi,e.symm_apply_apply] at h1 h2
  exact (congrFun h1 (a,u)).symm.trans (h.trans (congrFun h2 u))

end PowerBatch
