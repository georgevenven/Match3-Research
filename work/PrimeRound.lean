import PrimeBridge

/-!
Explicit finite queries. All three integer targets are processed in
parallel. A round's only global operation outside its oracle calls is
to sum an array of integer counts over the rows. All query symbols are
computed from one input symbol and the common three-modulus state.
-/
noncomputable section
namespace PrimeRound
open Finset CountOracle TaggedOracle PrimePool CountGreedy
variable {N C R : ℕ}

abbrev Stage := Fin 3 → ℕ
abbrev Early (R : ℕ) := Fin 3 × Fin (R+1) × Fin 3
abbrev Late (S : ℕ) := Fin 3 × Fin (S+1) × Fin (S+1) × Fin (S+1) × Fin 10 × Fin 3

def early (C M : ℕ) (a : Stage) (q : Early R) (x : ℕ) : ℕ :=
  CubicTags.encode C (a q.1 * q.2.1.val) (q.1.val*M) q.2.2.val 0 x 0

def late (C M : ℕ) (a : Stage) (q : Late R) (x : ℕ) : ℕ :=
  let (w,p,u,v,h,c) := q
  CubicTags.encode C (a w) (w.val*M) c.val h.val x (code u.val v.val (x%p.val))

theorem valid (hc : 0 < C) (M : ℕ) (a : Stage) (x : ℕ) :
    (∀ q : Early R, early C M a q x < C) ∧ (∀ q : Late R, late C M a q x < C) := by
  exact ⟨fun _ => Nat.mod_lt _ hc,fun _ => Nat.mod_lt _ hc⟩

def earlyScore (y : Early R → Fin N → ℕ) (w : Fin 3) (p : ℕ) :=
  if hp : p ≤ R then ∑ i, ∑ c, y (w,⟨p,Nat.lt_succ_of_le hp⟩,c) i else 0

def update (a : Stage) (y : Early R → Fin N → ℕ) : Stage :=
  fun w => a w * pick (pool R) (earlyScore y w)

def batch {I : Type} (O : Oracle N) (x : Fin N → ℕ) (q : I → ℕ → ℕ) : I → Fin N → ℕ :=
  fun u => O (fun j => q u (x j))

def loop (O : Oracle N) (C M R : ℕ) (x : Fin N → ℕ) : ℕ → Stage
  | 0 => fun _ => 1
  | d+1 =>
    let a := loop O C M R x d
    update a (batch O x (early (R:=R) C M a))

theorem index {p : ℕ} (hp : p ∈ pool R) : p ≤ R :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)

theorem loop_eq (O : Oracle N) (C M R : ℕ) (x : Fin N → ℕ) (s : ℕ) (w : Fin 3) :
    loop O C M R x s w = CountGreedy.run O C (pool R) x (w.val*M) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let a := loop O C M R x s
    have he : pick (pool R) (earlyScore (batch O x (early (R:=R) C M a)) w) =
        pick (pool R) (score O C (a w) (w.val*M) x) := by
      apply pick_congr
      intro p hp
      rw [earlyScore,dif_pos (index hp)]
      rfl
    rw [loop,CountGreedy.run,advance]
    change a w * pick (pool R) (earlyScore (batch O x (early (R:=R) C M a)) w) = _
    rw [he,← ih]

def localEntry (M x : ℕ) (y : Late R → ℕ) (w : Fin 3) (p : ℕ) (z : ℕ × ℕ) :=
  let h := code z.1 z.2 (x%p) + target z.1 z.2
  if (x+z.1+z.2)%p = (w.val*M)%p then
    if hp : p ≤ R then
      if hu : z.1 ≤ R then
        if hv : z.2 ≤ R then
          if hh : h < 10 then ∑ c, y (w,⟨p,Nat.lt_succ_of_le hp⟩,⟨z.1,Nat.lt_succ_of_le hu⟩,⟨z.2,Nat.lt_succ_of_le hv⟩,⟨h,hh⟩,c)
          else 0
        else 0
      else 0
    else 0
  else 0

def localCount (M x : ℕ) (y : Late R → ℕ) (w : Fin 3) (p : ℕ) :=
  ∑ z ∈ pairs p, localEntry M x y w p z

def localMin (M x : ℕ) (y : Late R → ℕ) (w : Fin 3) :=
  let f := localCount M x y w
  f (pick (pool R) f)

def readout (M x : ℕ) (y : Late R → ℕ) := ∑ w, localMin M x y w

theorem local_eq (O : Oracle N) (C M : ℕ) (a : Stage) (x : Fin N → ℕ) (i : Fin N)
    (w : Fin 3) (p : ℕ) (hp : p ∈ pool R) :
    localCount M (x i) (fun z => batch O x (late (R:=R) C M a) z i) w p =
    refineCount O C (a w) (w.val*M) p x i := by
  apply sum_congr rfl
  intro z hz
  have h₀ := index hp
  have hu := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).1
  have hv := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
  have hh : code z.1 z.2 (x i%p) + target z.1 z.2 < 10 := by
    have := code_bound z.1 z.2 (x i%p); unfold target; split <;> omega
  simp only [localEntry,h₀,hu.le.trans h₀,hv.le.trans h₀,hh,↓reduceDIte,entry]
  rfl

theorem minimum_eq (O : Oracle N) (C M : ℕ) (a : Stage) (x : Fin N → ℕ) (i : Fin N)
    (w : Fin 3) (hQ : (pool R).Nonempty) :
    localMin M (x i) (fun z => batch O x (late (R:=R) C M a) z i) w =
    PrimeBridge.finish O C (a w) (pool R) x (w.val*M) i := by
  let f := localCount M (x i) (fun z => batch O x (late (R:=R) C M a) z i) w
  let g := fun p => refineCount O C (a w) (w.val*M) p x i
  have he : ∀ p ∈ pool R, f p = g p := local_eq O C M a x i w
  change f (pick (pool R) f) = g (pick (pool R) g)
  rw [pick_congr he,he _ (best hQ g).1]

def algorithm (O : Oracle N) (C M R S s : ℕ) : Oracle N :=
  fun x =>
    let a := loop O C M R x s
    let y := batch O x (late (R:=S) C M a)
    fun i => readout M (x i) (fun z => y z i)

theorem algorithm_eq (O : Oracle N) (C M R S s : ℕ) (hQ : (pool S).Nonempty) :
    algorithm O C M R S s = PrimeBridge.transfer O C M (pool R) (pool S) s := by
  funext x i
  unfold algorithm readout PrimeBridge.transfer
  apply sum_congr rfl
  intro w _
  rw [minimum_eq _ _ _ _ _ _ _ hQ,loop_eq]
  rfl

theorem count (R S s : ℕ) :
    s * Fintype.card (Early R) + Fintype.card (Late S) = s * (9*(R+1)) + 90*(S+1)^3 := by
  simp only [Early,Late,Fintype.card_prod,Fintype.card_fin]
  ring

end PrimeRound
