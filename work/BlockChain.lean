import BlockIndex

/-!
All triples of block indices are partitioned along diagonals in the
direction (1,1,1). Each starts on one of three faces. The processor
takes the first offset with a sufficiently large endpoint sum. Any
genuine witness necessarily occurs at precisely that offset.
-/
noncomputable section
namespace BlockChain
open Finset Multiplicity BlockIndex BlockShape
variable {N M G : ℕ}

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def face (f : Fin 3) (u v : ℕ) : Triple :=
  if f = 0 then ⟨0,u,v⟩ else if f = 1 then ⟨u,0,v⟩ else ⟨u,v,0⟩

def advance (q : Triple) (t : ℕ) : Triple := ⟨q.a+t,q.b+t,q.c+t⟩

def valid (G : ℕ) (q : Triple) := q.a < G ∧ q.b < G ∧ q.c < G

def total (E : ℕ → ℕ) (q : Triple) := E q.a + E q.b + E q.c

def pool (G : ℕ) (E : ℕ → ℕ) (q : Triple) (s : ℕ) :=
  (range G).filter (fun t => (advance q t).a < G ∧
    (advance q t).b < G ∧ (advance q t).c < G ∧ s ≤ total E (advance q t))

def locate (G : ℕ) (E : ℕ → ℕ) (q : Triple) (s : ℕ) : Triple :=
  let T := pool G E q s
  if h : T.Nonempty then advance q (T.min' h) else ⟨0,0,0⟩

abbrev Lane := Fin 3 × Fin 3

def job (G M : ℕ) (E : ℕ → ℕ) (r : ℕ) (l : Lane) : Triple :=
  locate G E (face l.1 (r/G) (r%G)) (l.2.val*M)

theorem pool_iff (E : ℕ → ℕ) (q : Triple) (s t : ℕ) :
    t ∈ pool G E q s ↔ t < G ∧ valid G (advance q t) ∧ s ≤ total E (advance q t) := by
  simp [pool,valid,and_assoc]

theorem locate_valid (hg : 0 < G) (E : ℕ → ℕ) (q : Triple) (s : ℕ) :
    valid G (locate G E q s) := by
  unfold locate
  dsimp only
  split
  · rename_i h
    exact ((pool_iff _ _ _ _).mp (min'_mem _ h)).2.1
  · exact ⟨hg,hg,hg⟩

theorem origin (a b c : ℕ) (ha : a < G) (hb : b < G) (hc : c < G) :
    ∃ (f : Fin 3) (u v t : ℕ), u < G ∧ v < G ∧ t < G ∧
      advance (face f u v) t = ⟨a,b,c⟩ := by
  by_cases h : a ≤ b ∧ a ≤ c
  · exact ⟨0,b-a,c-a,a,by omega,by omega,ha,by simp [face,advance,h.1,h.2]⟩
  by_cases h' : b ≤ a ∧ b ≤ c
  · exact ⟨1,a-b,c-b,b,by omega,by omega,hb,by simp [face,advance,h'.1,h'.2]⟩
  refine ⟨2,a-c,b-c,c,by omega,by omega,hc,?_⟩
  simp [face,advance,show c ≤ a by omega,show c ≤ b by omega,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

theorem found {S : Finset ℕ} {a b c t : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (q : Triple) (ht : t < groups #S)
    (he : advance q t = ⟨group S a,group S b,group S c⟩) :
    locate (groups #S) (endpoint S) q (a+b+c) = ⟨group S a,group S b,group S c⟩ := by
  let T := pool (groups #S) (endpoint S) q (a+b+c)
  have hin : t ∈ T := by
    unfold T
    rw [pool_iff,he]
    exact ⟨ht,⟨in_group ha,in_group hb,in_group hc⟩,
      Nat.add_le_add (Nat.add_le_add (cap ha) (cap hb)) (cap hc)⟩
  have hn : T.Nonempty := ⟨t,hin⟩
  have hl (y : ℕ) (hy : y ∈ T) : t ≤ y := by
    by_contra! h
    have hu := ((pool_iff _ _ _ _).mp hy).2.2
    have he' := he
    simp only [advance,Triple.mk.injEq] at he'
    have h₁ := above ha (g:=q.a+y) (by omega)
    have h₂ := above hb (g:=q.b+y) (by omega)
    have h₃ := above hc (g:=q.c+y) (by omega)
    simp only [total,advance] at hu
    omega
  have hm : T.min' hn = t := le_antisymm (min'_le _ _ hin) (le_min' _ _ _ hl)
  change (if h : T.Nonempty then advance q (T.min' h) else ⟨0,0,0⟩) = _
  rw [dif_pos hn,hm,he]

theorem processor (x : Fin N → ℕ) {u v : ℕ}
    (hu : u < groups #(support x)) (hv : v < groups #(support x)) :
    ∃ i : Fin N, rank (support x) (x i) / groups #(support x) = u ∧
      rank (support x) (x i) % groups #(support x) = v := by
  let G := groups #(support x)
  have hg : 0 < G := Nat.zero_lt_of_lt hu
  have hr : G*u+v < #(support x) :=
    calc
      _ < G*u+G := Nat.add_lt_add_left hv _
      _ = G*(u+1) := (Nat.mul_succ _ _).symm
      _ ≤ G*G := Nat.mul_le_mul_left G hu
      _ ≤ _ := Nat.sqrt_le _
  obtain ⟨i,hi⟩ := exists_processor x hr
  refine ⟨i,?_⟩
  change rank _ _ / G = u ∧ rank _ _ % G = v
  rw [hi,Nat.mul_add_div hg,Nat.div_eq_of_lt hv,Nat.mul_add_mod,Nat.mod_eq_of_lt hv]
  simp

theorem schedule (x : Fin N → ℕ) (hx : ∀ i, x i < M)
    (i j k : Fin N) (hs : (x i+x j+x k)%M = 0) :
    ∃ (p : Fin N) (l : Lane), job (groups #(support x)) M (endpoint (support x))
      (rank (support x) (x p)) l =
      ⟨group (support x) (x i),group (support x) (x j),group (support x) (x k)⟩ := by
  obtain ⟨w,hw⟩ := (Nat.dvd_iff_mod_eq_zero.mpr hs)
  have hw' : w < 3 := by
    have hlt : M*w < M*3 := by have := hx i; have := hx j; have := hx k; omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨f,u,v,t,hu,hv,ht,he⟩ := origin _ _ _ (in_group (BlockIndex.mem x i))
    (in_group (BlockIndex.mem x j)) (in_group (BlockIndex.mem x k))
  obtain ⟨p,hp,hq⟩ := processor x hu hv
  refine ⟨p,(f,⟨w,hw'⟩),?_⟩
  unfold job
  dsimp only
  rw [hp,hq,Nat.mul_comm w,← hw]
  exact found (BlockIndex.mem x i) (BlockIndex.mem x j) (BlockIndex.mem x k) _ ht he

end BlockChain
