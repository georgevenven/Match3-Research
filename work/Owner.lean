import BlockChain

/-!
Tie breaking for the diagonal schedule. If several block indices are
minimal, choose the first. The wrap is fixed by the actual integer sum.
-/
noncomputable section
namespace Owner
open Finset BlockChain BlockShape BlockIndex
variable {G M D : ℕ}

def code (q : Triple) : Fin 3 × ℕ × ℕ :=
  if q.a ≤ q.b ∧ q.a ≤ q.c then (0,q.b-q.a,q.c-q.a)
  else if q.b ≤ q.a ∧ q.b ≤ q.c then (1,q.a-q.b,q.c-q.b)
  else (2,q.a-q.c,q.b-q.c)

def shift (q : Triple) := min q.a (min q.b q.c)

theorem normalize (q : Triple) (h : valid G q) :
    let (f,u,v) := code q
    u < G ∧ v < G ∧ shift q < G ∧ advance (face f u v) (shift q) = q := by
  rcases q with ⟨a,b,c⟩
  simp only [valid] at h
  simp only [code,shift]
  split
  · simp only [face,if_true,advance,Triple.mk.injEq]
    omega
  split
  · simp only [face,show (1:Fin 3) ≠ 0 by decide,if_false,if_true,advance,Triple.mk.injEq]
    omega
  simp only [face,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
    if_false,advance,Triple.mk.injEq]
  omega

def key (G M : ℕ) (q : Triple) (z : ℕ) : ℕ × Lane :=
  let (f,u,v) := code q
  (G*u+v, f, ⟨(z/M)%3,Nat.mod_lt _ (by decide)⟩)

theorem identifies {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha' : a < M) (hb' : b < M) (hc' : c < M) (hs : (a+b+c)%M = 0) :
    let G := groups #S
    let q := (⟨group S a,group S b,group S c⟩ : Triple)
    let k := key G M q (a+b+c)
    k.1 < #S ∧ job G M (endpoint S) k.1 k.2 = q := by
  let G := groups #S
  let q := (⟨group S a,group S b,group S c⟩ : Triple)
  have hn := normalize q (G:=G) ⟨in_group ha,in_group hb,in_group hc⟩
  obtain ⟨f,u,v,he⟩ : ∃ f u v, code q = (f,u,v) := ⟨_,_,_,rfl⟩
  rw [he] at hn
  obtain ⟨hu,hv,ht,hq⟩ := hn
  have hg : 0 < G := Nat.zero_lt_of_lt hu
  have hr : G*u+v < #S :=
    calc
      _ < G*u+G := Nat.add_lt_add_left hv _
      _ = G*(u+1) := (Nat.mul_succ _ _).symm
      _ ≤ G*G := Nat.mul_le_mul_left G hu
      _ ≤ _ := Nat.sqrt_le _
  have hw : (a+b+c)/M < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega)
  have hs' : (a+b+c)/M * M = a+b+c := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hs)
  change (key G M q (a+b+c)).1 < #S ∧
    job G M (endpoint S) (key G M q (a+b+c)).1 (key G M q (a+b+c)).2 = q
  simp only [key,he,job,Nat.mul_add_div hg,Nat.div_eq_of_lt hv,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hw,hs']
  exact ⟨hr,found ha hb hc _ ht hq⟩

end Owner
