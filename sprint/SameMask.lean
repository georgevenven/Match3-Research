import TaggedOracle

/-!
A pointwise relabeling and a row-local decoder for a one-partner mask.
Each input to the Boolean oracle has the original length and modulus.
The predicate f may even vary among copies of a value.
-/
noncomputable section
namespace SameMask
open TaggedOracle
variable {N M : ℕ}

abbrev Boolean (N : ℕ) := (Fin N → ℕ) → Fin N → Prop

def Hit (M : ℕ) (x : Fin N → ℕ) (i j k : Fin N) :=
  (x i + x j + x k) % M = 0

def Correct (M : ℕ) (O : Boolean N) : Prop :=
  ∀ x : Fin N → ℕ, (∀ i, x i < M) → ∀ i, O x i ↔ ∃ j k, Hit M x i j k

def Mask (M : ℕ) (x : Fin N → ℕ) (f : Fin N → Bool) (i : Fin N) :=
  ∃ j k, f j = true ∧ Hit M x i j k

def label (b x : ℕ) (f : Bool) := 2*(x/b) + f.toNat

def flag (b u v x : ℕ) (f : Bool) := code u v (label b x f)

def head (M b x u v w c : ℕ) := x/b + u/2 + v/2 + c = (w*M)/b

abbrev Job := Fin 360 × Fin 360 × Fin 3 × Fin 3 × Fin 3

def shift (r : Fin 3) := if r.val = 2 then 3 else r.val

def query (M : ℕ) (q : Job) (x : ℕ) (f : Bool) : ℕ :=
  let (u,v,w,c,r) := q
  CubicTags.encode M (M/90) (w.val*M) c.val (shift r + target u.val v.val)
    x (flag (M/90) u.val v.val x f)

def read (M x : ℕ) (f : Bool) (ans : Job → Prop) : Prop :=
  ∃ (u v : Fin 360) (w c r : Fin 3), u.val ≤ v.val ∧
    (u.val%2 = 1 ∨ v.val%2 = 1) ∧ head M (M/90) x u.val v.val w.val c.val ∧
    shift r = flag (M/90) u.val v.val x f ∧ ans (u,v,w,c,r)

theorem valid (hm : 0 < M) (q : Job) (x : ℕ) (f : Bool) : query M q x f < M := by
  rcases q with ⟨u,v,w,c,r⟩
  exact Nat.mod_lt _ hm

private theorem digits {b x y z t c : ℕ} (hb : 0 < b)
    (hl : x%b + y%b + z%b = t%b+c*b) :
    x+y+z = t ↔ x/b + y/b + z/b + c = t/b := by
  have h1 := Nat.mod_add_div x b
  have h2 := Nat.mod_add_div y b
  have h3 := Nat.mod_add_div z b
  have h4 := Nat.mod_add_div t b
  rw [Nat.mul_comm c b] at hl
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hb
    simp only [Nat.mul_add]
    omega
  · intro h
    have hz := congrArg (fun a => b*a) h
    simp only [Nat.mul_add] at hz
    omega

private theorem label_info {b x : ℕ} (f : Bool) :
    label b x f / 2 = x/b ∧ (label b x f%2=1 ↔ f = true) := by
  cases f <;> simp [label]
  omega

private theorem size (hm : 90 ≤ M) {x : ℕ} (hx : x < M) (f : Bool) :
    label (M/90) x f < 360 := by
  have hg : x / (M/90) < 180 := Nat.div_lt_of_lt_mul (by omega)
  cases f <;> simp only [label,Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem shift_flag (b u v x : ℕ) (f : Bool) : ∃ r, shift r = flag b u v x f := by
  unfold flag code
  split
  · exact ⟨1,rfl⟩
  · split
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩

private theorem bucket (hm : 90 ≤ M) (x : Fin N → ℕ) (f : Fin N → Bool)
    (i j k : Fin N) (u v : Fin 360) (w c r : Fin 3)
    (huv : u.val ≤ v.val) (hr : shift r = flag (M/90) u.val v.val (x i) (f i)) :
    Hit M (fun l => query M (u,v,w,c,r) (x l) (f l)) i j k ↔
      x i%(M/90) + x j%(M/90) + x k%(M/90) = (w.val*M)%(M/90) + c.val*(M/90) ∧
      min (label (M/90) (x j) (f j)) (label (M/90) (x k) (f k)) = u.val ∧
      max (label (M/90) (x j) (f j)) (label (M/90) (x k) (f k)) = v.val := by
  have hs : shift r + target u.val v.val < 10 := by
    unfold shift target; split_ifs <;> omega
  simp only [Hit,query,flag] at *
  rw [CubicTags.test (by omega) (by omega) c.isLt hs (code_bound _ _ _)
    (code_bound _ _ _) (code_bound _ _ _),hr,add_assoc (code _ _ _),add_right_inj,pair _ _ _ _ huv]

theorem exact_mask (hm : 90 ≤ M) (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (f : Fin N → Bool) (i : Fin N) :
    read M (x i) (f i) (fun q => O (fun j => query M q (x j) (f j)) i) ↔ Mask M x f i := by
  have hb : 0 < M/90 := by omega
  constructor
  · rintro ⟨u,v,w,c,r,hu,hmark,hhead,hr,hq⟩
    obtain ⟨j,k,jk⟩ := (ho _ (fun l => valid (by omega) _ (x l) (f l)) i).mp hq
    obtain ⟨hl,hu',hv'⟩ := (bucket hm x f i j k u v w c r hu hr).mp jk
    have hj := label_info (b:=M/90) (x:=x j) (f j)
    have hk := label_info (b:=M/90) (x:=x k) (f k)
    unfold head at hhead
    have he : x i+x j+x k=w.val*M := (digits hb hl).mpr (by omega)
    have hf : f j=true ∨ f k=true := by rw [← hj.2, ← hk.2]; omega
    rcases hf with fj | fk
    · exact ⟨j,k,fj,by rw [Hit,he,Nat.mul_mod_left]⟩
    · exact ⟨k,j,fk,by rw [Hit,add_right_comm,he,Nat.mul_mod_left]⟩
  · rintro ⟨j,k,fj,hjk⟩
    let a := label (M/90) (x j) (f j)
    let d := label (M/90) (x k) (f k)
    have ha : a < 360 := size hm (hx j) _
    have hd : d < 360 := size hm (hx k) _
    let u : Fin 360 := ⟨min a d,by omega⟩
    let v : Fin 360 := ⟨max a d,by omega⟩
    have huv : u.val ≤ v.val := by dsimp only [u,v];omega
    unfold Hit at hjk
    let w : Fin 3 := ⟨(x i+x j+x k)/M,Nat.div_lt_of_lt_mul (by
      have := hx i; have := hx j; have := hx k; omega)⟩
    have he : x i+x j+x k=w.val*M := by
      have := Nat.mod_add_div (x i+x j+x k) M
      rw [hjk,zero_add,Nat.mul_comm] at this
      exact this.symm
    obtain ⟨c,hl⟩ := (CubicTags.carry hb (x i) (x j) (x k) (w.val*M)).mp
      (congrArg (fun n => n%(M/90)) he)
    obtain ⟨r,hr⟩ := shift_flag (M/90) u.val v.val (x i) (f i)
    have hj : a/2=x j/(M/90) ∧ (a%2=1 ↔ f j=true) := label_info _
    have hk : d/2=x k/(M/90) ∧ (d%2=1 ↔ f k=true) := label_info _
    refine ⟨u,v,w,c,r,huv,?_,?_,hr,?_⟩
    · have hmj := hj.2.mpr fj
      dsimp only [u,v]; omega
    · have := (digits hb hl).mp he
      dsimp only [head,u,v]; omega
    · refine (ho _ (fun l => valid (by omega) (u,v,w,c,r) (x l) (f l)) i).mpr ⟨j,k,?_⟩
      exact (bucket hm x f i j k u v w c r huv hr).mpr ⟨hl,rfl,rfl⟩

/-- At very small moduli, a row can reconstruct membership directly. -/
def probe (M v x : ℕ) := if x = v then M-2 else 1

theorem probe_correct (hm : 3 < M) (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (i : Fin N) (v : ℕ) :
    x i = v ∨ O (probe M v ∘ x) i ↔ ∃ j, x j = v := by
  rw [ho _ (fun j => by simp only [Function.comp_apply,probe]; split <;> omega)]
  constructor
  · rintro (hx | ⟨j,k,h⟩)
    · exact ⟨i,hx⟩
    · by_contra! e
      simp only [Hit,Function.comp_apply,probe,if_neg (e _)] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      contradiction
  · rintro ⟨j,hj⟩
    by_cases h : x i = v
    · exact .inl h
    · refine .inr ⟨i,j,?_⟩
      simp only [Hit,Function.comp_apply,probe,if_neg h,if_pos hj]
      rw [show 1+1+(M-2)=M by omega, Nat.mod_self]

def tinyRead (M x : ℕ) (F : ℕ → Bool) (ans : Fin 90 → Prop) : Prop :=
  ∃ v w : Fin 90, (x = v.val ∨ ans v) ∧ (x = w.val ∨ ans w) ∧ F v.val = true ∧
    (x+v.val+w.val)%M = 0

theorem tiny (hm : 3 < M) (hl : M ≤ 90) (O : Boolean N) (ho : Correct M O)
    (x : Fin N → ℕ) (hx : ∀ i, x i < M) (F : ℕ → Bool) (i : Fin N) :
    tinyRead M (x i) F (fun v => O (probe M v.val ∘ x) i) ↔ Mask M x (F ∘ x) i := by
  simp only [tinyRead,probe_correct hm O ho]
  constructor
  · rintro ⟨v,w,⟨j,hj⟩,⟨k,hk⟩,hF,hw⟩
    exact ⟨j,k,by simpa only [Function.comp_apply,hj] using hF,by simpa only [Hit,hj,hk] using hw⟩
  · rintro ⟨j,k,hf,he⟩
    exact ⟨⟨x j,(hx j).trans_le hl⟩,⟨x k,(hx k).trans_le hl⟩,⟨j,rfl⟩,⟨k,rfl⟩,hf,he⟩

theorem jobs : Fintype.card Job = 3499200 := by
  simp only [Job,Fintype.card_prod,Fintype.card_fin]

end SameMask
