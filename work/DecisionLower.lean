import DecisionLine
import GridVisible

/-! A fixed-diversity lower bound for Boolean Match3, respectively
with exact softmax internals and grid-rounded internals. -/
noncomputable section
namespace DecisionLower
open DecisionTags DecisionLine DisjointCounts RealLower Finset
variable {M N D n H m p : ℕ} [NeZero N]

def pressure (M D : ℕ) := min D (M-2*D)
def bits (M D : ℕ) := min ((D-1)/2) ((M-2*D-5)/2)

omit [NeZero N] in
theorem room (hd : 1 ≤ D) (hn : D ≤ N) (hm : 2*D+5 ≤ M) :
    Room N M D (bits M D) := by
  unfold bits
  constructor <;> omega

def promised (D : ℕ) (z : ZMod M) (x : Fin N → ZMod M) :=
  x 0 = z ∧ #(univ.image x) = D

def bounded (D p : ℕ) (A : Anchored.Family N M H m) :=
  ∀ z h o, ∃ s : Finset ℝ, #s ≤ 2^p ∧ ∀ x, promised D z x → (A z).coord x h o ∈ s

def solves (D : ℕ) (d : Bool) (A : Anchored.Family N M H m) :=
  ∀ x, #(univ.image x) = D → (Anchored.answers A x ↔ check d x)

theorem reduction (h : Room N M D n) (d : Bool) (A : Anchored.Family N M H m)
    (hp : bounded D p A) (ha : solves D d A) : n ≤ 256*(H*m*p) := by
  classical
  let z := 2*shift M n
  let L := A z
  let I := Fin H × Fin m
  let s := fun i : I => L.score i.1
  let v := fun i : I => L.val i.1 i.2
  let q := fun i : I => L.quant i.1 i.2
  let out := fun y : I → ℝ => L.out (fun j k => y (j,k))
  have hm (i : I) : RatioProtocol.Fits
      (fun a b => mean (s i) (v i) (assemble (part h) (left h) (right h) a b)) (q i) p := by
    obtain ⟨u,hu,hx⟩ := hp z i.1 i.2
    apply le_trans _ hu
    apply card_le_card
    intro t ht
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp ht
    exact hx _ (by rw [DecisionLine.split]; exact ⟨target h a b,diversity h a b⟩)
  have he (a b) : out (fun i => q i (mean (s i) (v i)
      (assemble (part h) (left h) (right h) a b))) ↔ meets a b := by
    have hh := (ha _ (diversity h a b)).trans (correct h d a b)
    rw [Anchored.answers,target] at hh
    rw [DecisionLine.split]
    exact hh
  have hg := RealLower.lower _ _ _ s v q out (fun i => L.mono i.1 i.2) hm he
  simpa only [I,Fintype.card_prod,Fintype.card_fin] using hg

theorem lower (hd : 1 ≤ D) (hn : D ≤ N) (d : Bool) (A : Anchored.Family N M H m)
    (hp : bounded D p A) (ha : solves D d A) :
    pressure M D ≤ 512*(H*m*p)+6 := by
  by_cases hm : 2*D+5 ≤ M
  · have := reduction (room hd hn hm) d A hp ha
    unfold bits pressure at *
    omega
  · unfold pressure
    omega

theorem fixed (hd : 1 ≤ D) (hn : D ≤ N) (d : Bool)
    (A : ZMod M → GridVisible.Layer N H m (ZMod M))
    (hb : ∀ z x, promised D z x → GridVisible.fits p (A z) x)
    (hs : ∀ z x, promised D z x → (0 < (A z).out (GridVisible.result (A z) x) ↔ check d x)) :
    pressure M D ≤ 4*H*(m+1)*(p+Nat.clog 2 N+2)+6 := by
  by_cases hm : 2*D+5 ≤ M
  · have h := room hd hn hm
    let z := 2*shift M (bits M D)
    have hlow : bits M D ≤ 2*H*(m+1)*(p+Nat.clog 2 N+2) := by
      apply GridVisible.lower (part h) (left h) (right h) (A z) (fun c => 0 < c)
      · intro a b
        rw [DecisionLine.split]
        exact hb _ _ ⟨target h a b,diversity h a b⟩
      · intro a b
        rw [DecisionLine.split]
        exact (hs z _ ⟨target h a b,diversity h a b⟩).trans (correct h d a b)
    rw [show 4*H*(m+1)*(p+Nat.clog 2 N+2) = 2*(2*H*(m+1)*(p+Nat.clog 2 N+2)) by ring]
    unfold bits at hlow
    unfold pressure
    omega
  · unfold pressure
    omega

end DecisionLower
