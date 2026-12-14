import StarGlyph
/-! Characterization of all output rows, including active input rows. -/
noncomputable section
namespace StarMasks.Letter
open BatchTags MatchPrice.Tags
variable {J : Type} {n M : ℕ} {strict : Bool}
def live (w : J → Letter n) (a : Letter n) := ∃ j, w j = a
def covered (w : J → Letter n) := ∀ z, live w (.T z)

def desired (w : J → Letter n) : Letter n → Prop
  | .X x => ∃ j, live w (.Y (x.2,j))
  | .Y y => ∃ i, live w (.X (i,y.1))
  | .T z => ∃ k, live w (.X (z.2,k)) ∧ live w (.Y (k,z.1))
  | .pad => False

theorem from_triple {w : J → Letter n} {a b c : Letter n} (hb : live w b) (hc : live w c)
    (h : triple a b c) : desired w a := by
  cases a <;> cases b <;> cases c <;> simp only [triple,good] at h <;> try contradiction
  · rename_i x y z
    exact ⟨y.2,by rw [h.1];exact hb⟩
  · rename_i x z y
    exact ⟨y.2,by rw [h.1];exact hc⟩
  · rename_i y x z
    exact ⟨x.1,by rw [← h.1];exact hb⟩
  · rename_i y z x
    exact ⟨x.1,by rw [← h.1];exact hc⟩
  · rename_i z x y
    exact ⟨x.2,by rw [h.2.2];exact hb,by rw [h.1,← h.2.1];exact hc⟩
  · rename_i z y x
    exact ⟨x.2,by rw [h.2.2];exact hc,by rw [h.1,← h.2.1];exact hb⟩

theorem certify {w : J → Letter n} {i : J} {a b c : Letter n}
    (hi : w i = a) (hb : live w b) (hc : live w c)
    (h1 : b ≠ a) (h2 : c ≠ a) (h3 : b ≠ c) (hm : code M a + code M b + code M c = M) :
    Accept M strict (code M ∘ w) i := by
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  refine ⟨j,k,fun _ => ⟨?_,?_,?_⟩,?_⟩
  · exact fun e => h1 (hj.symm.trans ((congrArg w e).trans hi))
  · exact fun e => h2 (hk.symm.trans ((congrArg w e).trans hi))
  · exact fun e => h3 (hj.symm.trans ((congrArg w e).trans hk))
  · simp only [Function.comp_apply,hi,hj,hk,hm,Nat.mod_self]

theorem all_rows (hn : 0 < n) (hm : 60*n^3 < M) (w : J → Letter n) (hc : covered w)
    (i : J) : Accept M strict (code M ∘ w) i ↔ desired w (w i) := by
  constructor
  · rintro ⟨j,k,_,he⟩
    exact from_triple ⟨j,rfl⟩ ⟨k,rfl⟩ (valid hn hm _ _ _ he)
  · cases hi : w i with
    | X x =>
      rintro ⟨j,hj⟩
      refine certify hi hj (hc (j,x.1)) (by simp) (by simp) (by simp) ?_
      have := want_bounds (j,x.1)
      have := (match_code x (x.2,j) (j,x.1)).mpr ⟨rfl,rfl,rfl⟩
      simp only [code]; omega
    | Y y =>
      rintro ⟨a,ha⟩
      refine certify hi ha (hc (y.2,a)) (by simp) (by simp) (by simp) ?_
      have := want_bounds (y.2,a)
      have := (match_code (a,y.1) y (y.2,a)).mpr ⟨rfl,rfl,rfl⟩
      simp only [code]; omega
    | T z =>
      rintro ⟨k,hx,hy⟩
      refine certify hi hx hy (by simp) (by simp) (by simp) ?_
      have := want_bounds z
      have := (match_code (z.2,k) (k,z.1) z).mpr ⟨rfl,rfl,rfl⟩
      simp only [code]; omega
    | pad => simp [desired]

def layout (x y : Bits n) : BatchTags.Rows n 0 → Letter n
  | .inl a => if x a.swap then .X a else .pad
  | .inr (.inl b) => if y b then .Y b else .pad
  | .inr (.inr (.inl z)) => .T z
  | .inr (.inr (.inr _)) => .pad

theorem complete (x y : Bits n) : covered (layout x y) :=
  fun z => ⟨target 0 z,rfl⟩

theorem layout_tags (x y : Bits n) : code ((3*n^2)^4) ∘ layout x y = tags x y := by
  funext j
  rcases j with a|b|z|_
  · cases h : x a.swap <;> simp [layout,tags,code,tokens,h]
  · cases h : y b <;> simp [layout,tags,code,tokens,h]
  · rfl
  · rfl

theorem room (hn : 0 < n) : 60*n^3 < (3*n^2)^4 := by
  have ha : n^3 ≤ n^8 := Nat.pow_le_pow_right hn (by decide)
  have hp : 0 < n^3 := by positivity
  rw [show (3*n^2)^4 = 81*n^8 by ring]
  omega
end StarMasks.Letter
#print axioms StarMasks.Letter.all_rows
#print axioms StarMasks.Letter.layout_tags
