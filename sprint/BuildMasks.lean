import ImageTail
import PoolStep
import DenseLists

/-!
A public mask table can be chosen before the input. The proof uses
finite counting. The cost of searching for such a table is not bounded
by the online resource product.
-/
noncomputable section
namespace BuildMasks
open Finset PoolMasks ListCover
variable {d L K q a : ℕ}

private lemma layer_size (s L : ℕ) (hd : d ≤ 2^L) :
    #((univ : Finset (Fin d)).powersetCard s) ≤ 2^(L*s) := by
  rw [card_powersetCard,card_univ,Fintype.card_fin,pow_mul]
  calc
    _ ≤ s.factorial * d.choose s := Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
    _ = d.descFactorial s := Nat.descFactorial_eq_factorial_mul_choose .. |>.symm
    _ ≤ d^s := Nat.descFactorial_le_pow d s
    _ ≤ _ := Nat.pow_le_pow_left hd _

theorem build (hd : d ≤ 2^L) (hl : 0 < L) (hk : 64*(2*L)*q ≤ K) (hK : 0 < K) :
    ∃ F : Family d K, (∀ v, #(F v) ≤ 2*L) ∧ Expands F (2*L) q := by
  let W := Fin d × Fin (2*L)
  let Ω := W → Fin K
  let R := fun S : Finset (Fin d) => S ×ˢ (univ : Finset (Fin (2*L)))
  let bad := fun S : Finset (Fin d) =>
    univ.filter (fun f : Ω => #((R S).image f) ≤ L*#S)
  let broke := fun s => ((univ : Finset (Fin d)).powersetCard s).biUnion bad
  have card : Fintype.card Ω = K^(Fintype.card W) := by simp [Ω]
  have one {s} (hs : s ≤ q) (S : Finset (Fin d)) (hS : #S=s) :
      2^(4*(L*s)) * #(bad S) ≤ Fintype.card Ω := by
    have hu : #(R S)=2*(L*s) := by simp [R,hS];ring
    have hv : 64*(L*s) ≤ K := calc
      _ ≤ 64*(2*L)*s := by nlinarith
      _ ≤ 64*(2*L)*q := Nat.mul_le_mul_left _ hs
      _ ≤ _ := hk
    rw [card]
    unfold bad
    rw [hS]
    exact ImageTail.tail _ hu hv hK
  have stage (s : ℕ) (hs : s ∈ Icc 1 (min d q)) :
      2^(2*L) * #(broke s) ≤ Fintype.card Ω := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hs
    let layer := (univ : Finset (Fin d)).powersetCard s
    have le : L ≤ L*s := Nat.le_mul_of_pos_right _ lo
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(L*s) by positivity)
    calc
      _ = 2^(L*s+2*L) * #(broke s) := by rw [pow_add,mul_assoc]
      _ ≤ 2^(4*(L*s)) * ∑ S ∈ layer, #(bad S) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) card_biUnion_le
      _ = ∑ S ∈ layer, 2^(4*(L*s)) * #(bad S) := mul_sum _ _ _
      _ ≤ ∑ _ ∈ layer, Fintype.card Ω := sum_le_sum fun S hS =>
        one (hi.trans (min_le_right _ _)) S (mem_powersetCard.mp hS).2
      _ = #layer * Fintype.card Ω := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (layer_size _ _ hd)
  have hn : #(Icc 1 (min d q)) < 2^(2*L) := by
    rw [Nat.card_Icc]
    have hlt : 2^L < 2^(2*L) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hp : 0 < Fintype.card Ω := by rw [card];positivity
  have all : 2^(2*L) * #((Icc 1 (min d q)).biUnion broke) <
      2^(2*L) * #(univ : Finset Ω) := by
    rw [card_univ]
    calc
      _ ≤ 2^(2*L) * ∑ s ∈ Icc 1 (min d q), #(broke s) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ s ∈ Icc 1 (min d q), 2^(2*L)*#(broke s) := mul_sum _ _ _
      _ ≤ ∑ _ ∈ Icc 1 (min d q), Fintype.card Ω := sum_le_sum stage
      _ = #(Icc 1 (min d q))*Fintype.card Ω := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right hn hp
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left all)
  let F := fun v : Fin d => univ.image (fun y : Fin (2*L) => f (v,y))
  refine ⟨F,fun v => card_image_le.trans (by simp),?_⟩
  intro S hnS hSq
  have eq : lit F S = (R S).image f := by
    ext z
    simp [F,lit,R]
    constructor
    · rintro ⟨v,hv,y,e⟩
      exact ⟨(v,y),mem_product.mpr ⟨hv,mem_univ _⟩,e⟩
    · rintro ⟨⟨v,y⟩,h,e⟩
      exact ⟨v,(mem_product.mp h).1,y,e⟩
  have hs : #S ∈ Icc 1 (min d q) :=
    mem_Icc.mpr ⟨card_pos.mpr hnS, le_min (by simpa using card_le_univ S) hSq⟩
  have outside : f ∉ bad S := fun hh =>
    hf (mem_biUnion.mpr ⟨#S,hs, mem_biUnion.mpr ⟨S, mem_powersetCard.mpr
      ⟨subset_univ _,rfl⟩,hh⟩⟩)
  have large : L*#S < #((R S).image f) := Nat.lt_of_not_ge
    fun hh => outside (mem_filter.mpr ⟨mem_univ _,hh⟩)
  rw [eq,mul_assoc]
  omega

def count (a L : ℕ) := 64*(2*L)*(8*a*(1024*L))

theorem tables (hd : d ≤ 2^L) (hl : 0 < L) (ha : 0 < a)
    (hs : count a L ^ 2 < d) :
    ∃ F P : Family d (count a L), PoolStep.Good F P a (1024*L) := by
  have hc : 0 < count a L := by unfold count; positivity
  obtain ⟨F,hF,he⟩ := build hd hl (q:=8*a*(1024*L)) (by rfl) hc
  obtain ⟨P,hP,hY⟩ := DenseLists.build (V:=Fin d) hc hl (by simpa using hd)
  have hq : a ≤ 8*a*(1024*L) := by
    calc
      _ ≤ 8*a := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨F,P,valid hF he ⟨hs,hP,hY⟩ (by positivity) rfl rfl,?_,
    fun _ h => hq.trans_lt (tiny hF he h)⟩
  intro v
  have h := he {v} (singleton_nonempty v) (by rw [card_singleton];omega)
  simp only [lit,singleton_biUnion,card_singleton] at h
  exact card_pos.mp (by omega)

end BuildMasks
