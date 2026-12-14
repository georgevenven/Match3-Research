import MomentTheorem

/-! Rowwise form of MomentMatch. A busy bucket at another target
has no effect on the current row's count. -/
noncomputable section
namespace RowMatch
open FourierLayer Balanced MomentDecode MomentNetwork WeightedEngine
open ChannelNetwork CountOracle Finset MomentMatch
variable {N M p S L : ℕ}

theorem target (x : Fin N → ℕ) (i : Fin N) (hs : #(support x i) ≤ S) :
    #((bucket N (x i + x i) x univ).image x) ≤ S := by
  let f := fun v : ℕ => x i + v
  have he : ((bucket N (x i + x i) x univ).image x).image f ⊆ support x i := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨(i,j),?_,rfl⟩
    simp only [bucket,mem_filter,mem_univ,true_and,pairValue,Nat.cast_add,add_assoc] at hj ⊢
    exact hj
  exact (card_image_of_injective _ (show Function.Injective f from
    fun _ _ h => Nat.add_left_cancel h)).symm.le.trans ((card_le_card he).trans hs)

theorem other (x : Fin N → ℕ) (i : Fin N) (hs : #(support x i) ≤ S) :
    #((bucket N (x i) (fun j => x j + x j) univ).image (fun j => x j + x j)) ≤ S := by
  refine (card_le_card ?_).trans hs
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨(j,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩

theorem reuse [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N)
    (cfg : Config N M p S L) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) (hs : #(support x i) ≤ S) :
    let z := bothPass mode g L p S pos x i
    metadata z none = x i ∧ value M p g id z = spec (policy false) M x i := by
  have h := MomentNetwork.pairs mode g cfg.size (addr N) pos hp x
    (fun j => by have := cfg.sums; have := cfg.size.prime_le; have := hx j; omega)
    (addr N ∘ x) x i
  refine ⟨h.1,?_⟩
  change value M p g id (run mode g L p (addr N) (weights p (2*S) true) pos x
    (addr N ∘ x) x i) = _
  rw [value,h.1,h.2,id_eq,show ps (addr N (x i)) (addr N ∘ x) =
    bucket N (x i) (pairValue x) univ from pairs_eq x i]
  have hc : #(univ : Finset (Fin N × Fin N)) < p := by
    simpa [Fintype.card_prod,pow_two] using cfg.amount
  rw [unfilter cfg.divides cfg.sums _ _ _ hc (fun j _ => by
    unfold pairValue; have := hx j.1; have := hx j.2; omega) hs]
  rw [Fintype.sum_prod_type]
  simp [pairValue,spec,qty,policy,CountOracle.add,add_assoc]

theorem correct [NeZero N] [Fact p.Prime] (mode : Mode) (g : Groups N) (d : Bool)
    (cfg : Config N M p S L) (pos : Fin N → Fin N) (hp : Function.Bijective pos)
    (x : Fin N → ℕ) (hx : ∀ j, x j < M) (i : Fin N) (hs : #(support x i) ≤ S) :
    solve mode g d M L p S pos x i = spec (policy d) M x i := by
  have he := RowMatch.reuse mode g cfg pos hp x hx i hs
  cases d with
  | false => exact he.2
  | true =>
    have hu := linear mode g cfg twice id pos hp x hx
      (fun j => by simp only [id_eq]; have := hx j; omega) i (target x i hs)
    have hv := linear mode g cfg id twice pos hp x hx
      (fun j => by unfold twice; have := hx j; omega) i (other x i hs)
    have hg : value M p g twice (singlePass mode g L p S twice id pos x i)*2 +
        value M p g id (singlePass mode g L p S id twice pos x i) =
        ReplicateDiagonal.diag M x i := by
      rw [hu,hv]
      simp only [ReplicateDiagonal.diag,id_eq,twice,add_assoc]
    simp only [solve,↓reduceIte,he.1,he.2,hg]
    change (spec (policy false) M x i + 2 * ReplicateDiagonal.selfHit M x i) - _ = _
    rw [← ReplicateDiagonal.split,Nat.add_sub_cancel]

end RowMatch
