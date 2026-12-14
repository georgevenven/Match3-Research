import AnchorBank
import RankInit
import SharedMatrix

/-!
One real QKV layer. A special query copies the integer metadata.
Each other head exposes the reference and both parts of every signal.
-/
noncomputable section
namespace AnchorMatrix
open SparseLayer FourierLayer Grid Finset
abbrev H (L : ℕ) := Option (Fin (48*L+1))
abbrev J (L : ℕ) := Fin L ⊕ Fin 3
abbrev O (A : Type) (P : ℕ) := Option (Fin P ⊕ A × Bool)
abbrev I (A : Type) (L P : ℕ) := J L ⊕ J L ⊕ O A P
abbrev Reply (A : Type) (L P : ℕ) := H L × O A P → ℝ

structure Port (A : Type) (M P : ℕ) where
  ask : ZMod M
  src : ZMod M
  marker : ℝ
  signal : A → ℂ
  tag : ℕ
  metaData : Fin P → ℕ

variable {A : Type} {N M L P : ℕ}

def payload (L : ℕ) (z : Port A M P) : O A P → ℝ
  | none => q ((2:ℝ)^L) z.marker
  | some (.inl k) => z.metaData k
  | some (.inr (c,false)) => (z.signal c).re
  | some (.inr (c,true)) => (z.signal c).im

def embed (L : ℕ) (z : Port A M P) : I A L P → ℝ
  | .inl (.inl t) => BinaryPhase.bit z.ask.val t.val
  | .inl (.inr t) => ExactGather.Q L z.tag t
  | .inr (.inl (.inl t)) => ((2^t.val * z.src.val) % M : ℕ)
  | .inr (.inl (.inr t)) => ExactGather.K z.tag true t
  | .inr (.inr o) => payload L z o

open scoped Classical
variable [Fintype A]

def Q (M L : ℕ) : H L → J L → I A L P → ℝ
  | some h, .inl t => select (.inl (.inl t)) (q ((2:ℝ)^L) (FixedScores.slope L M h.val))
  | none, .inr t => select (.inl (.inr t)) 1
  | _, _ => fun _ => 0

def K (L : ℕ) : H L → J L → I A L P → ℝ
  | some _, .inl t => select (.inr (.inl (.inl t))) 1
  | none, .inr t => select (.inr (.inl (.inr t))) 1
  | _, _ => fun _ => 0

def W (L : ℕ) (_ : H L) (o : O A P) : I A L P → ℝ := select (.inr (.inr o)) 1

def run (mode : Mode) (L : ℕ) (x : Fin N → Port A M P) : Fin N → Reply A L P :=
  SharedMatrix.layer mode ((2:ℝ)^L) (Q M L) (K L) (route (W L)) (embed L ∘ x)

theorem raw (mode : Mode) (L : ℕ) (x : Fin N → Port A M P) (i : Fin N)
    (h : Fin (48*L+1)) (o : O A P) :
    run mode L x i (some h,o) = GenericHead.head mode ((2:ℝ)^L)
      (fun j => FixedScores.score ((2:ℝ)^L) L (x i).ask (x j).src h.val)
      (fun j => payload L (x j) o) := by
  rw [run, SharedMatrix.route_eq]
  simp only [Function.comp_apply,W,project_select,embed,mul_one]
  congr 1
  funext j
  rw [Fintype.sum_sum_type,FixedScores.dot,← Fin.sum_univ_eq_sum_range]
  simp only [Q,K,project_select,embed,mul_one,project_zero,zero_mul,sum_const_zero,add_zero]
  exact sum_congr rfl fun t _ => by ring

theorem keep (mode : Mode) (hl : 2 ≤ L) (hn : N ≤ 2^L) (x : Fin N → Port A M P)
    (i : Fin N) (k : Fin P) (hb : ∀ j, (x j).metaData k ≤ 2^L)
    (hc : ∀ j, (x i).tag = (x j).tag → (x j).metaData k = (x i).metaData k) :
    MeanOps.nearest (run mode L x i (none,some (.inl k))) = (x i).metaData k := by
  rw [run,SharedMatrix.route_eq]
  simp only [Function.comp_apply,W,project_select,embed,mul_one,payload]
  have hr := MeanOps.copy_eq mode hl hn (fun j => (x j).tag) (fun j => (x j).metaData k) i hb hc
  refine Eq.trans ?_ hr
  unfold MeanOps.copy MeanOps.read ExactGather.logits
  simp only [Fintype.sum_sum_type,Q,K,project_select,embed,mul_one,project_zero,zero_mul,
    sum_const_zero,zero_add,SparseRank.live]

def sample (y : Reply A L P) (c : A) (h : ℕ) : ℂ :=
  if hh : h < 48*L+1 then
    let a := some (⟨h,hh⟩ : Fin (48*L+1))
    let z := y (a,none)
    let v := fun f => q ((2:ℝ)^L) (y (a,some (.inr (c,f))) / z)
    (v false : ℂ) + (v true : ℂ) * Complex.I
  else 0

def decode (y : Reply A L P) (c : A) :=
  let R := (2:ℝ)^L
  qc R (∑ h ∈ range (48*L+1), qc R (PhaseKernel.weight L h) * sample y c h)

theorem realize (mode : Mode) (L : ℕ) (x : Fin N → Port A M P) (i : Fin N) (c : A) :
    decode (run mode L x i) c =
      AnchorBank.run mode ((2:ℝ)^L) L (x i).ask (fun j => (x j).src)
        (fun j => (x j).marker) (fun j => (x j).signal c) := by
  unfold decode AnchorBank.run
  dsimp only
  apply congrArg (qc _)
  refine sum_congr rfl fun h hh => ?_
  simp only [sample,dif_pos (mem_range.mp hh),raw]
  rfl

theorem dimensions (L P : ℕ) :
    Fintype.card (H L) = 48*L+2 ∧ Fintype.card (I A L P) = 2*L+7+P+2*Fintype.card A ∧
    Fintype.card (H L × O A P) = (48*L+2)*(P+2*Fintype.card A+1) := by
  simp only [H,I,J,O,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  constructor
  · trivial
  constructor <;> ring

end AnchorMatrix
