module

public import ConnectedDS.Raise
public import ConnectedDS.FirstJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [dv : DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

theorem lower_powers {A : Matrix V V ℤ} {B : Matrix W W ℤ}
    {v : K → V} {w : K → W} {m : ℕ}
    (h : ∀ k, k ≤ m → ∀ i j, (raise A^k) (v i) (v j) = (raise B^k) (w i) (w j)) :
    ∀ k, k ≤ m → ∀ i j, (A^k) (v i) (v j) = (B^k) (w i) (w j) := by
  have ht {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℤ) (a b : ℕ) :
      M^(a+1) * (1+M)^b = M^a * (1+M)^(b+1) - M^a * (1+M)^b := by
    rw [pow_succ,pow_succ' (1+M),Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,add_sub_cancel_left,
      Matrix.mul_assoc]
  intro k hk i j
  have hl (a b : ℕ) (hb : a+b ≤ m) :
      (A^a * (1+A)^b) (v i) (v j) = (B^a * (1+B)^b) (w i) (w j) := by
    induction a generalizing b with
    | zero =>
      have hh := h b (by omega) i j
      rw [raise_pow,raise_pow] at hh
      rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.one_mul]
      exact Int.cast_injective (α := ℝ) hh
    | succ a ih =>
      rw [ht,ht,Matrix.sub_apply,Matrix.sub_apply,ih (b+1) (by omega),ih b (by omega)]
  simpa only [pow_zero,Matrix.mul_one] using hl k 0 (by omega)

theorem realize_tag (hb : Adjacency B) (hy : ConnectedDS.Binary Y) :
    ∃ P : Marked V K, P.graph.adjMatrix ℤ = B ∧ ConnectedDS.incidence P.sets = Y := by
  let P : Marked V K := ⟨hb.graph,fun i => {v | Y v i = 1}⟩
  refine ⟨P,hb.matrix,?_⟩
  ext v i
  rcases hy v i with h|h <;> simp [P,ConnectedDS.incidence,marks,h]

theorem tag_moment (P : Marked V K) (k : ℕ) (i j : K) :
    tagPow (P.graph.adjMatrix ℤ) (ConnectedDS.incidence P.sets) k i j =
      moment (P.graph.adjMatrix ℤ) (marks P.sets) k i j := by
  cases Subsingleton.elim (Classical.typeDecidableEq V) dv
  rw [tagPow,Matrix.mul_assoc]
  rfl

theorem marks_bit (P : Marked V K) : ConnectedDS.Binary (ConnectedDS.incidence P.sets) := by
  intro v i
  by_cases h : v ∈ P.sets i <;> simp [ConnectedDS.incidence,marks,h,Bit]

@[expose] def baseMat (P : Marked V K) := core (P.graph.adjMatrix ℤ) (ConnectedDS.incidence P.sets)

theorem base_adj (P : Marked V K) : Adjacency (baseMat P) :=
  core_good _ _ (adjacency_graph _) (marks_bit P)

@[expose] def base (P : Marked V K) := raise (baseMat P)

theorem restore_base (P : Marked V K) {M : Matrix (Core V K) (Core V K) ℝ}
    (hm : Reader.Binary M) {w : K → Core V K} (hw : Function.Injective w)
    (h : ∀ k, k ≤ 10 → ∀ i j,
      (base P ^ k) (.inr i) (.inr j) = (M ^ k) (w i) (w j)) :
    ∃ Q : Marked V K, Input.EqualMoments P Q 2 ∧
      ∃ e : Core V K ≃ Core V K, M.submatrix e e = base Q ∧ ∀ i, e (.inr i) = w i := by
  obtain ⟨A,ha,rfl⟩ := lower_binary hm
  obtain ⟨f,hf⟩ := Input.extend_slot (I := Wing V K) w hw Fintype.card_sum
  have hh := lower_powers (v := fun i => Sum.inr i) (A := baseMat P) (w := w) (B := A) (m := 10) h
  have ht (k : ℕ) (hk : k ≤ 10) (i j : K) :
      (baseMat P ^ k) (.inr i) (.inr j) = ((A.submatrix f f)^k) (.inr i) (.inr j) := by
    rw [perm_pow,submatrix_apply,hf,hf,hh k hk]
  obtain ⟨B,L,hb,hl,he,e,he',hi⟩ :=
    restore_core (adjacency_graph P.graph) (marks_bit P) (ha.reindex f) ht
  obtain ⟨Q,hq,hq'⟩ := realize_tag hb hl
  refine ⟨Q,?_,e.trans f,?_,?_⟩
  · intro k hk i j
    rw [← tag_moment,← tag_moment,hq,hq',he k hk]
  · change ((raise A).submatrix f f).submatrix e e = _
    rw [raise_pull _ _ f.injective,raise_pull _ _ e.injective,he',base,baseMat,hq,hq']
  intro i
  rw [Equiv.trans_apply,hi,hf]

end Arms

end Reader
end ConnectedDS
