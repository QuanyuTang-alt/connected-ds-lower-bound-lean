module

public import ConnectedDS.TurnCore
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

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
  {p : L × K → ℕ} {n τ d : ℝ} {P : Marked V K}

@[expose] def shrink (P : Marked V K) (p : L × K → ℕ) :=
  Compact.reduced p (base P) (direct (Sum.inr ∘ Prod.snd))

theorem nested_det (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (E : Matrix K K ℝ)
    (t : ℝ) (ht : t*t=1) :
    (t • (1 : Matrix (Nested V K) (Nested V K) ℝ) -
      realM (layer (layer A Z 0) (next V K) (clique K)) - tweak (Layer V K) E).det =
    (t • (1 : Matrix V V ℝ) - realM A).det := by
  rw [det_layer _ _ _ _ t ht]
  have hh := det_layer A Z 0 0 t ht
  rw [tweak_zero,sub_zero] at hh
  rw [hh,mul_assoc,← mul_pow,neg_mul_neg,ht,one_pow,mul_one]

theorem core_det (P : Marked V K) (p : L × K → ℕ) (t : ℝ) (ht : t*t=1) :
    ((t+1) • (1 : Matrix (Core V K) (Core V K) ℝ) - base P -
      Compact.horizontal (direct (Sum.inr ∘ Prod.snd)) p (t+1)).det =
    (t • (1 : Matrix V V ℝ) - realM (P.graph.adjMatrix ℤ)).det := by
  rw [base,raise,add_smul,one_smul,add_comm (t • _),add_sub_add_left_eq_sub,horizontal_snd,
    ← det_submatrix_equiv_self (rotate V K)]
  rw [submatrix_sub,submatrix_sub,submatrix_smul]
  simp only [Pi.sub_apply,Pi.smul_apply,submatrix_one_equiv,

    baseMat,real_turn,moved_tweak]
  exact nested_det _ _ _ t ht

set_option synthInstance.maxSize 4096 in
theorem shrink_det (P : Marked V K) (t : ℝ) (ht : t*t=1) (hp : ∀ i, 2 < p i) :
    ((t+1) • (1 : Matrix (Core V K ⊕ L × K) (Core V K ⊕ L × K) ℝ) - shrink P p).det =
      (t • (1 : Matrix V V ℝ) - realM (P.graph.adjMatrix ℤ)).det * ∏ i, (t+1-p i) := by
  have hu : t ≤ 1 := by nlinarith
  have hc (i) : t+1 ≠ (p i:ℝ) :=
    ne_of_lt (lt_of_le_of_lt (by linarith : t+1 ≤ 2) (by exact_mod_cast hp i))
  rw [shrink,Compact.eliminate _ _ hc,core_det _ _ t ht]

end Arms

end Reader
end ConnectedDS
