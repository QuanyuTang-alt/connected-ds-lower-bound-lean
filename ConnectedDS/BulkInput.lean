module

public import ConnectedDS.BulkBase
public import ConnectedDS.Instrument
public import ConnectedDS.InputFamilies
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V W U I K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {x n m d a b t : ℝ}

open Arms Concentration
set_option synthInstance.maxSize 4096

theorem graphM_centered (H : SimpleGraph V) :
    graphM H = centered H + (1/2:ℝ) • (Matrix.of fun _ _ : V => (1:ℝ)) +
      (1/2:ℝ) • (1 : Matrix V V ℝ) := by
  ext i j
  by_cases he : i=j
  · subst j; norm_num [graphM,raise_apply,SimpleGraph.adjMatrix_apply,centered]
  by_cases ha : H.Adj i j <;>
    norm_num [graphM,raise_apply,SimpleGraph.adjMatrix_apply,centered,he,ha,Matrix.one_apply]

theorem bulk_active {H : SimpleGraph V} (h : Controlled H d)
    (hd : 0 ≤ d) (hm : m ≤ (Fintype.card V:ℝ)) : Bulk (graphM H) m (2*d+3) := by
  refine ⟨by positivity,1,(total_ones V).le,hm.trans_eq (total_ones V).symm,?_⟩
  intro z
  have hx : (Matrix.of fun _ _ : V => (1:ℝ)) *ᵥ z = ((1 : V → ℝ) ⬝ᵥ z) • (1 : V → ℝ) := by
    ext i; simp [mulVec,dotProduct]
  rw [graphM_centered,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,hx,one_mulVec,
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_comm z (1 : V → ℝ),abs_le]
  simp only [smul_eq_mul]
  constructor <;> linarith only [(abs_le.mp (h.bound z)).1,(abs_le.mp (h.bound z)).2,self_ge z]

open Input Border

variable {r l k : ℕ}

theorem bulk_model {H : SimpleGraph (Site I r)} (h : Controlled H d)
    (Z : Input.Extra l → Set (Vertex I r))
    (hd : 0 ≤ d) (hm : m ≤ (Fintype.card (Site I r):ℝ))
    (hx : High x) (hc : (Fintype.card (Vertex I r):ℝ) ≤ x^2001) :
    Bulk (graphM (model H Z).graph) m (2*d+3+3*x^1010) := by
  apply (bulk_active h hd hm).extend_large _ (graph_bit _) hx hc
  · rintro ((i|i)|(i|i)) <;>
      simp [graphM,model_matrix,raise_apply,body,grow,bip,Matrix.one_apply,Fintype.sum_sum_type]
    all_goals linarith only [hx.le (hx.c 2) (hx.dn 8)]
  rw [graphM,model_matrix,raise_pull _ _ Sum.inl_injective]
  rfl

theorem bulk_input {P : Exterior k r l} (h : Valid P d)
    (hd : 0 ≤ d) (hx : High x) (hc : (Fintype.card (Vertex (Fin k) r):ℝ) ≤ x^2001) :
    Bulk (graphM P.graph) k (2*d+3+3*x^1010) := by
  obtain ⟨_,H,Z,rfl,_,hh⟩ := h
  exact bulk_model hh Z hd (by simp [Site]) hx hc

end Reader
end ConnectedDS
