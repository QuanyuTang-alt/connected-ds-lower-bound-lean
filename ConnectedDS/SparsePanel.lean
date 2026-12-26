module

public import ConnectedDS.SparseWire
public import ConnectedDS.BulkBase
public import ConnectedDS.Instrument
public import ConnectedDS.CellRecognition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

set_option linter.unusedSectionVars false

variable {B d : ℕ} {R K L D X J I : Type} [Fintype R] [Fintype X] [DecidableEq X]

open Reader.Arms
theorem shifted_adj (P : Marked X K) : graphM P.graph = 1 + P.adj := rfl

theorem cross_sum [Fintype I] [DecidableEq I] (P : Marked X K) (M : Marked I K)
    (Z : J → Set I) (v : X) :
    ∑ j, graphM (Pads.dress P M Z).graph (.inl v) (.inr j) =
      ∑ j, ind (∃ i, v ∈ P.sets i ∧ j ∈ M.sets i) := by
  rw [shifted_adj]
  simp only [Pads.dress,Matrix.add_apply,Matrix.one_apply,Sum.inl_ne_inr,
    ite_false,zero_add,glue_adj_lr,Fintype.sum_sum_type]
  simp [ind]

theorem paths_sum [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} {u : ℝ}
    (hu : 2 ≤ u) (hm : ∀ i, ∑ j, M i j ≤ u) (i : WithPaths I) :
    1 + ∑ j, withPaths M i j ≤ u+3 := by
  rcases i with (i|i)|i <;>
    simp [withPaths,Matrix.one_apply,Fintype.sum_sum_type] <;> linarith [hm i]

namespace Board
variable (T : Board B R K L D) (a : Fin B → L) (P : Marked X K) (d : ℕ)

theorem full_old : (graphM (T.full a P d).graph).submatrix Sum.inl Sum.inl = graphM P.graph := by
  rw [shifted_adj,shifted_adj]
  ext i j
  simp [full,Pads.dress,Matrix.one_apply,glue_adj_l]

theorem full_cross (i : X) : ∑ j, graphM (T.full a P d).graph (.inl i) (.inr j) ≤
    11+16*(Fintype.card R:ℝ) := by
  exact le_of_eq_of_le (cross_sum P (T.core a) (T.aux a d) i) (T.contacts_row P i)

theorem full_right (i : WithPaths (Site B R)) :
    ∑ j, graphM (T.full a P d).graph (.inr i) (.inr j) ≤ 14+16*(Fintype.card R:ℝ) := by
  rw [shifted_adj]
  simp only [full,Pads.dress,Matrix.add_apply,glue_adj_r,Pads.grow_adj,core_adj,
    Matrix.one_apply,Sum.inr.injEq,sum_add_distrib]
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  have hh := paths_sum (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
    (T.net_row a) i
  exact le_trans hh (by linarith)

theorem bulk_full {x m t : ℝ} (h : Reader.Bulk (graphM P.graph) m t)
    (hx : Reader.High x) (hr : (Fintype.card R:ℝ) ≤ x)
    (hc : (Fintype.card (X ⊕ WithPaths (Site B R)):ℝ) ≤ x^2001) :
    Reader.Bulk (graphM (T.full a P d).graph) m (t+3*x^1010) := by
  apply h.extend_large (T.full_old a P d) (graph_bit _) hx hc
  have hh := hx.le (hx.plus (hx.c 14) ((hx.c 16).mul hx.self)) (hx.dn 8)
  rintro (i|i)
  · exact (T.full_cross a P d i).trans (by linarith only [hr,hh])
  exact (T.full_right a P d i).trans (by linarith only [hr,hh])

end Board

end Cells
end ConnectedDS
