module

public import ConnectedDS.BoardImage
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
variable {B d : ℕ} {R K L D X W : Type}

namespace Board
variable (T : Board B R K L D) (a : Fin B → L) [Fintype R]

theorem solo_signal (f : Fin B → ℝ) (z : Solo) (j : Fin B) (i : Axis) :
    (T.net a *ᵥ diffSide i f) (j,.inl z) =
      (∑ t, if t = i then (0 : Site B R → ℝ) else diffSide t f) (j,.inl z) := by
  rw [diffSide,Matrix.mulVec_sub,Pi.sub_apply,T.box_top,T.box_top,Finset.sum_apply]
  rcases z with z|⟨t,b⟩
  · simp [road,hub,link,together,side,diffSide,box,delta,ite_apply]
  · conv_rhs => rw [sum_eq_single_of_mem t (mem_univ _) (by
      intro u _ hu; simp [ite_apply,diffSide,box,side,delta,hu])]
    cases b <;> by_cases h : t = i <;>
      simp [road,hub,link,together,side,diffSide,box,delta,h,ind,ite_mul]

theorem cell_signal (f : Fin B → ℝ) (j : Fin B) (r : R) (p : Label) (i : Axis) :
    (T.net a *ᵥ diffSide i f) (j,.inr (r,p)) = f j * wave i p := by
  rw [diffSide,Matrix.mulVec_sub,Pi.sub_apply,T.box_cell,T.box_cell]
  simp only [joiner,half,wave]
  cases bit p i <;> simp [ind,tone]

theorem diff_action (f : Fin B → ℝ) (i : Axis) :
    T.net a *ᵥ diffSide i f =
      (∑ t, if t = i then 0 else diffSide t f) + (∑ r : R, slab r f (wave i)) := by
  funext x
  rcases x with ⟨j,z|⟨s,p⟩⟩
  · rw [T.solo_signal]
    simp [slab,sheet]
  · rw [T.cell_signal]
    simp [ite_apply,diffSide,box,slab,sheet,delta]

theorem image_diff (d : ℕ) (P : Marked X K) [Fintype X] (f : Fin B → ℝ) (i : Axis) :
    (T.model a P d).adj *ᵥ right X (diffSide i f) =
      right X (T.net a *ᵥ diffSide i f) := by
  rw [diffSide,map_sub,mulVec_sub,mulVec_sub,T.image_box,T.image_box,map_sub]

end Board

end Cells
end ConnectedDS
