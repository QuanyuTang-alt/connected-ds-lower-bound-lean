module

public import ConnectedDS.PadGraph
public import ConnectedDS.FrameRoot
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

namespace Pads
variable {X I K J W W' : Type}

variable (P : Marked X K) (T : Marked I K) (Z : J → Set I) [DecidableEq I]

theorem standard :
    Frame (glue P T Z) (dress P T Z) (reorder X I) := by
  constructor
  · rintro (i|i) (j|j)
    · rfl
    · change (∃ k, i ∈ P.sets k ∧ Sum.inl (Sum.inl j) ∈ (grow T).sets k) ↔ _
      simp [glue,Marked.attach,join]
    · change (∃ k, j ∈ P.sets k ∧ Sum.inl (Sum.inl i) ∈ (grow T).sets k) ↔ _
      simp [glue,Marked.attach,join]
    · exact grow_base T i j
  · rintro i ((j|j)|(j|j))
    · change (∃ k, j ∈ P.sets k ∧ Sum.inr i ∈ (grow T).sets k) ↔ _
      simp [mid]
    · simpa [reorder,dress,glue,Marked.attach,join,tip,mid,root] using grow_tip T i (.inl (.inl j))
    · simpa [reorder,dress,glue,Marked.attach,join,tip,mid,root] using grow_tip T i (.inl (.inr j))
    · simpa [reorder,dress,glue,Marked.attach,join,tip,mid,root] using grow_tip T i (.inr j)
  · rintro i ((j|j)|(j|j))
    · change (∃ k, j ∈ P.sets k ∧ Sum.inl (Sum.inr i) ∈ (grow T).sets k) ↔ _
      simp [tip,root]
    · simpa [reorder,dress,glue,Marked.attach,join,tip,mid,root] using grow_mid T i (.inl (.inl j))
    · simpa [reorder,dress,glue,Marked.attach,join,tip,mid,root] using grow_mid T i (.inl (.inr j))
    · simpa [reorder,dress,glue,Marked.attach,join,tip,mid,root] using grow_mid T i (.inr j)

  · rintro t ((j|j)|(j|j)) <;> fin_cases t <;>
      simp [pin,dress,reorder,glue,shifted,level,tip,mid,root,Set.mem_range]
  · rintro (k|j) ((u|u)|(u|u)) <;> simp [old,dress,reorder,glue,shifted]

omit [DecidableEq I] in
theorem split_glue : Split (glue P T Z) := by
  constructor
  · intro k i; simp [Input.col,Input.vec,glue]
  · intro j x; simp [Input.col,Input.vec,glue]

end Pads

end Cells
end ConnectedDS
