module

public import ConnectedDS.Frames
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

namespace Pads
variable {X I K J W W' : Type}
variable {P : Marked (X ⊕ I) (K ⊕ J)} {Q : Marked W (Key K J)} {e : Space X I ≃ W}
  [Fintype X] [Fintype I] [Fintype W]

open Input

@[expose] def Split (P : Marked (X ⊕ I) (K ⊕ J)) :=
  (∀ k i, Input.col P (.inl k) (.inr i) = 0) ∧
    (∀ j x, Input.col P (.inr j) (.inl x) = 0)

omit [Fintype W] in
theorem col_nonneg (P : Marked W K) (k : K) (w : W) : 0 ≤ Input.col P k w := by
  unfold Input.col vec;split <;> decide

theorem frame_root (h : Frame P Q e) (k : K ⊕ J) :
    Input.col Q (old k) ⬝ᵥ Input.col Q (pin 2) = ∑ i, Input.col P k (.inr i) := by
  rw [dotProduct,← Equiv.sum_comp e,Fintype.sum_sum_type]
  have hh (v : Space X I) : Input.col Q (pin 2) (e v) = if v ∈ Set.range root then 1 else 0 := by
    rw [Input.col,vec]
    exact if_congr (h.layers 2 v) rfl rfl
  have ht (x : X ⊕ I) : Input.col Q (old k) (e (.inl x)) = Input.col P k x := by
    simp [Input.col,vec,h.columns]
  simp [Fintype.sum_sum_type,hh,ht,root,Set.mem_range]

theorem frame_sum (h : Frame P Q e) (k : K ⊕ J) :
    Input.col Q (old k) ⬝ᵥ Input.col Q (old k) =
    (∑ x, Input.col P k (.inl x)) + ∑ i, Input.col P k (.inr i) := by
  have hh (v : W) : Input.col Q (old k) v * Input.col Q (old k) v = Input.col Q (old k) v := by
    unfold Input.col vec;split <;> simp
  rw [dotProduct]
  simp only [hh]
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  have ht (x : X ⊕ I) : Input.col Q (old k) (e (.inl x)) = Input.col P k x := by
    simp [Input.col,vec,h.columns]
  have hs (v : I ⊕ I) : Input.col Q (old k) (e (.inr v)) = 0 := by
    simp [Input.col,vec,h.columns]
  simp only [ht,hs,sum_const_zero,add_zero,Fintype.sum_sum_type]

end Pads

end Cells
end ConnectedDS
