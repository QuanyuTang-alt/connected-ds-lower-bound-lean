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
omit [Fintype I] [Fintype X] [Fintype W] in
theorem Frame.old_base (h : Frame P Q e) (i : K ⊕ J) (v : X ⊕ I) :
    Input.col Q (old i) (e (.inl v)) = Input.col P i v := by
  simp [Input.col,vec,h.columns]

omit [Fintype I] [Fintype X] [Fintype W] in
theorem Frame.old_new (h : Frame P Q e) (i : K ⊕ J) (v : I ⊕ I) :
    Input.col Q (old i) (e (.inr v)) = 0 := by
  simp [Input.col,vec,h.columns]

theorem Frame.next_base (h : Frame P Q e) (i : K ⊕ J) (v : X ⊕ I) :
    nextCol Q (old i) (e (.inl v)) = nextCol P i v := by
  rw [nextCol,Matrix.mulVec,dotProduct,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [h.old_new,h.old_base,mul_zero,sum_const_zero,add_zero]
  rw [nextCol,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  simp [SimpleGraph.adjMatrix_apply,h.base]

theorem Frame.next_tip (h : Frame P Q e) (i : K ⊕ J) (u : I) :
    nextCol Q (old i) (e (tip u)) = 0 := by
  rw [nextCol,Matrix.mulVec,dotProduct,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [h.old_new,h.old_base,mul_zero,sum_const_zero,add_zero]
  simp [SimpleGraph.adjMatrix_apply,h.tipEdge,mid]

theorem Frame.next_mid (h : Frame P Q e) (i : K ⊕ J) (u : I) :
    nextCol Q (old i) (e (mid u)) = Input.col P i (.inr u) := by
  rw [nextCol,Matrix.mulVec,dotProduct,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [h.old_new,h.old_base,mul_zero,sum_const_zero,add_zero]
  simp [SimpleGraph.adjMatrix_apply,h.midEdge,tip,root,ite_mul,-Fintype.sum_sum_type]

theorem Frame.gram0 (h : Frame P Q e) (i j : K ⊕ J) :
    Input.col Q (old i) ⬝ᵥ Input.col Q (old j) = Input.col P i ⬝ᵥ Input.col P j := by
  rw [dotProduct,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [h.old_new,h.old_base,mul_zero,sum_const_zero,add_zero]
  rfl

theorem Frame.gram1 (h : Frame P Q e) (i j : K ⊕ J) :
    Input.col Q (old i) ⬝ᵥ nextCol Q (old j) = Input.col P i ⬝ᵥ nextCol P j := by
  rw [dotProduct,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [h.old_new,h.old_base,h.next_base,zero_mul,sum_const_zero,add_zero]
  rfl

theorem Frame.gram2 (h : Frame P Q e) (i j : K ⊕ J) :
    nextCol Q (old i) ⬝ᵥ nextCol Q (old j) =
      nextCol P i ⬝ᵥ nextCol P j + ∑ u : I, Input.col P i (.inr u) * Input.col P j (.inr u) := by
  rw [dotProduct,← Equiv.sum_comp e,Fintype.sum_sum_type]
  congr 1
  · simp only [h.next_base];rfl
  · rw [Fintype.sum_sum_type]
    have hm := h.next_mid
    have ht := h.next_tip
    unfold mid at hm;unfold tip at ht
    simp only [hm,ht,mul_zero,sum_const_zero,add_zero]

end Pads

end Cells
end ConnectedDS
