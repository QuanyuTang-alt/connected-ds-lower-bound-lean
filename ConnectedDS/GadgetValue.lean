module

public import ConnectedDS.Gadget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
open BinaryWeights
variable {V L J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] {s : ℤ}

theorem gadget_value {C D : Matrix V J ℤ} (X : Matrix V V ℤ) (E : Matrix V J ℤ)
    (Y : Encoder V (J ⊕ J) L (fromCols C D)) (hs : s*s = 1) :
    |(signed s (gadget X E Y.T Y.P Y.D)).det| =
    |(signed s X - (E*Eᵀ + E*Eᵀ) + E*(C-s • D)ᵀ + (C-s • D)*Eᵀ).det| := by
  rw [gadget,det_leaves hs,leaf_schur,side_gram Y.orth,
    ← Matrix.smul_mul,← Matrix.sub_mul]
  unfold grow
  rw [bip_eliminate Y.unit hs Y.first,interaction Y.value,
    transpose_neg,transpose_mul,transpose_transpose,← neg_add,sub_neg_eq_add,add_assoc]

@[expose] def retained (X : Matrix I I ℤ) (J : Type) :=
  grow X 0 (0 : Matrix J J ℤ)

omit [Fintype I] in
theorem retained_value (X : Matrix I I ℤ) (s : ℤ) :
    signed s (retained X J) - (anchor I J * (anchor I J)ᵀ + anchor I J * (anchor I J)ᵀ) =
    fromBlocks (signed s X) 0 0 (-(1 : Matrix J J ℤ)) := by
  rw [anchor,transpose_fromRows,fromRows_mul_fromCols,transpose_one,transpose_zero,
    Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul]
  ext (i|i) (j|j) <;> simp [signed,retained,grow,Matrix.one_apply]

theorem patch_value (X : Matrix I I ℤ) (C D : Matrix (I ⊕ J) J ℤ)
    (Y : Encoder (I ⊕ J) (J ⊕ J) L (fromCols C D)) (hs : s*s = 1) :
    |(signed s (gadget (retained X J) (anchor I J) Y.T Y.P Y.D)).det| =
    |(patch (signed s X) (C-s • D)).det| := by
  rw [gadget_value _ _ Y hs,retained_value]
  rfl

end Border
end ConnectedDS
