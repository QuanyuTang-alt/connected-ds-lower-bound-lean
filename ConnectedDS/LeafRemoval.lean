module

public import ConnectedDS.IntegralSchur
public import ConnectedDS.BipartiteUnit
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
variable {V J L : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] {s : ℤ}

@[expose] def signed (s : ℤ) (A : Matrix V V ℤ) := 1 + s • A

omit [Fintype V] [Fintype L] in
theorem signed_grow (X : Matrix V V ℤ) (E : Matrix V L ℤ) (A : Matrix L L ℤ) (s : ℤ) :
    signed s (grow X E A) = grow (signed s X) (s • E) (signed s A) := by
  ext (i|i) (j|j) <;> simp [signed,grow,Matrix.one_apply]

theorem det_leaves (hs : s*s = 1) (X : Matrix V V ℤ) (E : Matrix V L ℤ) :
    (signed s (grow X E 0)).det = (signed s X - E*Eᵀ).det := by
  rw [signed_grow,grow,show signed s (0 : Matrix L L ℤ) = 1 by simp [signed],
    det_fromBlocks_one₂₂,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,double_scalar hs]

@[expose] def leaves (C : Matrix V L ℤ) (E : Matrix V J ℤ) :=
  fromBlocks (fromCols C (0 : Matrix V L ℤ)) E (1 : Matrix (L ⊕ L) (L ⊕ L) ℤ) 0

omit [Fintype V] [DecidableEq V] [DecidableEq J] in
theorem leaves_gram (C : Matrix V L ℤ) (E : Matrix V J ℤ) :
    leaves C E * (leaves C E)ᵀ =
    grow (C*Cᵀ + E*Eᵀ) (fromCols C (0 : Matrix V L ℤ)) 1 := by
  rw [leaves,fromBlocks_transpose,fromBlocks_multiply,transpose_one,transpose_zero,
    Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.one_mul,add_zero,add_zero,add_zero,grow]
  rw [transpose_fromCols,fromCols_mul_fromRows,transpose_zero,Matrix.zero_mul,add_zero]

omit [Fintype V] [DecidableEq J] in
theorem leaf_schur (X : Matrix V V ℤ) (C D W : Matrix V L ℤ)
    (T : Matrix L L ℤ) (E : Matrix V J ℤ) (s : ℤ) :
    signed s (grow X (fromCols W D) (bip T)) - leaves C E * (leaves C E)ᵀ =
      grow (signed s X - (C*Cᵀ + E*Eᵀ)) (fromCols (s • W - C) (s • D)) (s • bip T) := by
  rw [leaves_gram,signed_grow]
  ext (i|i) (j|j) <;> simp [grow,signed]
  all_goals first | cases i <;> simp | cases j <;> simp

end Border
end ConnectedDS
