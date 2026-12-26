module

public import ConnectedDS.Compression
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J : Type}

@[expose] def SignValue (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

theorem SignValue.zero : SignValue 0 := Or.inl rfl
theorem SignValue.one : SignValue 1 := Or.inr (Or.inl rfl)

theorem SignValue.neg {x : ℝ} (h : SignValue x) : SignValue (-x) := by
  rcases h with rfl | rfl | rfl <;> norm_num [SignValue]

theorem SignValue.mul {x y : ℝ} (h : SignValue x) (g : SignValue y) : SignValue (x*y) := by
  rcases h with rfl | rfl | rfl <;> simp [SignValue.zero,g,g.neg]

theorem SignValue.diag [DecidableEq I] (i j : I) : SignValue ((1 : Matrix I I ℝ) i j) := by
  rw [Matrix.one_apply]
  split <;> simp [SignValue]

/-- The two Gram identities are maintained throughout the binary construction. -/
structure Weighing (I : Type) [Fintype I] [DecidableEq I] (h : ℕ) where
  mat : Matrix I I ℝ
  signed : ∀ i j, SignValue (mat i j)
  rows : mat * matᵀ = (h : ℝ) • (1 : Matrix I I ℝ)
  cols : matᵀ * mat = (h : ℝ) • (1 : Matrix I I ℝ)

namespace Weighing
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {h : ℕ}

@[expose] def zero (I : Type) [Fintype I] [DecidableEq I] : Weighing I 0 where
  mat := 0
  signed _ _ := SignValue.zero
  rows := by simp
  cols := by simp

@[expose] def reindex (w : Weighing I h) (e : J ≃ I) : Weighing J h where
  mat := w.mat.submatrix e e
  signed i j := w.signed _ _
  rows := by
    rw [transpose_submatrix,submatrix_mul_equiv,w.rows]
    change (h : ℝ) • (1 : Matrix I I ℝ).submatrix e e = _
    rw [submatrix_one_equiv]
  cols := by
    rw [transpose_submatrix,submatrix_mul_equiv,w.cols]
    change (h : ℝ) • (1 : Matrix I I ℝ).submatrix e e = _
    rw [submatrix_one_equiv]

omit [Fintype I] in
theorem diag_pair (x : ℝ) :
    fromBlocks (x • (1 : Matrix I I ℝ)) 0 0 (x • (1 : Matrix I I ℝ)) =
      x • (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) := by
  rw [← fromBlocks_one,fromBlocks_smul,smul_zero]

@[expose] def double (w : Weighing I h) : Weighing (I ⊕ I) (2*h) where
  mat := fromBlocks w.mat w.mat w.mat (-w.mat)
  signed := by
    rintro (i|i) (j|j) <;> first | exact w.signed i j | exact (w.signed i j).neg
  rows := by
    simp only [fromBlocks_transpose,transpose_neg,fromBlocks_multiply,Matrix.neg_mul,
      Matrix.mul_neg,w.rows,add_neg_cancel,neg_neg,← add_smul,Nat.cast_add,
      two_mul,diag_pair]
  cols := by
    simp only [fromBlocks_transpose,transpose_neg,fromBlocks_multiply,Matrix.neg_mul,
      Matrix.mul_neg,w.cols,add_neg_cancel,neg_neg,← add_smul,Nat.cast_add,
      two_mul,diag_pair]

@[expose] def pad (w : Weighing I h) : Weighing (I ⊕ I) h where
  mat := fromBlocks w.mat 0 0 w.mat
  signed := by
    rintro (i|i) (j|j) <;> first | exact w.signed i j | exact SignValue.zero
  rows := by simp [fromBlocks_transpose,fromBlocks_multiply,w.rows,diag_pair]
  cols := by simp [fromBlocks_transpose,fromBlocks_multiply,w.cols,diag_pair]

@[expose] def inc (w : Weighing I h) : Weighing (I ⊕ I) (h+1) where
  mat := fromBlocks 1 w.mat (-w.matᵀ) 1
  signed := by
    rintro (i|i) (j|j) <;>
      first | exact SignValue.diag i j | exact w.signed i j | exact (w.signed j i).neg
  rows := by
    rw [← diag_pair]
    simp [fromBlocks_transpose,fromBlocks_multiply,w.rows,w.cols,add_smul,add_comm]
  cols := by
    rw [← diag_pair]
    simp [fromBlocks_transpose,fromBlocks_multiply,w.rows,w.cols,add_smul,add_comm]

end Weighing
end ConnectedDS
