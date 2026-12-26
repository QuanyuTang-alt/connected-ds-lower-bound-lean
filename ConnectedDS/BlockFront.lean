module

public import ConnectedDS.Pendant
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

variable {I J K L W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem pair_reindex (A : Matrix I I ℝ) (U : Matrix I K ℝ) (V : Matrix I L ℝ)
    (e : J ≃ I) :
    (U.submatrix e id)ᵀ * (A.submatrix e e)⁻¹ * (V.submatrix e id) = Uᵀ * A⁻¹ * V := by
  rw [inv_submatrix_equiv,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
    submatrix_id_id]

theorem block_eliminate (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J I ℝ) (D : Matrix J J ℝ) (hd : IsUnit D.det) :
    (fromBlocks A B C D).det = (A - B * D⁻¹ * C).det * D.det := by
  have he : D * (D⁻¹ * C) = C := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
  rw [det_eliminate _ _ _ _ _ he, Matrix.mul_assoc]

/-- First block row of the inverse when the Schur complement is scalar. -/
theorem block_front {A : Matrix I I ℝ} {B : Matrix I J ℝ}
    {C : Matrix J I ℝ} {D : Matrix J J ℝ} {x : ℝ}
    (hd : IsUnit D.det) (hs : A - B * D⁻¹ * C = x • (1 : Matrix I I ℝ))
    (hx : x ≠ 0) :
    (fromRows (1 : Matrix I I ℝ) (0 : Matrix J I ℝ))ᵀ * (fromBlocks A B C D)⁻¹ =
      fromCols (x⁻¹ • (1 : Matrix I I ℝ)) (-(x⁻¹ • (B * D⁻¹))) := by
  have hu : IsUnit (fromBlocks A B C D).det := by
    rw [block_eliminate _ _ _ _ hd,hs,det_smul,det_one,mul_one]
    exact ((isUnit_iff_ne_zero.mpr hx).pow _).mul hd
  have he : fromCols (x⁻¹ • (1 : Matrix I I ℝ)) (-(x⁻¹ • (B * D⁻¹))) *
      fromBlocks A B C D = (fromRows (1 : Matrix I I ℝ) (0 : Matrix J I ℝ))ᵀ := by
    simp only [fromCols_mul_fromBlocks,Matrix.smul_mul,Matrix.one_mul,Matrix.neg_mul,
      transpose_fromRows,transpose_one,transpose_zero,← sub_eq_add_neg,← smul_sub,
      Matrix.mul_assoc B D⁻¹ D,nonsing_inv_mul _ hd,Matrix.mul_one,sub_self,
      hs,smul_smul,inv_mul_cancel₀ hx,one_smul]
  rw [← he,Matrix.mul_assoc,mul_nonsing_inv _ hu,Matrix.mul_one]

end ConnectedDS
