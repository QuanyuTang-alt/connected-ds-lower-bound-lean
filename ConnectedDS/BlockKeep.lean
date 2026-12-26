module

public import ConnectedDS.BlockFront
public import ConnectedDS.Quadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem compression_keep {A : Matrix I I ℝ} {B : Matrix I J ℝ}
    {C S : Matrix J I ℝ} {D : Matrix J J ℝ} {E : Matrix I I ℝ}
    (h : D * S = C) (he : A - B*S = E)
    (hu : IsUnit (fromBlocks A B C D).det) (U : Matrix I K ℝ) :
    compression (fromBlocks A B C D) (fromRows U 0) = compression E U := by
  have hv : IsUnit E.det := by
    rw [det_eliminate _ _ _ _ _ h,he] at hu
    exact isUnit_of_mul_isUnit_left hu
  let W := E⁻¹ * U
  have ha : fromBlocks A B C D * fromRows W (-(S*W)) = fromRows U 0 := by
    rw [fromBlocks_mul_fromRows, Matrix.mul_neg, Matrix.mul_neg,
      ← sub_eq_add_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc B S, ← Matrix.mul_assoc D S,
      h,sub_self, ← Matrix.sub_mul,he]
    simp only [W,← Matrix.mul_assoc, mul_nonsing_inv _ hv,Matrix.one_mul]
  have hb := congrArg ((fromBlocks A B C D)⁻¹ * ·) ha
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.one_mul] at hb
  rw [compression, Matrix.mul_assoc,← hb,transpose_fromRows,transpose_zero,fromCols_mul_fromRows,
    Matrix.zero_mul,add_zero,compression,Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem column_extend (X : Matrix I K ℝ) (k : K) :
    (fromRows X (0 : Matrix J K ℝ)).col k = Sum.elim (X.col k) 0 := by
  funext i
  cases i <;> rfl

theorem response_keep {A : Matrix I I ℝ} {B : Matrix I J ℝ}
    {C S : Matrix J I ℝ} {D : Matrix J J ℝ} {E : Matrix I I ℝ}
    (h : D * S = C) (he : A - B*S = E)
    (hu : IsUnit (fromBlocks A B C D).det) (x : I → ℝ) :
    responseAt (fromBlocks A B C D) (Sum.elim x 0) = responseAt E x := by
  let X : Matrix I Unit ℝ := Matrix.of fun i _ => x i
  change responseAt _ (Sum.elim (X.col ()) 0) = responseAt E (X.col ())
  rw [← column_extend,response_column,response_column,compression_keep h he hu]

theorem response_scalar {A : Matrix I I ℝ} {c : ℝ} (hc : c ≠ 0)
    (ha : IsUnit (c • A).det) (x : I → ℝ) :
    responseAt (c • A) x = c⁻¹ * responseAt A x := by
  have hu : IsUnit A.det := by
    rw [det_smul] at ha
    exact isUnit_of_mul_isUnit_right ha
  have he : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,nonsing_inv_mul _ hu]
  rw [responseAt,he,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  rfl

end ConnectedDS
