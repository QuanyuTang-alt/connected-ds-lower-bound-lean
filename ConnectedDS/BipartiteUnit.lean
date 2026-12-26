module

public import ConnectedDS.Pendant
public import ConnectedDS.BinaryWeights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {L V J : Type} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
    [Fintype J] {T : Matrix L L ℤ} {s : ℤ}

@[expose] def bip (T : Matrix L L ℤ) := fromBlocks 0 T Tᵀ 0

theorem double_scalar {I K : Type} (hs : s*s = 1) (X : Matrix I K ℤ) :
    s • s • X = X := by rw [smul_smul,hs,one_smul]

theorem bip_unit (h : T.det = 1) (hs : s*s = 1) : |(s • bip T).det| = 1 := by
  have he : (s • bip T) * (s • bip T) = fromBlocks (T*Tᵀ) 0 0 (Tᵀ*T) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,double_scalar hs,bip,fromBlocks_multiply]
    simp
  have hd := congrArg Matrix.det he
  rw [det_mul,det_fromBlocks_zero₂₁,det_mul,det_mul,det_transpose,h] at hd
  simp only [← sq,one_pow] at hd
  rcases sq_eq_one_iff.mp hd with hh | hh <;> rw [hh] <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem bip_solution (h : T.det = 1) (hs : s*s = 1) {R P : Matrix L J ℤ} (he : T*R = P)
    (D : Matrix V L ℤ) (Q : Matrix V J ℤ) :
    (s • bip T) * fromRows (T.adjugateᵀ * Dᵀ) (s • (R * Qᵀ)) =
      (fromCols (Q * Pᵀ) (s • D))ᵀ := by
  rw [bip,Matrix.smul_mul,fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.zero_mul,
    zero_add,add_zero,Matrix.mul_smul,← Matrix.mul_assoc,he,← Matrix.mul_assoc,
    ← transpose_mul,adjugate_mul,h,one_smul,transpose_one,Matrix.one_mul,
    transpose_fromCols,transpose_mul,transpose_transpose,transpose_smul]
  ext (i|i) j <;> simp [hs,← mul_assoc s]

omit [Fintype V] [DecidableEq V] in
theorem bip_correction (h : T.det = 1) (hs : s*s = 1) {R P : Matrix L J ℤ} (he : T*R = P)
    (D : Matrix V L ℤ) (Q : Matrix V J ℤ) :
    fromCols (Q * Pᵀ) (s • D) * fromRows (T.adjugateᵀ * Dᵀ) (s • (R * Qᵀ)) =
      (D * R * Qᵀ)ᵀ + D * R * Qᵀ := by
  have hr : T.adjugate * P = R := by
    rw [← he,← Matrix.mul_assoc,adjugate_mul,h,one_smul,Matrix.one_mul]
  rw [fromCols_mul_fromRows,Matrix.smul_mul,Matrix.mul_smul,double_scalar hs,
    Matrix.mul_assoc Q,← Matrix.mul_assoc Pᵀ,← transpose_mul,hr,
    transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc D]

theorem bip_eliminate (h : T.det = 1) (hs : s*s = 1) {R P : Matrix L J ℤ} (he : T*R = P)
    (H : Matrix V V ℤ) (D : Matrix V L ℤ) (Q : Matrix V J ℤ) :
    let E := fromCols (Q * Pᵀ) (s • D)
    |(fromBlocks H E Eᵀ (s • bip T)).det| = |(H - ((D * R * Qᵀ)ᵀ + D * R * Qᵀ)).det| := by
  dsimp only
  rw [det_eliminate _ _ _ _ _ (bip_solution h hs he D Q),abs_mul,bip_unit h hs,mul_one,
    bip_correction h hs he D Q]

end Border
end ConnectedDS
