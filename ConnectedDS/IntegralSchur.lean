module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import ConnectedDS.BinaryForm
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
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (A : Matrix I I ℤ)

@[expose] def modulus := A.det.natAbs

@[simp] theorem modulus_eq : (modulus A : ℤ) = |A.det| := Int.natCast_natAbs _

/-- The integral inverse scaled by the absolute determinant. -/
@[expose] def cof := if 0 ≤ A.det then A.adjugate else -A.adjugate

theorem cof_symm (h : Aᵀ = A) : (cof A)ᵀ = cof A := by
  unfold cof
  split <;> simp [adjugate_transpose,h]

theorem mul_cof : A * cof A = (modulus A : ℤ) • (1 : Matrix I I ℤ) := by
  rw [modulus_eq,cof]
  split
  · rw [mul_adjugate,abs_of_nonneg (by assumption)]
  · rw [Matrix.mul_neg,mul_adjugate,abs_of_neg (by omega),neg_smul]

theorem cof_mul : cof A * A = (modulus A : ℤ) • (1 : Matrix I I ℤ) := by
  rw [modulus_eq,cof]
  split
  · rw [adjugate_mul,abs_of_nonneg (by assumption)]
  · rw [Matrix.neg_mul,adjugate_mul,abs_of_neg (by omega),neg_smul]

theorem undo_left (v : I → ℤ) : A *ᵥ (cof A *ᵥ v) = (modulus A : ℤ) • v := by
  rw [mulVec_mulVec,mul_cof,smul_mulVec,one_mulVec]

theorem undo_right (v : I → ℤ) : cof A *ᵥ (A *ᵥ v) = (modulus A : ℤ) • v := by
  rw [mulVec_mulVec,cof_mul,smul_mulVec,one_mulVec]

@[expose] def grow {R : Type} [CommRing R] (A : Matrix I I R) (Z : Matrix I J R)
    (D : Matrix J J R) := fromBlocks A Z Zᵀ D

theorem det_grow (Z : Matrix I J ℤ) (D : Matrix J J ℤ) :
    (grow A Z D).det * (modulus A : ℤ)^Fintype.card J =
      A.det * ((modulus A : ℤ) • D - Zᵀ * cof A * Z).det := by
  let d : ℤ := modulus A
  let E := fromBlocks (1 : Matrix I I ℤ) (-(cof A * Z)) 0 (d • (1 : Matrix J J ℤ))
  have hd : E.det = (modulus A : ℤ)^Fintype.card J := by
    rw [show E = _ from rfl,det_fromBlocks_zero₂₁,det_smul,det_one,det_one,mul_one,one_mul]
  have he : grow A Z D * E = fromBlocks A 0 Zᵀ (d • D - Zᵀ * cof A * Z) := by
    simp only [grow,E,fromBlocks_multiply, Matrix.mul_one,Matrix.mul_zero,add_zero,
      Matrix.mul_neg,← Matrix.mul_assoc,mul_cof,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,neg_add_cancel,d,sub_eq_add_neg]
    rw [add_comm]
  rw [← hd,← det_mul,he,det_fromBlocks_zero₁₂]

end Border
end ConnectedDS
