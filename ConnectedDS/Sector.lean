module

public import ConnectedDS.FullMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells
variable {V I J K : Type} [Fintype V] [Fintype I] [DecidableEq I]
  {A : Matrix V V ℝ} {E : Matrix V I ℝ} {D : Matrix I I ℝ}

/-- An orthonormal family with prescribed restriction of the operator. -/
structure Sector (A : Matrix V V ℝ) (E : Matrix V I ℝ) (D : Matrix I I ℝ) : Prop where
  orth : Eᵀ * E = 1
  sym : Aᵀ = A
  act : A * E = E * D

@[expose] def mute (A : Matrix V V ℝ) (E : Matrix V I ℝ) (D : Matrix I I ℝ) :=
  A - E * D * Eᵀ
@[expose] def project (E : Matrix V I ℝ) (Y : Matrix V K ℝ) :=
  Y - E * (Eᵀ * Y)

namespace Sector
variable (h : Sector A E D)
include h

theorem left : Eᵀ * A = Dᵀ * Eᵀ := by
  have he := congrArg Matrix.transpose h.act
  rwa [transpose_mul,transpose_mul,h.sym] at he

theorem restricted : Eᵀ * A * E = D := by
  rw [Matrix.mul_assoc,h.act,← Matrix.mul_assoc,h.orth,Matrix.one_mul]

theorem symmetric : Dᵀ = D := by
  rw [← h.restricted,transpose_mul,transpose_mul,h.sym,transpose_transpose,Matrix.mul_assoc]

theorem mute_sym : (mute A E D)ᵀ = mute A E D := by
  rw [mute,transpose_sub,h.sym,transpose_mul,transpose_mul,transpose_transpose,h.symmetric,Matrix.mul_assoc]

theorem mute_off : mute A E D * E = 0 := by
  rw [mute,Matrix.sub_mul,h.act,Matrix.mul_assoc (E * D),h.orth,Matrix.mul_one,sub_self]

theorem projected (Y : Matrix V K ℝ) : Eᵀ * project E Y = 0 := by
  rw [project,Matrix.mul_sub,← Matrix.mul_assoc Eᵀ E,h.orth,Matrix.one_mul,sub_self]

variable [DecidableEq V]

theorem shift_act (t : ℝ) : shift A t * E = E * shift D t := by
  rw [shift,shift,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,h.act]

theorem mute_factor {t : ℝ} (ht : t ≠ 0) :
    shift (mute A E D) t * (1 - E * ((t⁻¹ • D) * Eᵀ)) = shift A t := by
  have he : shift (mute A E D) t * E = t • E := by
    rw [shift,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,h.mute_off,sub_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc _ E,he,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ ht,one_smul,
    ← Matrix.mul_assoc,shift,shift,mute,sub_sub_eq_add_sub]
  abel

theorem det_factor {t : ℝ} (ht : t ≠ 0) :
    (shift A t).det = (shift (mute A E D) t).det *
      ((t⁻¹)^Fintype.card I * (shift D t).det) := by
  rw [← h.mute_factor ht,det_mul,det_one_sub_mul_comm,Matrix.mul_assoc,h.orth,
    Matrix.mul_one,← det_smul,show shift D t = t • 1 - D from rfl,smul_sub,smul_smul,inv_mul_cancel₀ ht,one_smul]

end Sector

end Cells
end ConnectedDS
