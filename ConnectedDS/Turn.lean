module

public import ConnectedDS.SectorResponse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {V I K : Type} [Fintype V] [DecidableEq V] {A B M : Matrix V V ℝ}

@[expose] def Rotation (M : Matrix V V ℝ) := Mᵀ * M = 1

theorem Rotation.other (h : Rotation M) : M * Mᵀ = 1 := by
  exact mul_eq_one_comm.mp h

structure Turn (A B M : Matrix V V ℝ) : Prop where
  iso : Rotation M
  act : B * M = M * A

namespace Turn
variable (h : Turn A B M)
include h
theorem shift_act (t : ℝ) : shift B t * M = M * shift A t := by
  rw [shift,shift,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,h.act]

theorem det (t : ℝ) : (shift A t).det = (shift B t).det := by
  have he := congrArg Matrix.det (h.shift_act t)
  rw [det_mul,det_mul] at he
  have hh : (Mᵀ * M).det = 1 := by rw [show Mᵀ * M = 1 from h.iso,det_one]
  rw [det_mul] at hh
  exact mul_left_cancel₀ (right_ne_zero_of_mul_eq_one hh) ((he.symm).trans (mul_comm _ _))

theorem response (Y : Matrix V K ℝ) :
    ∀ᶠ t in atTop, compression (shift A t) Y = compression (shift B t) (M * Y) := by
  filter_upwards [(shift_asymptotics (tendsto_const_nhds (x := A))).1,
    (shift_asymptotics (tendsto_const_nhds (x := B))).1] with t ha hb
  have h1 : (shift B t)⁻¹ * M = M * (shift A t)⁻¹ := by
    apply solve_mul hb
    rw [← Matrix.mul_assoc,h.shift_act,Matrix.mul_assoc,mul_nonsing_inv _ ha,Matrix.mul_one]
  rw [compression,compression,transpose_mul,Matrix.mul_assoc _ (shift B t)⁻¹,
    ← Matrix.mul_assoc (shift B t)⁻¹,h1,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ M,show Mᵀ * M = 1 from h.iso,Matrix.mul_one]
end Turn

end Cells
end ConnectedDS
