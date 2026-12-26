module

public import ConnectedDS.Sector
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
variable {V I J K : Type} [Fintype V] [Fintype I] [DecidableEq I]
  {A : Matrix V V ℝ} {E : Matrix V I ℝ} {D : Matrix I I ℝ}

variable [DecidableEq V] {t : ℝ}

omit [DecidableEq I] in
theorem solve_mul {U : Matrix V V ℝ} (h : IsUnit U.det) {X Y : Matrix V K ℝ} (e : U * X = Y) :
    U⁻¹ * Y = X := by
  rw [← e,← Matrix.mul_assoc,nonsing_inv_mul _ h,Matrix.one_mul]

namespace Sector
variable (h : Sector A E D)
include h

theorem resolvent (ha : IsUnit (shift A t).det) (hd : IsUnit (shift D t).det) :
    (shift A t)⁻¹ * E = E * (shift D t)⁻¹ := by
  apply solve_mul ha
  rw [← Matrix.mul_assoc,h.shift_act,Matrix.mul_assoc,mul_nonsing_inv _ hd,Matrix.mul_one]

theorem resolvent_left (ha : IsUnit (shift A t).det) (hd : IsUnit (shift D t).det) :
    Eᵀ * (shift A t)⁻¹ = (shift D t)⁻¹ * Eᵀ := by
  have hx := congrArg Matrix.transpose (h.resolvent ha hd)
  have hs {U : Type} [Fintype U] [DecidableEq U] {B : Matrix U U ℝ} (he : Bᵀ = B) :
      ((shift B t)⁻¹)ᵀ = (shift B t)⁻¹ := by
    rw [transpose_nonsing_inv,shift,transpose_sub,transpose_smul,transpose_one,he]
  rwa [transpose_mul,transpose_mul,hs h.sym,hs h.symmetric] at hx

theorem quiet (ha : IsUnit (shift A t).det) (hd : IsUnit (shift D t).det)
    (hm : IsUnit (shift (mute A E D) t).det) (Y : Matrix V K ℝ) :
    (shift (mute A E D) t)⁻¹ * project E Y = (shift A t)⁻¹ * project E Y := by
  have he : shift (mute A E D) t = shift A t + E * D * Eᵀ := by
    unfold shift mute;abel
  apply solve_mul hm
  rw [he,Matrix.add_mul,← Matrix.mul_assoc,mul_nonsing_inv _ ha,Matrix.one_mul,
    Matrix.mul_assoc (E * D),← Matrix.mul_assoc Eᵀ,h.resolvent_left ha hd,
    Matrix.mul_assoc _ Eᵀ,h.projected,Matrix.mul_zero,Matrix.mul_zero,add_zero]

theorem divide (ha : IsUnit (shift A t).det) (hd : IsUnit (shift D t).det)
    (Y : Matrix V K ℝ) :
    compression (shift A t) Y = compression (shift A t) (project E Y) +
      compression (shift D t) (Eᵀ * Y) := by
  have hp : (project E Y)ᵀ * ((shift A t)⁻¹ * project E Y) =
      Yᵀ * ((shift A t)⁻¹ * project E Y) := by
    have ht : (project E Y)ᵀ = Yᵀ - (Eᵀ * Y)ᵀ * Eᵀ := by rw [project,transpose_sub,transpose_mul]
    rw [ht,Matrix.sub_mul,Matrix.mul_assoc _ Eᵀ,← Matrix.mul_assoc Eᵀ,h.resolvent_left ha hd,
      Matrix.mul_assoc _ Eᵀ,h.projected,Matrix.mul_zero,Matrix.mul_zero,sub_zero]
  rw [compression,compression,compression,Matrix.mul_assoc,Matrix.mul_assoc (project _ _)ᵀ,
    hp,project,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc _ E,
    h.resolvent ha hd,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc,sub_add_cancel]

theorem projects (Y : Matrix V K ℝ) :
    ∀ᶠ t in atTop, compression (shift A t) Y = compression (shift A t) (project E Y) +
      compression (shift D t) (Eᵀ * Y) := by
  filter_upwards [(shift_asymptotics (tendsto_const_nhds (x := A))).1,
    (shift_asymptotics (tendsto_const_nhds (x := D))).1] with t ha hd
  exact h.divide ha hd _

theorem projects_mute (Y : Matrix V K ℝ) :
    ∀ᶠ t in atTop, compression (shift A t) (project E Y) =
      compression (shift (mute A E D) t) (project E Y) := by
  filter_upwards [(shift_asymptotics (tendsto_const_nhds (x := A))).1,
    (shift_asymptotics (tendsto_const_nhds (x := D))).1,
    (shift_asymptotics (tendsto_const_nhds (x := mute A E D))).1] with t ha hd hm
  rw [compression,compression,Matrix.mul_assoc,Matrix.mul_assoc,h.quiet ha hd hm]

end Sector

end Cells
end ConnectedDS
