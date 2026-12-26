module

public import ConnectedDS.Turn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {V I K : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {A B : Matrix V V ℝ} {E F : Matrix V I ℝ} {D U : Matrix I I ℝ}

@[expose] def rest (E : Matrix V I ℝ) := 1 - E * Eᵀ
@[expose] def blend (E F : Matrix V I ℝ) (U : Matrix I I ℝ) :=
  rest E + F * U * Eᵀ

omit [DecidableEq I] in
theorem rest_project (E : Matrix V I ℝ) (Y : Matrix V K ℝ) :
    rest E * Y = project E Y := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc];rfl

omit [Fintype V] [DecidableEq I] in
theorem rest_transpose (E : Matrix V I ℝ) : (rest E)ᵀ = rest E := by
  simp [rest]

theorem rest_off (h : Eᵀ * E = 1) : rest E * E = 0 := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one,sub_self]

theorem rest_square (h : Eᵀ * E = 1) : rest E * rest E = rest E := by
  conv_rhs => rw [← Matrix.mul_one (rest E)]
  conv_lhs => arg 2;rw [rest]
  rw [Matrix.mul_sub,← Matrix.mul_assoc (rest E) E,rest_off h,Matrix.zero_mul,sub_zero]

theorem blend_rotation (h : Eᵀ * E = 1) (g : Fᵀ * F = 1) (he : rest E = rest F)
    (hu : Rotation U) : Rotation (blend E F U) := by
  have hf : Fᵀ * rest E = 0 := by
    rw [he,rest,Matrix.mul_sub,← Matrix.mul_assoc Fᵀ F,g,Matrix.one_mul,Matrix.mul_one,sub_self]
  have h1 : (blend E F U)ᵀ * rest E = rest E := by
    rw [blend,transpose_add,rest_transpose,transpose_mul,transpose_transpose,transpose_mul,
      Matrix.add_mul,rest_square h,Matrix.mul_assoc E,Matrix.mul_assoc _ Fᵀ,hf,
      Matrix.mul_zero,Matrix.mul_zero,add_zero]
  have h2 : (blend E F U)ᵀ * F = E * Uᵀ := by
    rw [blend,transpose_add,rest_transpose,transpose_mul,transpose_transpose,transpose_mul,
      Matrix.add_mul,he,rest_off g,zero_add,Matrix.mul_assoc,Matrix.mul_assoc,g,Matrix.mul_one]
  unfold Rotation
  conv_lhs => arg 2;rw [blend]
  rw [Matrix.mul_add,h1,← Matrix.mul_assoc,← Matrix.mul_assoc,h2,
    Matrix.mul_assoc E Uᵀ,show Uᵀ * U = 1 from hu,Matrix.mul_one,rest,sub_add_cancel]

omit [DecidableEq I] in
theorem blend_apply {Y Z : Matrix V K ℝ}
    (hq : project E Y = project F Z) (hb : U * (Eᵀ * Y) = Fᵀ * Z) :
    blend E F U * Y = Z := by
  rw [blend,Matrix.add_mul,rest_project,hq,Matrix.mul_assoc _ Eᵀ,Matrix.mul_assoc F U,hb,
    project,sub_add_cancel]

theorem blend_turn (h : Sector A E D) (g : Sector B F D)
    (he : rest E = rest F) (hc : A * rest E = B * rest F)
    (hu : Rotation U) (hd : D * U = U * D) : Turn A B (blend E F U) := by
  refine ⟨blend_rotation h.orth g.orth he hu,?_⟩
  have hm : A * rest E = rest E * A := by
    rw [rest,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      ← Matrix.mul_assoc A E,h.act,Matrix.mul_assoc E Eᵀ,h.left,h.symmetric,Matrix.mul_assoc]
  rw [blend,Matrix.mul_add,Matrix.add_mul,← hm,hc,he,← Matrix.mul_assoc B,
    ← Matrix.mul_assoc B,g.act,Matrix.mul_assoc F D,hd,Matrix.mul_assoc _ Eᵀ,
    h.left,h.symmetric]
  simp only [Matrix.mul_assoc]

end Cells
end ConnectedDS
