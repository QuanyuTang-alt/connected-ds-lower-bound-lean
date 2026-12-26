module

public import ConnectedDS.PendElim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

open PathPoly
variable {I : Type} [Fintype I] [DecidableEq I] {t : ℝ}

theorem det_withPaths (A : Matrix I I ℝ) (ht : t ≠ 0) (hτ : ev t tau ≠ 0) :
    (shift (withPaths A) t).det = (shift A (ev t U / ev t tau)).det *
      (ev t tau)^Fintype.card I := by
  have he : (t-t⁻¹)*t = ev t tau := by
    rw [tau,map_sub,map_pow,ev_X,map_one,sub_mul, inv_mul_cancel₀ ht,sq]
  rw [shift_withPaths,pendant,det_eliminate _ _ _ _ _ (last_solution ht),
    last_complement,atMiddle,det_eliminate _ _ _ _ _ (middle_solution ht hτ),
    middle_complement A hτ,det_smul,det_smul,det_one,mul_one,mul_one,
    mul_assoc,← mul_pow,he]

theorem response_withPaths (A : Matrix I I ℝ) (ht : t ≠ 0) (hτ : ev t tau ≠ 0)
    (hu : IsUnit (shift (withPaths A) t).det) (x : I → ℝ) :
    responseAt (shift (withPaths A) t) (levelZero x) =
      responseAt (shift A (ev t U / ev t tau)) x := by
  rw [shift_withPaths,pendant] at hu ⊢
  rw [levelZero,response_keep (last_solution ht) (last_complement (shift A t) t) hu]
  rw [det_eliminate _ _ _ _ _ (last_solution ht),last_complement] at hu
  exact response_keep (middle_solution ht hτ) (middle_complement A hτ)
    (isUnit_of_mul_isUnit_left hu) x

end ConnectedDS
