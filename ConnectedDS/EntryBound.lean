module

public import ConnectedDS.BandResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {n T P t : ℝ}

theorem part_bound {d : ℝ} (hp : 0 < P) (hd : P/4 ≤ |d|) (a x y : ℝ) :
    P * |a^2/d * x * y| ≤ 2 * (a^2*x^2 + a^2*y^2) := by
  have hh : 2*(|x| * |y|) ≤ x^2+y^2 := by
    nlinarith [sq_nonneg (|x| - |y|),sq_abs x,sq_abs y]
  have hd' : 0 < |d| := by linarith
  rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (sq_nonneg _)]
  have he : P * (a^2 / |d| * |x| * |y|) ≤ 4 * a^2 * (|x| * |y|) := by
    rw [show P * (a^2 / |d| * |x| * |y|) = P * (a^2*(|x| * |y|)) / |d| by ring]
    exact (div_le_iff₀ hd').mpr (by linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ a^2*(|x| * |y|) by positivity)])
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]

namespace Residual
variable (r : Residual M n T) (h : Middle n T P t)
include r h

theorem error (i j : V) :
    P*|t*r.E.err t i j - M i j| ≤ 2*(deg M i + deg M j) := by
  rw [r.E.correction (r.regular h),add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) h.pos.le).trans ?_
  rw [Finset.mul_sum,← r.binary.degree i,← r.binary.degree j,← sq_total,← sq_total,
    r.E.square,r.E.square,← sum_add_distrib,Finset.mul_sum]
  exact sum_le_sum (fun k _ => part_bound h.pos (r.away h k).1 _ _ _)

theorem rough (i j : V) : |r.E.err t i j| ≤ 10*n/P^2 := by
  have hd (u : V) := (r.binary.degree_le u).trans r.order
  have hb : |M i j| ≤ 1 := by rw [abs_of_nonneg (r.binary.ge i j)]; exact r.binary.le i j
  have hx := abs_sub_abs_le_abs_sub (t*r.E.err t i j) (M i j)
  rw [abs_mul,abs_of_pos h.tpos] at hx
  apply (le_div_iff₀ (sq_pos_of_pos h.pos)).mpr
  have hl : P * (t*|r.E.err t i j|) ≤ 5*n := by
    linarith [r.error h i j,mul_le_mul_of_nonneg_left hx h.pos.le,
      mul_le_mul_of_nonneg_left hb h.pos.le,hd i,hd j,h.size,h.pos]
  linarith [mul_le_mul_of_nonneg_right h.low (mul_nonneg h.pos.le (abs_nonneg (r.E.err t i j)))]

end Residual

end Reader
end ConnectedDS
