module

public import ConnectedDS.Sole
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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

variable {P ε δ Z x : ℝ} {k : ℕ}

theorem chord {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hx : a ≤ x) (hx' : x ≤ 1) :
    (1-x) * (a * -log a) ≤ x * -log x := by
  let t := (1-x)/(1-a)
  have hd : 0 < 1-a := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have hu : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : t*(1-a) = 1-x := div_mul_cancel₀ _ hd.ne'
  have hc := concaveOn_negMulLog.2 (show a ∈ Set.Ici (0:ℝ) from ha.le)
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) from zero_le_one) ht (sub_nonneg.mpr hu)
    (show t + (1-t) = 1 by ring)
  simp only [log_one,mul_zero,smul_eq_mul,add_zero,
    show t*a+(1-t)*1 = x by linarith,negMulLog_def] at hc
  have hw : 0 ≤ a * -log a := mul_nonneg ha.le (neg_nonneg.mpr (log_nonpos ha.le ha'.le))
  have hl : 1-x ≤ t := by nlinarith
  exact (mul_le_mul_of_nonneg_right hl hw).trans (by linarith)

theorem chord_scaled {y c : ℝ} (hP : 2 < P) (hy : 0 < y) (hy' : y < P)
    (hx : y ≤ P*x) (hx' : x ≤ 1) (hc : c * log P ≤ y * (log P - log y)) :
    c * (1-x) * log P ≤ P * (x * -log x) := by
  have hp : 0 < P := by linarith
  have hh := chord (div_pos hy hp) ((div_lt_one hp).mpr hy')
    ((div_le_iff₀ hp).mpr (by rwa [mul_comm])) hx'
  rw [log_div hy.ne' hp.ne'] at hh
  have hl := mul_le_mul_of_nonneg_left hh hp.le
  have he : P * ((1-x)*(y/P * -(log y-log P))) = (1-x)*(y*(log P-log y)) := by
    field_simp;ring
  rw [he] at hl
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hx')]) hl

theorem near_chord (hP : 2 < P) (he : 0 ≤ ε) (he' : ε < 1)
    (hx : 1-ε ≤ P*x) (hx' : x ≤ 1) :
    (1-ε)*(1-x)*log P ≤ P * (x * -log x) := by
  have hy : 0 < 1-ε := by linarith
  apply chord_scaled hP hy (by linarith) hx hx'
  exact mul_le_mul_of_nonneg_left (by linarith [log_nonpos hy.le (show 1-ε ≤ 1 by linarith)]) hy.le

theorem far_chord (hP : 2 < P) (hl : 4 ≤ log P) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hx : 1+δ ≤ P*x) (hx' : x ≤ 1) :
    (1+δ/2)*(1-x)*log P ≤ P * (x * -log x) := by
  have hy : 0 < 1+δ := by linarith
  apply chord_scaled hP hy (by linarith) hx hx'
  have ht := log_le_sub_one_of_pos hy
  nlinarith

end Reader
end ConnectedDS
