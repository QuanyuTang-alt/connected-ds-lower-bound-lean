module

public import ConnectedDS
import Mathlib.Tactic.NormNum

public section
open scoped Classical
open Filter

namespace ConnectedDS

/-- Tang and Wang, theorem `thm:count`. The outer logarithm has base two,
and the logarithm in the error term is natural. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (N.choose 2 : ℝ) - C * (N : ℝ)^2 / Real.sqrt (Real.log N) ≤
        Real.logb 2 (count N : ℝ) := by
  obtain ⟨C, hC, h⟩ := Scheme.lower
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with N hN
  have hcount : (connectedCount N : ℝ) ≤ (count N : ℝ) := by
    exact_mod_cast connectedCount_le_count N
  have hbound := hN.trans hcount
  have hpos : 0 < (count N : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hbound
  exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos).mpr hbound

end ConnectedDS
