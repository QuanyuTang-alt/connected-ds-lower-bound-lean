module

public import ConnectedDS

public section
open scoped Classical
open Filter

namespace ConnectedDS

/-- The lower bound of Tang and Wang. The logarithm is natural, the
exponential is a real power, and one constant works for all large orders. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((N.choose 2 : ℝ) - C * (N : ℝ)^2 / Real.sqrt (Real.log N)) ≤
        (count N : ℝ) := by
  exact Scheme.lower

end ConnectedDS
