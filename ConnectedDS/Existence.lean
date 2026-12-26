module

public import ConnectedDS.RunMachine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public section
open Real Filter
open scoped Classical

namespace ConnectedDS.Scheme

open Sizing Input

/-- For a fixed number of input marks, every sufficiently large order admits
an experiment with both recognition and the uniform collision bound. -/
theorem trials (l : ℕ) (hl : 20000 ≤ l) :
    ∀ᶠ N : ℕ in atTop, Achieved N l (coefficient (Tags l)) := by
  filter_upwards [eventually_gauge, eventually_log_ge 11000000,
    eventually_width_small (100000*allowance (coefficient (Tags l))),
    enough_q (volume (Tags l)), enough_q 2000, eventual_words (Tags l)]
      with N gauge hw ht hv hq hs
  -- Choose the two integral scales and the block dimensions.
  obtain ⟨y, k, g⟩ := gauge
  obtain ⟨S, h⟩ := exists_rounded N
  obtain ⟨U⟩ := QuaternionWord.retained_exists S.j S.d S.B
  -- Build the encoding board and supply the independent substitution law.
  obtain ⟨R, D, fr, fd, T, hT⟩ := equipped (Tags l) h g hw (hv S h) (hq S h) U
  have he : S.Separated U N (Tags l) := hs S h U
  exact run_machine hT.encode hl g h (hq S h) hw ht he hT.roles hT.ports hT.sites hT.bits

/-- Assembly of the generating inputs, the two independent lists and the
clique reader, giving a lower bound for the connected DS subfamily. -/
theorem lower :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((N.choose 2 : ℝ) - C * (N : ℝ)^2 / Real.sqrt (Real.log N)) ≤
        (connectedCount N : ℝ) := by
  exact lower_bound_of_experiments (a := tagCost 20000) (b := 1) (c := 1)
    (u := allowance (coefficient (Tags 20000))) (v := 0)
    (by norm_num) (by unfold allowance; positivity) le_rfl (trials 20000 le_rfl)

end ConnectedDS.Scheme
